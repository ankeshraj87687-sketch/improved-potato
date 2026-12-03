#!/usr/bin/env python3
"""
Telegram Auto-DM & Multi-Bot Clone Hosting Platform
Production-Ready | Zero-Crash | Low-RAM | Bot API 9.4+ Premium UI

Single-file deployment powered by:
- Python 3.11+
- aiogram 3.x (Multi-bot isolated async polling on shared Dispatcher)
- aiosqlite (SQLite WAL low-RAM multi-tenant storage)
- cryptography (Fernet encrypted tokens & scrubbed encrypted error logs)
- aiohttp (/health keep-alive server for Render.com & VPS)
"""

from __future__ import annotations

import asyncio
import base64
import csv
import gc
import hashlib
import html as html_lib
import json
import logging
import os
import re
import resource
import shutil
import signal
import sys
import tempfile
import time
import uuid
from dataclasses import dataclass, field
from datetime import datetime, timedelta, timezone
from logging.handlers import RotatingFileHandler
from pathlib import Path
from typing import Any, Awaitable, Callable, Dict, Iterable, List, Optional, Sequence, Set, Tuple

import aiosqlite
from aiohttp import web
from aiogram import BaseMiddleware, Bot, Dispatcher, F, Router
from aiogram.client.default import DefaultBotProperties
from aiogram.enums import ChatMemberStatus, ChatType, ParseMode
from aiogram.exceptions import (
    TelegramBadRequest,
    TelegramConflictError,
    TelegramForbiddenError,
    TelegramNetworkError,
    TelegramRetryAfter,
    TelegramUnauthorizedError,
)
from aiogram.filters import Command, CommandObject, CommandStart, StateFilter
from aiogram.fsm.context import FSMContext
from aiogram.fsm.state import State, StatesGroup
from aiogram.fsm.storage.memory import MemoryStorage
from aiogram.types import (
    CallbackQuery,
    ChatJoinRequest,
    ChatMemberUpdated,
    ErrorEvent,
    FSInputFile,
    InlineKeyboardButton,
    InlineKeyboardMarkup,
    Message,
    TelegramObject,
)
from cryptography.fernet import Fernet, InvalidToken
from dotenv import load_dotenv

# ==============================================================================
# SECTION 1: CONFIGURATION, SECURITY & SCRUBBED ENCRYPTED LOGGING
# ==============================================================================

load_dotenv()

IST = timezone(timedelta(hours=5, minutes=30))


def _require_env(name: str) -> str:
    val = os.getenv(name, "").strip()
    if not val:
        print(f"[FATAL] Required environment variable '{name}' is missing. Check your .env file.", file=sys.stderr)
        sys.exit(1)
    return val


def _require_int_env(name: str) -> int:
    raw = _require_env(name)
    try:
        val = int(raw)
        if val <= 0:
            raise ValueError
        return val
    except ValueError:
        print(f"[FATAL] Environment variable '{name}' must be a positive integer.", file=sys.stderr)
        sys.exit(1)


def _int_env(name: str, default: int, min_val: int = 1) -> int:
    try:
        return max(min_val, int(os.getenv(name, str(default)).strip()))
    except (ValueError, TypeError):
        return default


def _float_env(name: str, default: float, min_val: float = 0.1) -> float:
    try:
        return max(min_val, float(os.getenv(name, str(default)).strip()))
    except (ValueError, TypeError):
        return default


@dataclass(frozen=True)
class Config:
    master_bot_token: str
    owner_id: int
    encryption_key_raw: str
    db_path: str
    log_file: str
    port: int
    dm_workers: int
    dm_rate_per_bot: float
    dm_slot_wait: float
    dm_queue_maxsize: int
    broadcast_concurrency_per_bot: int
    max_clone_bots: int
    ram_gc_interval_sec: int


def load_config() -> Config:
    return Config(
        master_bot_token=_require_env("MASTER_BOT_TOKEN"),
        owner_id=_require_int_env("OWNER_ID"),
        encryption_key_raw=_require_env("ENCRYPTION_KEY"),
        db_path=os.getenv("DB_PATH", "autodm_platform.db").strip() or "autodm_platform.db",
        log_file=os.getenv("LOG_FILE", "platform_errors.log").strip() or "platform_errors.log",
        port=_int_env("PORT", 10000, min_val=1),
        dm_workers=_int_env("DM_WORKERS", 60, min_val=4),
        dm_rate_per_bot=_float_env("DM_RATE_PER_BOT", 25.0, min_val=1.0),
        dm_slot_wait=_float_env("DM_SLOT_WAIT", 3.0, min_val=0.5),
        dm_queue_maxsize=_int_env("DM_QUEUE_MAXSIZE", 50000, min_val=100),
        broadcast_concurrency_per_bot=_int_env("BROADCAST_CONCURRENCY_PER_BOT", 20, min_val=1),
        max_clone_bots=_int_env("MAX_CLONE_BOTS", 100, min_val=1),
        ram_gc_interval_sec=_int_env("RAM_GC_INTERVAL_SEC", 120, min_val=30),
    )


class TokenCrypto:
    """Fernet symmetric encryption with deterministic 32-byte key derivation fallback."""

    def __init__(self, raw_key: str) -> None:
        key_bytes = raw_key.encode("utf-8")
        try:
            self._fernet = Fernet(key_bytes)
        except Exception:
            derived = base64.urlsafe_b64encode(hashlib.sha256(key_bytes).digest())
            self._fernet = Fernet(derived)

    def encrypt(self, plaintext: str) -> str:
        if not plaintext:
            return ""
        return self._fernet.encrypt(plaintext.encode("utf-8")).decode("utf-8")

    def decrypt(self, ciphertext: str) -> str:
        if not ciphertext:
            return ""
        try:
            return self._fernet.decrypt(ciphertext.encode("utf-8")).decode("utf-8")
        except InvalidToken:
            return ""


TOKEN_REGEX = re.compile(r"\b\d{6,12}:[A-Za-z0-9_-]{30,}\b")
PHONE_REGEX = re.compile(r"\+\d{8,15}\b")


def scrub_secrets(text: str) -> str:
    if not text:
        return ""
    text = TOKEN_REGEX.sub("[BOT_TOKEN]", text)
    text = PHONE_REGEX.sub("[PHONE]", text)
    return text


class _DedupFilter(logging.Filter):
    """Suppress identical log messages within a rolling time window."""

    def __init__(self, window: float = 90.0, max_keys: int = 1000) -> None:
        super().__init__()
        self.window = window
        self.max_keys = max_keys
        self._seen: Dict[str, float] = {}

    def filter(self, record: logging.LogRecord) -> bool:
        now = time.monotonic()
        key = f"{record.levelno}:{record.name}:{record.getMessage()[:160]}"
        last = self._seen.get(key)
        if last is not None and (now - last) < self.window:
            return False
        if len(self._seen) >= self.max_keys:
            cutoff = now - self.window
            self._seen = {k: v for k, v in self._seen.items() if v >= cutoff}
        self._seen[key] = now
        return True


class EncryptedRotatingHandler(RotatingFileHandler):
    """Rotating log handler that scrubs secrets and Fernet-encrypts every line as ENC1:<token>."""

    def __init__(self, filename: str, crypto: TokenCrypto, maxBytes: int = 256 * 1024, backupCount: int = 2) -> None:
        super().__init__(filename, maxBytes=maxBytes, backupCount=backupCount, encoding="utf-8")
        self._crypto = crypto

    def emit(self, record: logging.LogRecord) -> None:
        try:
            msg = scrub_secrets(self.format(record))
            enc = f"ENC1:{self._crypto.encrypt(msg)}"
            if self.shouldRollover(record):
                self.doRollover()
            if self.stream is None:
                self.stream = self._open()
            self.stream.write(enc + "\n")
            self.flush()
        except Exception:
            self.handleError(record)


def setup_logging(log_file: str, crypto: TokenCrypto) -> logging.Logger:
    root = logging.getLogger()
    root.setLevel(logging.WARNING)
    root.handlers.clear()

    dedup = _DedupFilter(window=90.0)

    fmt = logging.Formatter("%(asctime)s | %(levelname)s | %(name)s | %(message)s")

    file_handler = EncryptedRotatingHandler(log_file, crypto=crypto, maxBytes=256 * 1024, backupCount=2)
    file_handler.setLevel(logging.ERROR)
    file_handler.setFormatter(fmt)
    file_handler.addFilter(dedup)
    root.addHandler(file_handler)

    console_handler = logging.StreamHandler(sys.stdout)
    console_handler.setLevel(logging.INFO)
    console_handler.setFormatter(fmt)
    console_handler.addFilter(dedup)
    root.addHandler(console_handler)

    # Silence noisy third-party loggers
    for noisy in ("aiogram.event", "aiogram.dispatcher", "aiohttp.access", "aiosqlite"):
        logging.getLogger(noisy).setLevel(logging.WARNING)

    app_logger = logging.getLogger("autodm_platform")
    app_logger.setLevel(logging.INFO)
    return app_logger


def decrypt_log_file(log_file: str, crypto: TokenCrypto) -> str:
    if not os.path.exists(log_file):
        return "No error logs recorded yet."
    lines_out: List[str] = []
    try:
        with open(log_file, "r", encoding="utf-8", errors="replace") as fh:
            for raw in fh:
                line = raw.strip()
                if not line:
                    continue
                if line.startswith("ENC1:"):
                    dec = crypto.decrypt(line[5:])
                    lines_out.append(dec if dec else "[UNDECRYPTABLE LOG LINE]")
                else:
                    lines_out.append(scrub_secrets(line))
    except Exception as exc:
        return f"Failed to read log file: {type(exc).__name__}"
    return "\n".join(lines_out) if lines_out else "Log file is empty."


# ==============================================================================
# SECTION 2: BOT API 9.4+ UI ENGINE & PREMIUM EMOJI PRESERVATION
# ==============================================================================

VALID_BUTTON_STYLES = {"primary", "danger", "success"}
_IKB_SUPPORTS_STYLE = "style" in getattr(InlineKeyboardButton, "model_fields", {})
_IKB_SUPPORTS_ICON = "icon_custom_emoji_id" in getattr(InlineKeyboardButton, "model_fields", {})

# Regex to strip leading standard Unicode emoji + variation selectors/ZWJ when a Premium Emoji icon is set
_LEADING_EMOJI_RE = re.compile(
    r"^(?:[\U0001F000-\U0001FAFF\U00002600-\U000027BF\U00002300-\U000023FF"
    r"\U00002B00-\U00002BFF\U0000FE00-\U0000FE0F\u200d\u20e3\u2700-\u27BF]+)\s*",
    flags=re.UNICODE,
)


def strip_leading_emoji(text: str) -> str:
    cleaned = _LEADING_EMOJI_RE.sub("", text or "").strip()
    return cleaned if cleaned else (text or "").strip()


def make_inline_button(
    text: str,
    callback_data: Optional[str] = None,
    url: Optional[str] = None,
    style: Optional[str] = None,
    icon_custom_emoji_id: Optional[str] = None,
) -> InlineKeyboardButton:
    clean_icon = str(icon_custom_emoji_id).strip() if icon_custom_emoji_id else None
    display_text = strip_leading_emoji(text) if clean_icon else text

    payload: Dict[str, Any] = {"text": display_text}
    if callback_data is not None:
        payload["callback_data"] = callback_data
    elif url is not None:
        payload["url"] = url

    clean_style = (
        style.strip().lower()
        if isinstance(style, str) and style.strip().lower() in VALID_BUTTON_STYLES
        else None
    )

    if clean_style and _IKB_SUPPORTS_STYLE:
        payload["style"] = clean_style
    if clean_icon and _IKB_SUPPORTS_ICON:
        payload["icon_custom_emoji_id"] = clean_icon

    btn = InlineKeyboardButton(**payload)

    # Pydantic v2 extra-fields fallback for older aiogram 3.x versions
    if (clean_style and not _IKB_SUPPORTS_STYLE) or (clean_icon and not _IKB_SUPPORTS_ICON):
        extra = getattr(btn, "__pydantic_extra__", None)
        if extra is None:
            object.__setattr__(btn, "__pydantic_extra__", {})
            extra = btn.__pydantic_extra__
        if clean_style and not _IKB_SUPPORTS_STYLE:
            extra["style"] = clean_style
        if clean_icon and not _IKB_SUPPORTS_ICON:
            extra["icon_custom_emoji_id"] = clean_icon

    return btn


def entities_to_html(text: Optional[str], entities: Optional[Sequence[Any]]) -> str:
    """
    Convert Telegram text + entities into exact Telegram HTML using UTF-16-LE code units.
    Preserves Premium Custom Emojis (<tg-emoji>), bold, italic, underline, strikethrough,
    spoilers, code, pre, blockquote, expandable_blockquote, text_link, and text_mention.
    """
    if not text:
        return ""
    if not entities:
        return html_lib.escape(text)

    utf16 = text.encode("utf-16-le")
    total_units = len(utf16) // 2

    opens: Dict[int, List[Tuple[int, int, str]]] = {}
    closes: Dict[int, List[Tuple[int, int, str]]] = {}

    for idx, ent in enumerate(entities):
        etype = getattr(ent, "type", "")
        if hasattr(etype, "value"):
            etype = etype.value
        offset = max(0, min(int(getattr(ent, "offset", 0)), total_units))
        length = max(0, int(getattr(ent, "length", 0)))
        end = min(total_units, offset + length)
        if length <= 0 or offset >= end:
            continue

        open_tag = ""
        close_tag = ""
        if etype == "bold":
            open_tag, close_tag = "<b>", "</b>"
        elif etype == "italic":
            open_tag, close_tag = "<i>", "</i>"
        elif etype == "underline":
            open_tag, close_tag = "<u>", "</u>"
        elif etype == "strikethrough":
            open_tag, close_tag = "<s>", "</s>"
        elif etype == "spoiler":
            open_tag, close_tag = "<tg-spoiler>", "</tg-spoiler>"
        elif etype == "code":
            open_tag, close_tag = "<code>", "</code>"
        elif etype == "pre":
            lang = getattr(ent, "language", None)
            if lang:
                open_tag = f'<pre><code class="language-{html_lib.escape(str(lang), quote=True)}">'
                close_tag = "</code></pre>"
            else:
                open_tag, close_tag = "<pre>", "</pre>"
        elif etype == "blockquote":
            open_tag, close_tag = "<blockquote>", "</blockquote>"
        elif etype == "expandable_blockquote":
            open_tag, close_tag = "<blockquote expandable>", "</blockquote>"
        elif etype == "text_link":
            url = getattr(ent, "url", None)
            if url:
                open_tag = f'<a href="{html_lib.escape(str(url), quote=True)}">'
                close_tag = "</a>"
        elif etype == "text_mention":
            u = getattr(ent, "user", None)
            if u and getattr(u, "id", None):
                open_tag = f'<a href="tg://user?id={u.id}">'
                close_tag = "</a>"
        elif etype == "custom_emoji":
            cid = getattr(ent, "custom_emoji_id", None)
            if cid:
                open_tag = f'<tg-emoji emoji-id="{html_lib.escape(str(cid), quote=True)}">'
                close_tag = "</tg-emoji>"

        if open_tag:
            opens.setdefault(offset, []).append((-length, idx, open_tag))
            closes.setdefault(end, []).append((length, -idx, close_tag))

    points = sorted(set([0, total_units] + list(opens.keys()) + list(closes.keys())))
    out: List[str] = []

    for i, pos in enumerate(points):
        if pos in closes:
            for _, _, tag in sorted(closes[pos]):
                out.append(tag)
        if pos in opens:
            for _, _, tag in sorted(opens[pos]):
                out.append(tag)
        if i + 1 < len(points):
            nxt = points[i + 1]
            if nxt > pos:
                chunk = utf16[pos * 2 : nxt * 2].decode("utf-16-le", errors="replace")
                out.append(html_lib.escape(chunk))

    return "".join(out)


def extract_custom_emoji_id(message: Message) -> Optional[str]:
    for ent_list in (message.entities, message.caption_entities):
        if not ent_list:
            continue
        for ent in ent_list:
            etype = getattr(ent, "type", "")
            if hasattr(etype, "value"):
                etype = etype.value
            if etype == "custom_emoji" and getattr(ent, "custom_emoji_id", None):
                return str(ent.custom_emoji_id)
    return None


def extract_media_info(message: Message) -> Tuple[Optional[str], Optional[str]]:
    if message.photo:
        return message.photo[-1].file_id, "photo"
    if message.video:
        return message.video.file_id, "video"
    if message.animation:
        return message.animation.file_id, "animation"
    if message.document:
        return message.document.file_id, "document"
    return None, None


def extract_rich_html(message: Message) -> str:
    if message.text is not None:
        return entities_to_html(message.text, message.entities)
    if message.caption is not None:
        return entities_to_html(message.caption, message.caption_entities)
    return ""


def safe_format_template(template: str, **kwargs: Any) -> str:
    result = template or ""
    for k, v in kwargs.items():
        result = result.replace("{" + k + "}", str(v))
    return result


def build_custom_buttons_markup(buttons_json: str) -> Optional[InlineKeyboardMarkup]:
    if not buttons_json:
        return None
    try:
        rows_data = json.loads(buttons_json)
    except Exception:
        return None
    if not isinstance(rows_data, list):
        return None
    kb_rows: List[List[InlineKeyboardButton]] = []
    for row in rows_data:
        if not isinstance(row, list):
            continue
        btn_row: List[InlineKeyboardButton] = []
        for item in row:
            if not isinstance(item, dict):
                continue
            txt = str(item.get("text", "")).strip()
            url = str(item.get("url", "")).strip()
            if not txt or not url:
                continue
            btn_row.append(
                make_inline_button(
                    text=txt,
                    url=url,
                    style=item.get("style"),
                    icon_custom_emoji_id=item.get("icon_custom_emoji_id"),
                )
            )
        if btn_row:
            kb_rows.append(btn_row)
    return InlineKeyboardMarkup(inline_keyboard=kb_rows) if kb_rows else None


def merge_keyboards(
    top: Optional[InlineKeyboardMarkup],
    bottom: Optional[InlineKeyboardMarkup],
) -> Optional[InlineKeyboardMarkup]:
    rows: List[List[InlineKeyboardButton]] = []
    if top and top.inline_keyboard:
        rows.extend(top.inline_keyboard)
    if bottom and bottom.inline_keyboard:
        rows.extend(bottom.inline_keyboard)
    return InlineKeyboardMarkup(inline_keyboard=rows) if rows else None


async def safe_delete_message(msg: Optional[Message]) -> None:
    if msg is None:
        return
    try:
        await msg.delete()
    except Exception:
        pass


async def safe_delete_by_id(bot: Bot, chat_id: int, message_id: Optional[int]) -> None:
    if not message_id:
        return
    try:
        await bot.delete_message(chat_id=chat_id, message_id=message_id)
    except Exception:
        pass


async def safe_edit(
    message: Message,
    text: str,
    reply_markup: Optional[InlineKeyboardMarkup] = None,
    disable_web_page_preview: bool = True,
) -> Optional[Message]:
    """Edit text message in-place; if current message has media, replace cleanly and return new Message."""
    has_media = bool(message.photo or message.video or message.animation or message.document)
    if has_media:
        await safe_delete_message(message)
        try:
            return await message.bot.send_message(
                chat_id=message.chat.id,
                text=text,
                parse_mode=ParseMode.HTML,
                reply_markup=reply_markup,
                disable_web_page_preview=disable_web_page_preview,
            )
        except Exception:
            return None
    try:
        edited = await message.edit_text(
            text=text,
            parse_mode=ParseMode.HTML,
            reply_markup=reply_markup,
            disable_web_page_preview=disable_web_page_preview,
        )
        return edited if isinstance(edited, Message) else message
    except TelegramBadRequest as exc:
        low = str(exc).lower()
        if "message is not modified" in low:
            return message
        try:
            return await message.bot.send_message(
                chat_id=message.chat.id,
                text=text,
                parse_mode=ParseMode.HTML,
                reply_markup=reply_markup,
                disable_web_page_preview=disable_web_page_preview,
            )
        except Exception:
            return None
    except Exception:
        return None


async def safe_edit_by_id(
    bot: Bot,
    chat_id: int,
    message_id: Optional[int],
    text: str,
    reply_markup: Optional[InlineKeyboardMarkup] = None,
    disable_web_page_preview: bool = True,
) -> Optional[Message]:
    if message_id:
        try:
            edited = await bot.edit_message_text(
                chat_id=chat_id,
                message_id=message_id,
                text=text,
                parse_mode=ParseMode.HTML,
                reply_markup=reply_markup,
                disable_web_page_preview=disable_web_page_preview,
            )
            return edited if isinstance(edited, Message) else None
        except TelegramBadRequest as exc:
            if "message is not modified" in str(exc).lower():
                return None
            await safe_delete_by_id(bot, chat_id, message_id)
        except Exception:
            pass
    try:
        return await bot.send_message(
            chat_id=chat_id,
            text=text,
            parse_mode=ParseMode.HTML,
            reply_markup=reply_markup,
            disable_web_page_preview=disable_web_page_preview,
        )
    except Exception:
        return None


async def render_rich_message(
    bot: Bot,
    chat_id: int,
    html_text: str,
    media_file_id: Optional[str] = None,
    media_type: Optional[str] = None,
    reply_markup: Optional[InlineKeyboardMarkup] = None,
    disable_web_page_preview: bool = True,
    protect_content: bool = False,
    replace_message: Optional[Message] = None,
) -> Optional[Message]:
    """Send or edit-in-place any rich text or media+caption message cleanly."""
    if replace_message is not None and not media_file_id:
        return await safe_edit(
            replace_message,
            text=html_text or " ",
            reply_markup=reply_markup,
            disable_web_page_preview=disable_web_page_preview,
        )

    if replace_message is not None:
        await safe_delete_message(replace_message)

    caption = (html_text or "")[:1024]
    text_body = (html_text or " ")[:4096]

    try:
        if media_file_id and media_type == "photo":
            return await bot.send_photo(
                chat_id=chat_id,
                photo=media_file_id,
                caption=caption or None,
                parse_mode=ParseMode.HTML,
                reply_markup=reply_markup,
                protect_content=protect_content,
            )
        if media_file_id and media_type == "video":
            return await bot.send_video(
                chat_id=chat_id,
                video=media_file_id,
                caption=caption or None,
                parse_mode=ParseMode.HTML,
                reply_markup=reply_markup,
                protect_content=protect_content,
            )
        if media_file_id and media_type == "animation":
            return await bot.send_animation(
                chat_id=chat_id,
                animation=media_file_id,
                caption=caption or None,
                parse_mode=ParseMode.HTML,
                reply_markup=reply_markup,
                protect_content=protect_content,
            )
        if media_file_id and media_type == "document":
            return await bot.send_document(
                chat_id=chat_id,
                document=media_file_id,
                caption=caption or None,
                parse_mode=ParseMode.HTML,
                reply_markup=reply_markup,
                protect_content=protect_content,
            )
        return await bot.send_message(
            chat_id=chat_id,
            text=text_body,
            parse_mode=ParseMode.HTML,
            reply_markup=reply_markup,
            disable_web_page_preview=disable_web_page_preview,
            protect_content=protect_content,
        )
    except TelegramBadRequest as exc:
        low = str(exc).lower()
        if any(p in low for p in ("chat not found", "user is deactivated", "bot can't initiate", "bot was blocked", "user_is_blocked")):
            raise
        # Fallback without HTML only if admin entered malformed HTML tags
        plain = re.sub(r"<[^>]+>", "", html_text or " ")
        return await bot.send_message(
            chat_id=chat_id,
            text=plain[:4096] or " ",
            reply_markup=reply_markup,
            disable_web_page_preview=disable_web_page_preview,
            protect_content=protect_content,
        )


# Safe CallbackQuery.answer monkey-patch to silence expired callback errors globally
_ORIG_CB_ANSWER = CallbackQuery.answer


async def _safe_cb_answer(self: CallbackQuery, *args: Any, **kwargs: Any) -> Any:
    try:
        return await _ORIG_CB_ANSWER(self, *args, **kwargs)
    except TelegramBadRequest as exc:
        low = str(exc).lower()
        if any(p in low for p in ("query is too old", "query id is invalid", "response timeout expired")):
            return None
        raise
    except Exception:
        return None


CallbackQuery.answer = _safe_cb_answer  # type: ignore[assignment]


# ==============================================================================
# DEFAULT CMS REGISTRIES (ALL 28 BUTTONS, SCREENS & 3 DM TEMPLATES)
# ==============================================================================

DEFAULT_UI_BUTTONS: Dict[str, Tuple[str, Optional[str], Optional[str]]] = {
    "create_clone": ("🤖 Create Clone Bot", "primary", None),
    "my_clones": ("📋 My Clone Bots", None, None),
    "help_menu": ("📖 Help & Guide", None, None),
    "fsub_verify": ("✅ Verify Membership", "success", None),
    "back": ("◀️ Back", None, None),
    "cancel": ("❌ Cancel", "danger", None),
    "adm_join_dm": ("📩 Join Request DM", "primary", None),
    "adm_start_dm": ("🚀 Start Message", "primary", None),
    "adm_leave_dm": ("👋 Leave Message", "primary", None),
    "adm_broadcast": ("📣 Fast Broadcast", "success", None),
    "adm_channels": ("📢 Channels Manager", None, None),
    "adm_analytics": ("📊 Real Analytics", None, None),
    "adm_cms": ("🎨 UI & Emoji CMS", None, None),
    "adm_fsub": ("🔒 Force Subscribe", None, None),
    "adm_users": ("👥 Users & Ban", None, None),
    "adm_security": ("🛡 Anti-Spam & Admins", None, None),
    "adm_cleaner": ("🧹 Dead Cleaner", None, None),
    "adm_system": ("🛠 Maintenance & Logs", None, None),
    "own_bot_manager": ("🤖 Bot Manager", "primary", None),
    "own_global_bc": ("🌐 Broadcast ALL Bots", "success", None),
    "own_approvals": ("🔔 Pending Approvals", "danger", None),
    "own_backup": ("💾 Backup & Restore", None, None),
    "req_confirm": ("✅ Confirm & Launch", "success", None),
    "req_decline": ("❌ Decline", "danger", None),
    "req_message": ("💬 Message User", "primary", None),
    "exit_user": ("🏠 Exit to User View", "danger", None),
    "btn_live_preview": ("👁 Send Live Preview", "primary", None),
    "btn_edit_content": ("✏️ Set Text / Media / Emoji", "primary", None),
    "btn_custom_buttons": ("🔘 Custom Buttons", "primary", None),
    "btn_send_now": ("🚀 Send Broadcast Now", "success", None),
    "btn_schedule_later": ("🕒 Schedule for Later", "primary", None),
    "btn_add_channel_inspect": ("➕ Add / Inspect Channel", "primary", None),
    "btn_export_csv": ("📥 Export Users CSV", "success", None),
    "btn_campaigns": ("🔗 Campaign Links", "primary", None),
    "support_btn": ("💬 Support", "primary", None),
}

DEFAULT_UI_SCREENS: Dict[str, str] = {
    "help": (
        "📖 <b>{brand_name} — Quick Start Guide</b>\n\n"
        "<blockquote>"
        "1. Tap <b>Create Clone Bot</b> (<code>/create</code>) and paste your @BotFather token.\n"
        "2. Once approved, open your Clone Bot and send <code>/admin</code>.\n"
        "3. Add your Clone Bot as Admin in your private Channel/Group to enable Join Request &amp; Leave Auto-DMs."
        "</blockquote>"
    ),
    "fsub_prompt": (
        "🔒 <b>Channel Membership Required</b>\n\n"
        "Hi {mention}, please join the required channel(s) below and tap <b>Verify Membership</b> to continue."
    ),
    "maintenance": (
        "🛠 <b>{brand_name} is Under Maintenance</b>\n\n"
        "We are upgrading the system right now. Please try again in a few minutes."
    ),
    "clone_step1": (
        "🤖 <b>Create Your Own Auto-DM Bot</b>\n\n"
        "1. Open @BotFather and create a new bot (or pick an existing one).\n"
        "2. Copy the <b>HTTP API Token</b> and paste it here.\n\n"
        "<i>Your token message will be deleted immediately and stored encrypted.</i>"
    ),
    "clone_step2": (
        "✅ <b>Bot Verified: {clone_first_name} (@{clone_username})</b>\n\n"
        "Now send the numeric <b>Telegram User ID</b> of the person who should be the <b>Admin</b> of this bot.\n"
        "<i>(Or tap Use My Own ID below.)</i>"
    ),
    "clone_confirm": (
        "📋 <b>Confirm Clone Bot Request</b>\n\n"
        "<blockquote>"
        "Bot Name: <b>{clone_first_name}</b>\n"
        "Username: <b>@{clone_username}</b>\n"
        "Bot ID: <code>{clone_bot_id}</code>\n"
        "Assigned Admin ID: <code>{admin_id}</code>"
        "</blockquote>\n\n"
        "Tap <b>Confirm &amp; Submit</b> to send this request to the Owner for approval."
    ),
    "clone_submitted": (
        "⏳ <b>Clone Request #{request_id} Submitted!</b>\n\n"
        "Your request for <b>@{clone_username}</b> has been sent to the Platform Owner.\n"
        "You will be notified immediately once it is reviewed."
    ),
    "clone_approved_user": (
        "🎉 <b>Your Clone Bot is LIVE!</b>\n\n"
        "<blockquote>"
        "🤖 Bot: <b>{clone_first_name}</b> (@{clone_username})\n"
        "🔗 Link: https://t.me/{clone_username}\n"
        "👑 Admin ID: <code>{admin_id}</code>"
        "</blockquote>\n\n"
        "Open your bot and send <code>/admin</code> to configure Auto-DMs, Channels &amp; Broadcasts!"
    ),
    "clone_declined_user": (
        "❌ <b>Your Clone Bot Request #{request_id} (@{clone_username}) was declined.</b>{reason_line}"
    ),
    "my_clones_empty": (
        "📋 <b>My Clone Bots</b>\n\n"
        "You don't have any active clone bots yet.\n"
        "Tap <b>Create Clone Bot</b> below to request your own dedicated Auto-DM bot!"
    ),
    "banned_notice": "🚫 You are banned from using this bot.",
}

DEFAULT_DM_TEMPLATES: Dict[str, str] = {
    "start": (
        "👋 <b>Welcome, {first_name}!</b>\n\n"
        "Launch your own dedicated <b>Auto-DM Bot</b> on <b>{brand_name}</b> in seconds.\n"
        "<blockquote>"
        "⚡ Instant Join Request, Start &amp; Leave Auto-DMs\n"
        "✨ Rich Media, Premium Emojis &amp; Styled Buttons\n"
        "🚀 Ultra-Fast Broadcasts &amp; Live Analytics"
        "</blockquote>"
    ),
    "join_request": (
        "👋 <b>Hello {first_name}!</b>\n\n"
        "Thanks for requesting to join <b>{channel_title}</b>.\n"
        "Stay connected here for instant updates and exclusive access!"
    ),
    "leave": (
        "😢 <b>Sorry to see you leave {channel_title}, {first_name}!</b>\n\n"
        "If you left by mistake or want to rejoin anytime, we'd love to have you back."
    ),
}


def utc_now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M:%S")


def utc_today_str() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d")


def format_uptime(started_ts: float) -> str:
    if not started_ts:
        return "Offline"
    sec = max(0, int(time.time() - started_ts))
    d, rem = divmod(sec, 86400)
    h, rem = divmod(rem, 3600)
    m, s = divmod(rem, 60)
    if d > 0:
        return f"{d}d {h}h {m}m"
    if h > 0:
        return f"{h}h {m}m"
    return f"{m}m {s}s"


def get_ram_mb() -> float:
    try:
        with open("/proc/self/status", "r", encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("VmRSS:"):
                    kb = int(line.split()[1])
                    return round(kb / 1024.0, 1)
    except Exception:
        pass
    try:
        rss = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
        return round(rss / 1024.0, 1)
    except Exception:
        return 0.0


# ==============================================================================
# SECTION 3: RATE LIMITER, ANTI-SPAM SHIELD & LEAVE-LOOP GUARD
# ==============================================================================


class RateLimiter:
    """Async per-bot token bucket rate limiter with FloodWait backoff pause."""

    def __init__(self, rate: float = 25.0, capacity: Optional[float] = None) -> None:
        self.rate = max(1.0, float(rate))
        self.capacity = float(capacity) if capacity is not None else max(5.0, self.rate)
        self._tokens = self.capacity
        self._last_refill = time.monotonic()
        self._paused_until = 0.0
        self._lock = asyncio.Lock()

    def pause_for(self, seconds: float) -> None:
        until = time.monotonic() + max(0.5, float(seconds))
        if until > self._paused_until:
            self._paused_until = until

    async def acquire(self, max_wait: Optional[float] = None) -> bool:
        deadline = (time.monotonic() + max_wait) if max_wait is not None else None
        while True:
            async with self._lock:
                now = time.monotonic()
                if now < self._paused_until:
                    wait_for = self._paused_until - now
                else:
                    elapsed = now - self._last_refill
                    if elapsed > 0:
                        self._tokens = min(self.capacity, self._tokens + elapsed * self.rate)
                        self._last_refill = now
                    if self._tokens >= 1.0:
                        self._tokens -= 1.0
                        return True
                    wait_for = (1.0 - self._tokens) / self.rate

            if deadline is not None:
                rem = deadline - time.monotonic()
                if rem <= 0:
                    return False
                wait_for = min(wait_for, rem)
            await asyncio.sleep(max(0.01, wait_for))


class AntiSpamShield:
    """Burst-only anti-flood shield (allows fast normal typing/tapping, blocks >6 msgs in cooldown window)."""

    def __init__(self, max_entries: int = 50000, max_burst: int = 6) -> None:
        self._hits: Dict[Tuple[int, int], List[float]] = {}
        self._max_entries = max_entries
        self._max_burst = max_burst

    def is_limited(self, bot_id: int, user_id: int, cooldown_sec: int) -> bool:
        if cooldown_sec <= 0:
            return False
        now = time.monotonic()
        key = (bot_id, user_id)
        window = max(2.0, float(cooldown_sec))
        recent = [t for t in self._hits.get(key, []) if (now - t) < window]
        if len(recent) >= self._max_burst:
            self._hits[key] = recent
            return True
        recent.append(now)
        if len(self._hits) >= self._max_entries:
            self.cleanup(max_age=60.0)
        self._hits[key] = recent
        return False

    def cleanup(self, max_age: float = 60.0) -> None:
        cutoff = time.monotonic() - max_age
        self._hits = {k: [t for t in v if t >= cutoff] for k, v in self._hits.items()}
        self._hits = {k: v for k, v in self._hits.items() if v}


class LeaveLoopGuard:
    """Prevents repeated join/leave spam loops from burning bot rate limits."""

    def __init__(self, max_entries: int = 80000) -> None:
        self._cooldowns: Dict[Tuple[int, int, int, str], float] = {}
        self._max_entries = max_entries

    def allow(self, bot_id: int, chat_id: int, user_id: int, trigger_type: str, cooldown_sec: int) -> bool:
        if cooldown_sec <= 0:
            return True
        now = time.monotonic()
        key = (bot_id, chat_id, user_id, trigger_type)
        last = self._cooldowns.get(key)
        if last is not None and (now - last) < cooldown_sec:
            return False
        if len(self._cooldowns) >= self._max_entries:
            self.cleanup(max_age=float(max(cooldown_sec, 3600)))
        self._cooldowns[key] = now
        return True

    def cleanup(self, max_age: float = 21600.0) -> None:
        cutoff = time.monotonic() - max_age
        self._cooldowns = {k: v for k, v in self._cooldowns.items() if v >= cutoff}


# ==============================================================================
# SECTION 4: MULTI-TENANT SQLITE DATABASE (LOW-RAM WAL + CACHING + BATCHING)
# ==============================================================================

STAT_FIELDS = frozenset({
    "start_dms_sent",
    "join_dms_sent",
    "join_dms_failed",
    "join_approved",
    "leave_dms_sent",
    "leave_dms_failed",
    "broadcasts_sent",
    "new_users",
})


class Database:
    """Async multi-tenant SQLite database with WAL low-RAM tuning, caches, and 4s stat batching."""

    def __init__(self, db_path: str) -> None:
        self.db_path = db_path
        self.conn: Optional[aiosqlite.Connection] = None
        self._write_lock = asyncio.Lock()
        self.master_bot_id: Optional[int] = None
        self._support_link_cache: str = ""

        # In-memory caches with instant invalidation
        self._bots_cache: Dict[int, Dict[str, Any]] = {}
        self._templates_cache: Dict[Tuple[int, str], Dict[str, Any]] = {}
        self._channels_cache: Dict[Tuple[int, int], Dict[str, Any]] = {}
        self._overrides_cache: Dict[Tuple[int, int, str], Dict[str, Any]] = {}
        self._screens_cache: Dict[Tuple[int, str], Dict[str, Any]] = {}
        self._buttons_cache: Dict[int, Dict[str, Dict[str, Any]]] = {}
        self._admins_cache: Dict[int, Set[int]] = {}

        # User touch debounce cache: (bot_id, user_id) -> (username, first_name, monotonic_ts)
        self._user_touch_cache: Dict[Tuple[int, int], Tuple[str, str, float]] = {}

        # Batched stat increments: (bot_id, stat_date, field) -> delta
        self._pending_stats: Dict[Tuple[int, str, str], int] = {}
        self._pending_ch_stats: Dict[Tuple[int, int, str], int] = {}

    async def connect(self) -> None:
        parent = os.path.dirname(os.path.abspath(self.db_path))
        if parent:
            os.makedirs(parent, exist_ok=True)
        self.conn = await aiosqlite.connect(self.db_path)
        self.conn.row_factory = aiosqlite.Row
        await self.conn.executescript(
            """
            PRAGMA journal_mode = WAL;
            PRAGMA synchronous = NORMAL;
            PRAGMA cache_size = -1024;
            PRAGMA mmap_size = 0;
            PRAGMA temp_store = FILE;
            PRAGMA foreign_keys = ON;
            PRAGMA busy_timeout = 5000;
            """
        )
        await self._init_schema()
        await self.preload_caches()
        for existing_bid in list(self._bots_cache.keys()):
            await self.seed_bot_defaults(existing_bid)

    async def close(self) -> None:
        await self.flush_stats()
        if self.conn is not None:
            try:
                await self.conn.execute("PRAGMA wal_checkpoint(TRUNCATE);")
            except Exception:
                pass
            await self.conn.close()
            self.conn = None

    def clear_all_caches(self) -> None:
        self._bots_cache.clear()
        self._templates_cache.clear()
        self._channels_cache.clear()
        self._overrides_cache.clear()
        self._screens_cache.clear()
        self._buttons_cache.clear()
        self._admins_cache.clear()
        self._user_touch_cache.clear()

    async def _init_schema(self) -> None:
        assert self.conn is not None
        await self.conn.executescript(
            """
            CREATE TABLE IF NOT EXISTS bots (
                bot_id INTEGER PRIMARY KEY,
                username TEXT NOT NULL,
                first_name TEXT NOT NULL,
                encrypted_token TEXT NOT NULL,
                owner_user_id INTEGER NOT NULL,
                admin_id INTEGER NOT NULL,
                is_master INTEGER DEFAULT 0,
                status TEXT DEFAULT 'running',
                last_error TEXT DEFAULT '',
                maintenance_mode INTEGER DEFAULT 0,
                maintenance_text TEXT DEFAULT '',
                brand_name TEXT DEFAULT 'AutoDM Pro',
                log_channel_id TEXT DEFAULT '',
                fsub_enabled INTEGER DEFAULT 0,
                fsub_channels_json TEXT DEFAULT '[]',
                anti_spam_enabled INTEGER DEFAULT 0,
                anti_spam_cooldown_sec INTEGER DEFAULT 2,
                support_relay_enabled INTEGER DEFAULT 0,
                leave_cooldown_sec INTEGER DEFAULT 21600,
                unlimited_join_dm INTEGER DEFAULT 0,
                auto_reply_join_post INTEGER DEFAULT 0,
                unlimited_broadcast INTEGER DEFAULT 0,
                created_at TEXT NOT NULL,
                started_at TEXT
            );

            CREATE TABLE IF NOT EXISTS clone_requests (
                request_id INTEGER PRIMARY KEY AUTOINCREMENT,
                requester_id INTEGER NOT NULL,
                requester_name TEXT NOT NULL,
                requester_username TEXT DEFAULT '',
                bot_id INTEGER NOT NULL,
                bot_username TEXT NOT NULL,
                bot_first_name TEXT NOT NULL,
                encrypted_token TEXT NOT NULL,
                requested_admin_id INTEGER NOT NULL,
                status TEXT DEFAULT 'pending',
                decline_reason TEXT DEFAULT '',
                owner_msg_id INTEGER,
                created_at TEXT NOT NULL,
                reviewed_at TEXT
            );

            CREATE TABLE IF NOT EXISTS bot_admins (
                bot_id INTEGER NOT NULL,
                user_id INTEGER NOT NULL,
                added_by INTEGER NOT NULL,
                added_at TEXT NOT NULL,
                PRIMARY KEY (bot_id, user_id),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS bot_users (
                bot_id INTEGER NOT NULL,
                user_id INTEGER NOT NULL,
                username TEXT DEFAULT '',
                first_name TEXT DEFAULT 'User',
                source TEXT DEFAULT 'start',
                is_banned INTEGER DEFAULT 0,
                is_reachable INTEGER DEFAULT 1,
                joined_at TEXT NOT NULL,
                last_seen TEXT NOT NULL,
                PRIMARY KEY (bot_id, user_id),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS bot_channels (
                bot_id INTEGER NOT NULL,
                chat_id INTEGER NOT NULL,
                title TEXT NOT NULL,
                chat_type TEXT DEFAULT 'channel',
                added_by INTEGER DEFAULT 0,
                join_dm_enabled INTEGER DEFAULT 1,
                leave_dm_enabled INTEGER DEFAULT 1,
                auto_approve_join INTEGER DEFAULT 0,
                join_dms_sent INTEGER DEFAULT 0,
                leave_dms_sent INTEGER DEFAULT 0,
                added_at TEXT NOT NULL,
                PRIMARY KEY (bot_id, chat_id),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS dm_templates (
                bot_id INTEGER NOT NULL,
                trigger_type TEXT NOT NULL,
                enabled INTEGER DEFAULT 1,
                html_text TEXT NOT NULL,
                media_file_id TEXT,
                media_type TEXT,
                buttons_json TEXT DEFAULT '[]',
                delay_sec INTEGER DEFAULT 0,
                auto_delete_sec INTEGER DEFAULT 0,
                disable_web_preview INTEGER DEFAULT 1,
                protect_content INTEGER DEFAULT 0,
                drip_enabled INTEGER DEFAULT 0,
                drip_delay_sec INTEGER DEFAULT 600,
                drip_html_text TEXT DEFAULT '',
                drip_media_file_id TEXT,
                drip_media_type TEXT,
                drip_buttons_json TEXT DEFAULT '[]',
                updated_at TEXT NOT NULL,
                PRIMARY KEY (bot_id, trigger_type),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS channel_dm_overrides (
                bot_id INTEGER NOT NULL,
                chat_id INTEGER NOT NULL,
                trigger_type TEXT NOT NULL,
                use_custom INTEGER DEFAULT 0,
                html_text TEXT NOT NULL DEFAULT '',
                media_file_id TEXT,
                media_type TEXT,
                buttons_json TEXT DEFAULT '[]',
                updated_at TEXT NOT NULL,
                PRIMARY KEY (bot_id, chat_id, trigger_type),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS ui_screens (
                bot_id INTEGER NOT NULL,
                screen_key TEXT NOT NULL,
                html_text TEXT NOT NULL,
                media_file_id TEXT,
                media_type TEXT,
                default_html_text TEXT NOT NULL,
                PRIMARY KEY (bot_id, screen_key),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS ui_buttons (
                bot_id INTEGER NOT NULL,
                button_key TEXT NOT NULL,
                text TEXT NOT NULL,
                style TEXT,
                icon_custom_emoji_id TEXT,
                default_text TEXT NOT NULL,
                default_style TEXT,
                default_icon_id TEXT,
                PRIMARY KEY (bot_id, button_key),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS bot_stats (
                bot_id INTEGER NOT NULL,
                stat_date TEXT NOT NULL,
                start_dms_sent INTEGER DEFAULT 0,
                join_dms_sent INTEGER DEFAULT 0,
                join_dms_failed INTEGER DEFAULT 0,
                join_approved INTEGER DEFAULT 0,
                leave_dms_sent INTEGER DEFAULT 0,
                leave_dms_failed INTEGER DEFAULT 0,
                broadcasts_sent INTEGER DEFAULT 0,
                new_users INTEGER DEFAULT 0,
                PRIMARY KEY (bot_id, stat_date),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS global_settings (
                key TEXT PRIMARY KEY,
                value TEXT NOT NULL
            );

            CREATE TABLE IF NOT EXISTS scheduled_dms (
                job_id INTEGER PRIMARY KEY AUTOINCREMENT,
                bot_id INTEGER NOT NULL,
                user_id INTEGER NOT NULL,
                trigger_type TEXT NOT NULL,
                payload_json TEXT NOT NULL,
                run_at_utc TEXT NOT NULL,
                status TEXT DEFAULT 'pending',
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE TABLE IF NOT EXISTS scheduled_broadcasts (
                job_id INTEGER PRIMARY KEY AUTOINCREMENT,
                bot_id INTEGER NOT NULL,
                is_global INTEGER DEFAULT 0,
                mode TEXT NOT NULL DEFAULT 'copy',
                target TEXT NOT NULL DEFAULT 'all',
                content_json TEXT NOT NULL,
                buttons_json TEXT DEFAULT '[]',
                run_at_utc TEXT NOT NULL,
                created_by INTEGER NOT NULL DEFAULT 0,
                status TEXT DEFAULT 'pending'
            );

            CREATE TABLE IF NOT EXISTS campaigns (
                bot_id INTEGER NOT NULL,
                code TEXT NOT NULL,
                title TEXT NOT NULL,
                total_clicks INTEGER DEFAULT 0,
                unique_new_users INTEGER DEFAULT 0,
                created_at TEXT NOT NULL,
                PRIMARY KEY (bot_id, code),
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE INDEX IF NOT EXISTS idx_bot_users_last_seen ON bot_users(bot_id, last_seen);
            CREATE INDEX IF NOT EXISTS idx_bot_users_reachable ON bot_users(bot_id, is_banned, is_reachable);
            CREATE INDEX IF NOT EXISTS idx_clone_requests_status ON clone_requests(status, created_at);
            CREATE INDEX IF NOT EXISTS idx_bot_channels_bot ON bot_channels(bot_id);
            CREATE INDEX IF NOT EXISTS idx_scheduled_dms_due ON scheduled_dms(status, run_at_utc);
            CREATE TABLE IF NOT EXISTS bot_broadcast_logs (
                log_id INTEGER PRIMARY KEY AUTOINCREMENT,
                bot_id INTEGER NOT NULL,
                triggered_by INTEGER NOT NULL,
                is_owner INTEGER DEFAULT 0,
                created_at TEXT NOT NULL,
                FOREIGN KEY (bot_id) REFERENCES bots(bot_id) ON DELETE CASCADE
            );

            CREATE INDEX IF NOT EXISTS idx_scheduled_bc_due ON scheduled_broadcasts(status, run_at_utc);
            CREATE INDEX IF NOT EXISTS idx_bot_bc_logs_quota ON bot_broadcast_logs(bot_id, is_owner, created_at);
            """
        )
        await self._run_migrations()
        await self.conn.commit()

    async def _run_migrations(self) -> None:
        """Ensure newer columns exist if upgrading an older DB file."""
        assert self.conn is not None
        migrations = [
            ("bots", "support_relay_enabled", "INTEGER DEFAULT 0"),
            ("bots", "leave_cooldown_sec", "INTEGER DEFAULT 21600"),
            ("bots", "unlimited_join_dm", "INTEGER DEFAULT 0"),
            ("bots", "auto_reply_join_post", "INTEGER DEFAULT 0"),
            ("bots", "unlimited_broadcast", "INTEGER DEFAULT 0"),
            ("dm_templates", "drip_enabled", "INTEGER DEFAULT 0"),
            ("dm_templates", "drip_delay_sec", "INTEGER DEFAULT 600"),
            ("dm_templates", "drip_html_text", "TEXT DEFAULT ''"),
            ("dm_templates", "drip_media_file_id", "TEXT"),
            ("dm_templates", "drip_media_type", "TEXT"),
            ("dm_templates", "drip_buttons_json", "TEXT DEFAULT '[]'"),
        ]
        for table, col, col_def in migrations:
            cur = await self.conn.execute(f"PRAGMA table_info({table})")
            cols = {row["name"] for row in await cur.fetchall()}
            if col not in cols:
                await self.conn.execute(f"ALTER TABLE {table} ADD COLUMN {col} {col_def}")
        # Cleanly remove deprecated unused system button keys from existing DBs
        await self.conn.execute("DELETE FROM ui_buttons WHERE button_key IN ('add_channel', 'add_group', 'my_channels')")

    async def preload_caches(self) -> None:
        assert self.conn is not None
        self.clear_all_caches()
        cur = await self.conn.execute("SELECT * FROM bots")
        for row in await cur.fetchall():
            d = dict(row)
            self._bots_cache[d["bot_id"]] = d
            if int(d.get("is_master", 0)) == 1:
                self.master_bot_id = int(d["bot_id"])

        cur = await self.conn.execute("SELECT * FROM dm_templates")
        for row in await cur.fetchall():
            d = dict(row)
            self._templates_cache[(d["bot_id"], d["trigger_type"])] = d

        cur = await self.conn.execute("SELECT * FROM bot_channels")
        for row in await cur.fetchall():
            d = dict(row)
            self._channels_cache[(d["bot_id"], d["chat_id"])] = d

        cur = await self.conn.execute("SELECT * FROM channel_dm_overrides")
        for row in await cur.fetchall():
            d = dict(row)
            self._overrides_cache[(d["bot_id"], d["chat_id"], d["trigger_type"])] = d

        cur = await self.conn.execute("SELECT * FROM ui_screens")
        for row in await cur.fetchall():
            d = dict(row)
            self._screens_cache[(d["bot_id"], d["screen_key"])] = d

        cur = await self.conn.execute("SELECT * FROM ui_buttons")
        for row in await cur.fetchall():
            d = dict(row)
            self._buttons_cache.setdefault(d["bot_id"], {})[d["button_key"]] = d

        cur = await self.conn.execute("SELECT bot_id, user_id FROM bot_admins")
        for row in await cur.fetchall():
            self._admins_cache.setdefault(row["bot_id"], set()).add(row["user_id"])

        cur = await self.conn.execute("SELECT value FROM global_settings WHERE key = 'support_link'")
        srow = await cur.fetchone()
        self._support_link_cache = str(srow["value"]).strip() if srow else ""

    async def seed_bot_defaults(self, bot_id: int) -> None:
        assert self.conn is not None
        now = utc_now_iso()
        async with self._write_lock:
            for ttype, html_txt in DEFAULT_DM_TEMPLATES.items():
                await self.conn.execute(
                    """
                    INSERT OR IGNORE INTO dm_templates
                    (bot_id, trigger_type, enabled, html_text, buttons_json, updated_at)
                    VALUES (?, ?, 1, ?, '[]', ?)
                    """,
                    (bot_id, ttype, html_txt, now),
                )
            for skey, html_txt in DEFAULT_UI_SCREENS.items():
                await self.conn.execute(
                    """
                    INSERT OR IGNORE INTO ui_screens
                    (bot_id, screen_key, html_text, default_html_text)
                    VALUES (?, ?, ?, ?)
                    """,
                    (bot_id, skey, html_txt, html_txt),
                )
            for bkey, (label, style, icon_id) in DEFAULT_UI_BUTTONS.items():
                await self.conn.execute(
                    """
                    INSERT OR IGNORE INTO ui_buttons
                    (bot_id, button_key, text, style, icon_custom_emoji_id, default_text, default_style, default_icon_id)
                    VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                    """,
                    (bot_id, bkey, label, style, icon_id, label, style, icon_id),
                )
            await self.conn.commit()
        await self._refresh_bot_subcaches(bot_id)

    async def _refresh_bot_subcaches(self, bot_id: int) -> None:
        assert self.conn is not None
        cur = await self.conn.execute("SELECT * FROM dm_templates WHERE bot_id = ?", (bot_id,))
        for row in await cur.fetchall():
            d = dict(row)
            self._templates_cache[(bot_id, d["trigger_type"])] = d

        cur = await self.conn.execute("SELECT * FROM ui_screens WHERE bot_id = ?", (bot_id,))
        for row in await cur.fetchall():
            d = dict(row)
            self._screens_cache[(bot_id, d["screen_key"])] = d

        cur = await self.conn.execute("SELECT * FROM ui_buttons WHERE bot_id = ?", (bot_id,))
        btns: Dict[str, Dict[str, Any]] = {}
        for row in await cur.fetchall():
            d = dict(row)
            btns[d["button_key"]] = d
        self._buttons_cache[bot_id] = btns

    # -------------------- BOTS CRUD --------------------

    def get_bot_cached(self, bot_id: int) -> Optional[Dict[str, Any]]:
        return self._bots_cache.get(bot_id)

    def get_all_bots_cached(self) -> List[Dict[str, Any]]:
        return sorted(
            self._bots_cache.values(),
            key=lambda b: (0 if b.get("is_master") else 1, b.get("created_at", "")),
        )

    async def upsert_bot(
        self,
        bot_id: int,
        username: str,
        first_name: str,
        encrypted_token: str,
        owner_user_id: int,
        admin_id: int,
        is_master: int = 0,
        status: str = "running",
    ) -> None:
        assert self.conn is not None
        now = utc_now_iso()
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO bots (
                    bot_id, username, first_name, encrypted_token,
                    owner_user_id, admin_id, is_master, status, created_at, started_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(bot_id) DO UPDATE SET
                    username = excluded.username,
                    first_name = excluded.first_name,
                    encrypted_token = excluded.encrypted_token,
                    status = excluded.status,
                    started_at = excluded.started_at
                """,
                (bot_id, username, first_name, encrypted_token, owner_user_id, admin_id, is_master, status, now, now),
            )
            await self.conn.commit()
        cur = await self.conn.execute("SELECT * FROM bots WHERE bot_id = ?", (bot_id,))
        row = await cur.fetchone()
        if row:
            self._bots_cache[bot_id] = dict(row)
        if is_master == 1:
            self.master_bot_id = bot_id
        await self.seed_bot_defaults(bot_id)

    async def update_bot_fields(self, bot_id: int, **fields: Any) -> None:
        assert self.conn is not None
        if not fields:
            return
        cols = ", ".join(f"{k} = ?" for k in fields.keys())
        vals = list(fields.values()) + [bot_id]
        async with self._write_lock:
            await self.conn.execute(f"UPDATE bots SET {cols} WHERE bot_id = ?", vals)
            await self.conn.commit()
        cur = await self.conn.execute("SELECT * FROM bots WHERE bot_id = ?", (bot_id,))
        row = await cur.fetchone()
        if row:
            self._bots_cache[bot_id] = dict(row)

    async def set_bot_status(self, bot_id: int, status: str, last_error: str = "") -> None:
        fields: Dict[str, Any] = {"status": status, "last_error": last_error}
        if status == "running":
            fields["started_at"] = utc_now_iso()
        await self.update_bot_fields(bot_id, **fields)

    async def delete_bot(self, bot_id: int) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute("DELETE FROM bots WHERE bot_id = ?", (bot_id,))
            await self.conn.commit()
        self._bots_cache.pop(bot_id, None)
        self._buttons_cache.pop(bot_id, None)
        self._admins_cache.pop(bot_id, None)
        for k in [k for k in self._templates_cache if k[0] == bot_id]:
            self._templates_cache.pop(k, None)
        for k in [k for k in self._channels_cache if k[0] == bot_id]:
            self._channels_cache.pop(k, None)
        for k in [k for k in self._overrides_cache if k[0] == bot_id]:
            self._overrides_cache.pop(k, None)
        for k in [k for k in self._screens_cache if k[0] == bot_id]:
            self._screens_cache.pop(k, None)

    def count_clones(self) -> int:
        return sum(1 for b in self._bots_cache.values() if not b.get("is_master"))

    def get_user_clones(self, user_id: int) -> List[Dict[str, Any]]:
        return [
            b
            for b in self._bots_cache.values()
            if not b.get("is_master") and (b.get("owner_user_id") == user_id or b.get("admin_id") == user_id)
        ]

    # -------------------- CLONE REQUESTS --------------------

    async def create_clone_request(
        self,
        requester_id: int,
        requester_name: str,
        requester_username: str,
        bot_id: int,
        bot_username: str,
        bot_first_name: str,
        encrypted_token: str,
        requested_admin_id: int,
    ) -> int:
        assert self.conn is not None
        now = utc_now_iso()
        async with self._write_lock:
            cur = await self.conn.execute(
                """
                INSERT INTO clone_requests (
                    requester_id, requester_name, requester_username,
                    bot_id, bot_username, bot_first_name, encrypted_token,
                    requested_admin_id, status, created_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'pending', ?)
                """,
                (
                    requester_id,
                    requester_name,
                    requester_username or "",
                    bot_id,
                    bot_username,
                    bot_first_name,
                    encrypted_token,
                    requested_admin_id,
                    now,
                ),
            )
            await self.conn.commit()
            return int(cur.lastrowid or 0)

    async def has_pending_request_for_bot(self, bot_id: int) -> bool:
        assert self.conn is not None
        cur = await self.conn.execute(
            "SELECT 1 FROM clone_requests WHERE bot_id = ? AND status = 'pending' LIMIT 1",
            (bot_id,),
        )
        return (await cur.fetchone()) is not None

    async def get_clone_request(self, request_id: int) -> Optional[Dict[str, Any]]:
        assert self.conn is not None
        cur = await self.conn.execute("SELECT * FROM clone_requests WHERE request_id = ?", (request_id,))
        row = await cur.fetchone()
        return dict(row) if row else None

    async def list_pending_clone_requests(self) -> List[Dict[str, Any]]:
        assert self.conn is not None
        cur = await self.conn.execute(
            "SELECT * FROM clone_requests WHERE status = 'pending' ORDER BY request_id DESC"
        )
        return [dict(r) for r in await cur.fetchall()]

    async def count_pending_clone_requests(self) -> int:
        assert self.conn is not None
        cur = await self.conn.execute("SELECT COUNT(*) AS c FROM clone_requests WHERE status = 'pending'")
        row = await cur.fetchone()
        return int(row["c"]) if row else 0

    async def set_clone_request_owner_msg(self, request_id: int, owner_msg_id: int) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                "UPDATE clone_requests SET owner_msg_id = ? WHERE request_id = ?",
                (owner_msg_id, request_id),
            )
            await self.conn.commit()

    async def resolve_clone_request(self, request_id: int, status: str, decline_reason: str = "") -> None:
        assert self.conn is not None
        now = utc_now_iso()
        async with self._write_lock:
            if status == "declined":
                await self.conn.execute(
                    """
                    UPDATE clone_requests
                    SET status = 'declined', decline_reason = ?, encrypted_token = '', reviewed_at = ?
                    WHERE request_id = ?
                    """,
                    (decline_reason, now, request_id),
                )
            else:
                await self.conn.execute(
                    "UPDATE clone_requests SET status = ?, reviewed_at = ? WHERE request_id = ?",
                    (status, now, request_id),
                )
            await self.conn.commit()

    # -------------------- CO-ADMINS --------------------

    def get_coadmins_cached(self, bot_id: int) -> Set[int]:
        return set(self._admins_cache.get(bot_id, set()))

    def is_bot_admin(self, bot_id: int, user_id: int, owner_id: int) -> bool:
        if user_id == owner_id:
            return True
        b = self._bots_cache.get(bot_id)
        if b and int(b.get("admin_id", 0)) == user_id:
            return True
        return user_id in self._admins_cache.get(bot_id, set())

    async def add_coadmin(self, bot_id: int, user_id: int, added_by: int) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                "INSERT OR IGNORE INTO bot_admins (bot_id, user_id, added_by, added_at) VALUES (?, ?, ?, ?)",
                (bot_id, user_id, added_by, utc_now_iso()),
            )
            await self.conn.commit()
        self._admins_cache.setdefault(bot_id, set()).add(user_id)

    async def remove_coadmin(self, bot_id: int, user_id: int) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute("DELETE FROM bot_admins WHERE bot_id = ? AND user_id = ?", (bot_id, user_id))
            await self.conn.commit()
        if bot_id in self._admins_cache:
            self._admins_cache[bot_id].discard(user_id)

    # -------------------- USERS (DEBOUNCED TOUCH + ANALYTICS) --------------------

    async def touch_user(
        self,
        bot_id: int,
        user_id: int,
        username: Optional[str],
        first_name: Optional[str],
        source: str = "start",
    ) -> bool:
        """Upsert user with 300s debounce cache. Returns True if brand-new user."""
        assert self.conn is not None
        uname = (username or "").lstrip("@")
        fname = (first_name or "User")[:128]
        now_mono = time.monotonic()
        key = (bot_id, user_id)

        cached = self._user_touch_cache.get(key)
        if cached is not None:
            c_uname, c_fname, c_ts = cached
            if c_uname == uname and c_fname == fname and (now_mono - c_ts) < 300.0:
                return False

        now_iso = utc_now_iso()
        is_new = False
        async with self._write_lock:
            cur = await self.conn.execute(
                "SELECT 1 FROM bot_users WHERE bot_id = ? AND user_id = ?",
                (bot_id, user_id),
            )
            exists = (await cur.fetchone()) is not None
            if not exists:
                is_new = True
                await self.conn.execute(
                    """
                    INSERT OR IGNORE INTO bot_users
                    (bot_id, user_id, username, first_name, source, is_banned, is_reachable, joined_at, last_seen)
                    VALUES (?, ?, ?, ?, ?, 0, 1, ?, ?)
                    """,
                    (bot_id, user_id, uname, fname, source, now_iso, now_iso),
                )
            else:
                await self.conn.execute(
                    """
                    UPDATE bot_users
                    SET username = ?, first_name = ?, last_seen = ?,
                        is_reachable = CASE WHEN ? = 'start' THEN 1 ELSE is_reachable END
                    WHERE bot_id = ? AND user_id = ?
                    """,
                    (uname, fname, now_iso, source, bot_id, user_id),
                )
            await self.conn.commit()

        if len(self._user_touch_cache) >= 100000:
            self._user_touch_cache.clear()
        self._user_touch_cache[key] = (uname, fname, now_mono)

        if is_new:
            self.bump_stat(bot_id, "new_users", 1)
        return is_new

    async def get_user(self, bot_id: int, user_id: int) -> Optional[Dict[str, Any]]:
        assert self.conn is not None
        cur = await self.conn.execute(
            "SELECT * FROM bot_users WHERE bot_id = ? AND user_id = ?",
            (bot_id, user_id),
        )
        row = await cur.fetchone()
        return dict(row) if row else None

    async def search_user(self, bot_id: int, query: str) -> Optional[Dict[str, Any]]:
        assert self.conn is not None
        q = query.strip().lstrip("@")
        if not q:
            return None
        if q.isdigit():
            return await self.get_user(bot_id, int(q))
        cur = await self.conn.execute(
            "SELECT * FROM bot_users WHERE bot_id = ? AND LOWER(username) = LOWER(?) LIMIT 1",
            (bot_id, q),
        )
        row = await cur.fetchone()
        return dict(row) if row else None

    async def set_user_banned(self, bot_id: int, user_id: int, banned: bool) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                "UPDATE bot_users SET is_banned = ? WHERE bot_id = ? AND user_id = ?",
                (1 if banned else 0, bot_id, user_id),
            )
            await self.conn.commit()

    async def set_user_reachable(self, bot_id: int, user_id: int, reachable: bool) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                "UPDATE bot_users SET is_reachable = ? WHERE bot_id = ? AND user_id = ?",
                (1 if reachable else 0, bot_id, user_id),
            )
            await self.conn.commit()

    async def prune_unreachable_users(self, bot_id: int) -> int:
        assert self.conn is not None
        async with self._write_lock:
            cur = await self.conn.execute(
                "DELETE FROM bot_users WHERE bot_id = ? AND is_reachable = 0",
                (bot_id,),
            )
            await self.conn.commit()
            return int(cur.rowcount or 0)

    async def count_broadcast_targets(self, bot_id: int, target: str) -> int:
        assert self.conn is not None
        where, params = self._target_where_clause(bot_id, target)
        cur = await self.conn.execute(f"SELECT COUNT(*) AS c FROM bot_users WHERE {where}", params)
        row = await cur.fetchone()
        return int(row["c"]) if row else 0

    def _target_where_clause(self, bot_id: int, target: str) -> Tuple[str, List[Any]]:
        where = "bot_id = ? AND is_banned = 0 AND is_reachable = 1"
        params: List[Any] = [bot_id]
        if target == "active_24h":
            cutoff = (datetime.now(timezone.utc) - timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
            where += " AND last_seen >= ?"
            params.append(cutoff)
        elif target == "active_7d":
            cutoff = (datetime.now(timezone.utc) - timedelta(days=7)).strftime("%Y-%m-%d %H:%M:%S")
            where += " AND last_seen >= ?"
            params.append(cutoff)
        elif target == "join_request":
            where += " AND source = 'join_request'"
        return where, params

    async def iter_broadcast_user_ids(self, bot_id: int, target: str, chunk_size: int = 1000):
        """Stream user_ids in low-RAM chunks using keyset pagination."""
        assert self.conn is not None
        where, base_params = self._target_where_clause(bot_id, target)
        last_uid = -1
        while True:
            cur = await self.conn.execute(
                f"SELECT user_id FROM bot_users WHERE {where} AND user_id > ? ORDER BY user_id ASC LIMIT ?",
                base_params + [last_uid, chunk_size],
            )
            rows = await cur.fetchall()
            if not rows:
                break
            chunk = [int(r["user_id"]) for r in rows]
            last_uid = chunk[-1]
            yield chunk

    async def export_bot_users_csv(self, bot_id: int, dest_path: str) -> int:
        assert self.conn is not None
        count = 0
        with open(dest_path, "w", newline="", encoding="utf-8") as fh:
            writer = csv.writer(fh)
            writer.writerow(["user_id", "username", "first_name", "source", "is_reachable", "is_banned", "joined_at", "last_seen"])
            last_uid = -1
            while True:
                cur = await self.conn.execute(
                    """
                    SELECT user_id, username, first_name, source, is_reachable, is_banned, joined_at, last_seen
                    FROM bot_users WHERE bot_id = ? AND user_id > ? ORDER BY user_id ASC LIMIT 2000
                    """,
                    (bot_id, last_uid),
                )
                rows = await cur.fetchall()
                if not rows:
                    break
                for r in rows:
                    writer.writerow([
                        r["user_id"], r["username"], r["first_name"], r["source"],
                        r["is_reachable"], r["is_banned"], r["joined_at"], r["last_seen"],
                    ])
                    count += 1
                last_uid = int(rows[-1]["user_id"])
        return count

    # -------------------- CHANNELS & PER-CHANNEL OVERRIDES --------------------

    def get_channel_cached(self, bot_id: int, chat_id: int) -> Optional[Dict[str, Any]]:
        return self._channels_cache.get((bot_id, chat_id))

    def list_bot_channels_cached(self, bot_id: int) -> List[Dict[str, Any]]:
        return sorted(
            [c for (bid, _), c in self._channels_cache.items() if bid == bot_id],
            key=lambda c: c.get("added_at", ""),
            reverse=True,
        )

    async def upsert_channel(
        self,
        bot_id: int,
        chat_id: int,
        title: str,
        chat_type: str = "channel",
        added_by: int = 0,
    ) -> None:
        assert self.conn is not None
        now = utc_now_iso()
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO bot_channels (bot_id, chat_id, title, chat_type, added_by, added_at)
                VALUES (?, ?, ?, ?, ?, ?)
                ON CONFLICT(bot_id, chat_id) DO UPDATE SET
                    title = excluded.title,
                    chat_type = excluded.chat_type
                """,
                (bot_id, chat_id, title[:255], chat_type, added_by, now),
            )
            await self.conn.commit()
        cur = await self.conn.execute(
            "SELECT * FROM bot_channels WHERE bot_id = ? AND chat_id = ?",
            (bot_id, chat_id),
        )
        row = await cur.fetchone()
        if row:
            self._channels_cache[(bot_id, chat_id)] = dict(row)

    async def update_channel_fields(self, bot_id: int, chat_id: int, **fields: Any) -> None:
        assert self.conn is not None
        if not fields:
            return
        cols = ", ".join(f"{k} = ?" for k in fields.keys())
        vals = list(fields.values()) + [bot_id, chat_id]
        async with self._write_lock:
            await self.conn.execute(
                f"UPDATE bot_channels SET {cols} WHERE bot_id = ? AND chat_id = ?",
                vals,
            )
            await self.conn.commit()
        cur = await self.conn.execute(
            "SELECT * FROM bot_channels WHERE bot_id = ? AND chat_id = ?",
            (bot_id, chat_id),
        )
        row = await cur.fetchone()
        if row:
            self._channels_cache[(bot_id, chat_id)] = dict(row)

    async def delete_channel(self, bot_id: int, chat_id: int) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                "DELETE FROM bot_channels WHERE bot_id = ? AND chat_id = ?",
                (bot_id, chat_id),
            )
            await self.conn.execute(
                "DELETE FROM channel_dm_overrides WHERE bot_id = ? AND chat_id = ?",
                (bot_id, chat_id),
            )
            await self.conn.commit()
        self._channels_cache.pop((bot_id, chat_id), None)
        for t in ("join_request", "leave"):
            self._overrides_cache.pop((bot_id, chat_id, t), None)

    def get_channel_override_cached(self, bot_id: int, chat_id: int, trigger_type: str) -> Optional[Dict[str, Any]]:
        return self._overrides_cache.get((bot_id, chat_id, trigger_type))

    async def upsert_channel_override(
        self,
        bot_id: int,
        chat_id: int,
        trigger_type: str,
        **fields: Any,
    ) -> Dict[str, Any]:
        assert self.conn is not None
        existing = self._overrides_cache.get((bot_id, chat_id, trigger_type))
        now = utc_now_iso()
        data = {
            "use_custom": existing["use_custom"] if existing else 0,
            "html_text": existing["html_text"] if existing else DEFAULT_DM_TEMPLATES.get(trigger_type, ""),
            "media_file_id": existing["media_file_id"] if existing else None,
            "media_type": existing["media_type"] if existing else None,
            "buttons_json": existing["buttons_json"] if existing else "[]",
        }
        data.update(fields)
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO channel_dm_overrides
                (bot_id, chat_id, trigger_type, use_custom, html_text, media_file_id, media_type, buttons_json, updated_at)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(bot_id, chat_id, trigger_type) DO UPDATE SET
                    use_custom = excluded.use_custom,
                    html_text = excluded.html_text,
                    media_file_id = excluded.media_file_id,
                    media_type = excluded.media_type,
                    buttons_json = excluded.buttons_json,
                    updated_at = excluded.updated_at
                """,
                (
                    bot_id,
                    chat_id,
                    trigger_type,
                    data["use_custom"],
                    data["html_text"],
                    data["media_file_id"],
                    data["media_type"],
                    data["buttons_json"],
                    now,
                ),
            )
            await self.conn.commit()
        cur = await self.conn.execute(
            "SELECT * FROM channel_dm_overrides WHERE bot_id = ? AND chat_id = ? AND trigger_type = ?",
            (bot_id, chat_id, trigger_type),
        )
        row = dict(await cur.fetchone())  # type: ignore[arg-type]
        self._overrides_cache[(bot_id, chat_id, trigger_type)] = row
        return row

    # -------------------- DM TEMPLATES --------------------

    def get_template_cached(self, bot_id: int, trigger_type: str) -> Dict[str, Any]:
        tpl = self._templates_cache.get((bot_id, trigger_type))
        if tpl:
            return tpl
        return {
            "bot_id": bot_id,
            "trigger_type": trigger_type,
            "enabled": 1,
            "html_text": DEFAULT_DM_TEMPLATES.get(trigger_type, "Hello {first_name}!"),
            "media_file_id": None,
            "media_type": None,
            "buttons_json": "[]",
            "delay_sec": 0,
            "auto_delete_sec": 0,
            "disable_web_preview": 1,
            "protect_content": 0,
            "drip_enabled": 0,
            "drip_delay_sec": 600,
            "drip_html_text": "",
            "drip_media_file_id": None,
            "drip_media_type": None,
            "drip_buttons_json": "[]",
            "updated_at": utc_now_iso(),
        }

    async def update_template(self, bot_id: int, trigger_type: str, **fields: Any) -> Dict[str, Any]:
        assert self.conn is not None
        cur_data = dict(self.get_template_cached(bot_id, trigger_type))
        cur_data.update(fields)
        now = utc_now_iso()
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO dm_templates (
                    bot_id, trigger_type, enabled, html_text, media_file_id, media_type,
                    buttons_json, delay_sec, auto_delete_sec, disable_web_preview, protect_content,
                    drip_enabled, drip_delay_sec, drip_html_text, drip_media_file_id, drip_media_type,
                    drip_buttons_json, updated_at
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(bot_id, trigger_type) DO UPDATE SET
                    enabled = excluded.enabled,
                    html_text = excluded.html_text,
                    media_file_id = excluded.media_file_id,
                    media_type = excluded.media_type,
                    buttons_json = excluded.buttons_json,
                    delay_sec = excluded.delay_sec,
                    auto_delete_sec = excluded.auto_delete_sec,
                    disable_web_preview = excluded.disable_web_preview,
                    protect_content = excluded.protect_content,
                    drip_enabled = excluded.drip_enabled,
                    drip_delay_sec = excluded.drip_delay_sec,
                    drip_html_text = excluded.drip_html_text,
                    drip_media_file_id = excluded.drip_media_file_id,
                    drip_media_type = excluded.drip_media_type,
                    drip_buttons_json = excluded.drip_buttons_json,
                    updated_at = excluded.updated_at
                """,
                (
                    bot_id, trigger_type,
                    int(cur_data.get("enabled", 1)),
                    cur_data.get("html_text", ""),
                    cur_data.get("media_file_id"),
                    cur_data.get("media_type"),
                    cur_data.get("buttons_json", "[]"),
                    int(cur_data.get("delay_sec", 0)),
                    int(cur_data.get("auto_delete_sec", 0)),
                    int(cur_data.get("disable_web_preview", 1)),
                    int(cur_data.get("protect_content", 0)),
                    int(cur_data.get("drip_enabled", 0)),
                    int(cur_data.get("drip_delay_sec", 600)),
                    cur_data.get("drip_html_text", ""),
                    cur_data.get("drip_media_file_id"),
                    cur_data.get("drip_media_type"),
                    cur_data.get("drip_buttons_json", "[]"),
                    now,
                ),
            )
            await self.conn.commit()
        cur = await self.conn.execute(
            "SELECT * FROM dm_templates WHERE bot_id = ? AND trigger_type = ?",
            (bot_id, trigger_type),
        )
        row = await cur.fetchone()
        if row:
            d = dict(row)
            self._templates_cache[(bot_id, trigger_type)] = d
            return d
        return cur_data

    async def reset_template(self, bot_id: int, trigger_type: str) -> Dict[str, Any]:
        return await self.update_template(
            bot_id,
            trigger_type,
            enabled=1,
            html_text=DEFAULT_DM_TEMPLATES.get(trigger_type, "Hello {first_name}!"),
            media_file_id=None,
            media_type=None,
            buttons_json="[]",
            delay_sec=0,
            auto_delete_sec=0,
            disable_web_preview=1,
            protect_content=0,
            drip_enabled=0,
            drip_delay_sec=600,
            drip_html_text="",
            drip_media_file_id=None,
            drip_media_type=None,
            drip_buttons_json="[]",
        )

    # -------------------- UI SCREENS & BUTTONS CMS --------------------

    def get_screen_cached(self, bot_id: int, screen_key: str) -> Dict[str, Any]:
        # Always inherit Owner's Master Bot CMS screens on Clone Bots
        if self.master_bot_id is not None:
            m_scr = self._screens_cache.get((self.master_bot_id, screen_key))
            if m_scr:
                return m_scr
        scr = self._screens_cache.get((bot_id, screen_key))
        if scr:
            return scr
        default_html = DEFAULT_UI_SCREENS.get(screen_key, "")
        return {
            "bot_id": bot_id,
            "screen_key": screen_key,
            "html_text": default_html,
            "media_file_id": None,
            "media_type": None,
            "default_html_text": default_html,
        }

    async def update_screen(
        self,
        bot_id: int,
        screen_key: str,
        html_text: str,
        media_file_id: Optional[str] = None,
        media_type: Optional[str] = None,
    ) -> None:
        assert self.conn is not None
        target_bid = self.master_bot_id if self.master_bot_id is not None else bot_id
        default_html = DEFAULT_UI_SCREENS.get(screen_key, html_text)
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO ui_screens (bot_id, screen_key, html_text, media_file_id, media_type, default_html_text)
                VALUES (?, ?, ?, ?, ?, ?)
                ON CONFLICT(bot_id, screen_key) DO UPDATE SET
                    html_text = excluded.html_text,
                    media_file_id = excluded.media_file_id,
                    media_type = excluded.media_type
                """,
                (target_bid, screen_key, html_text, media_file_id, media_type, default_html),
            )
            await self.conn.commit()
        cur = await self.conn.execute(
            "SELECT * FROM ui_screens WHERE bot_id = ? AND screen_key = ?",
            (target_bid, screen_key),
        )
        row = await cur.fetchone()
        if row:
            d = dict(row)
            self._screens_cache[(target_bid, screen_key)] = d
            self._screens_cache[(bot_id, screen_key)] = d

    async def reset_screen(self, bot_id: int, screen_key: str) -> None:
        default_html = DEFAULT_UI_SCREENS.get(screen_key, "")
        await self.update_screen(bot_id, screen_key, default_html, None, None)

    def get_ui_button_cfg(self, bot_id: int, button_key: str) -> Tuple[str, Optional[str], Optional[str]]:
        # Auto-inherit Owner's Master Bot button Premium Emojis, colors & labels on ALL Clone Bots
        if self.master_bot_id is not None:
            m_btn = self._buttons_cache.get(self.master_bot_id, {}).get(button_key)
            if m_btn:
                return m_btn["text"], m_btn.get("style"), m_btn.get("icon_custom_emoji_id")
        bot_btns = self._buttons_cache.get(bot_id, {})
        b = bot_btns.get(button_key)
        if b:
            return b["text"], b.get("style"), b.get("icon_custom_emoji_id")
        return DEFAULT_UI_BUTTONS.get(button_key, (button_key, None, None))

    def ui_btn(
        self,
        bot_id: int,
        button_key: str,
        callback_data: Optional[str] = None,
        url: Optional[str] = None,
        text_suffix: str = "",
        style_override: Optional[str] = None,
    ) -> InlineKeyboardButton:
        txt, style, icon_id = self.get_ui_button_cfg(bot_id, button_key)
        final_style = style_override if style_override is not None else style
        return make_inline_button(
            text=f"{txt}{text_suffix}",
            callback_data=callback_data,
            url=url,
            style=final_style,
            icon_custom_emoji_id=icon_id,
        )

    def list_ui_buttons_cached(self, bot_id: int) -> List[Dict[str, Any]]:
        src_bid = self.master_bot_id if self.master_bot_id is not None else bot_id
        bot_btns = self._buttons_cache.get(src_bid, {})
        result = []
        for k in DEFAULT_UI_BUTTONS.keys():
            if k in bot_btns:
                result.append(bot_btns[k])
            else:
                t, s, i = DEFAULT_UI_BUTTONS[k]
                result.append({
                    "bot_id": bot_id, "button_key": k, "text": t, "style": s,
                    "icon_custom_emoji_id": i, "default_text": t, "default_style": s, "default_icon_id": i,
                })
        return result

    async def update_ui_button(self, bot_id: int, button_key: str, **fields: Any) -> None:
        assert self.conn is not None
        if not fields:
            return
        target_bid = self.master_bot_id if self.master_bot_id is not None else bot_id
        cur_txt, cur_style, cur_icon = self.get_ui_button_cfg(target_bid, button_key)
        def_txt, def_style, def_icon = DEFAULT_UI_BUTTONS.get(button_key, (button_key, None, None))
        new_txt = fields.get("text", cur_txt)
        new_style = fields.get("style", cur_style)
        new_icon = fields.get("icon_custom_emoji_id", cur_icon)
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO ui_buttons (
                    bot_id, button_key, text, style, icon_custom_emoji_id,
                    default_text, default_style, default_icon_id
                ) VALUES (?, ?, ?, ?, ?, ?, ?, ?)
                ON CONFLICT(bot_id, button_key) DO UPDATE SET
                    text = excluded.text,
                    style = excluded.style,
                    icon_custom_emoji_id = excluded.icon_custom_emoji_id
                """,
                (target_bid, button_key, new_txt, new_style, new_icon, def_txt, def_style, def_icon),
            )
            await self.conn.commit()
        cur = await self.conn.execute(
            "SELECT * FROM ui_buttons WHERE bot_id = ? AND button_key = ?",
            (target_bid, button_key),
        )
        row = await cur.fetchone()
        if row:
            d = dict(row)
            self._buttons_cache.setdefault(target_bid, {})[button_key] = d
            self._buttons_cache.setdefault(bot_id, {})[button_key] = d

    async def reset_ui_button(self, bot_id: int, button_key: str) -> None:
        t, s, i = DEFAULT_UI_BUTTONS.get(button_key, (button_key, None, None))
        await self.update_ui_button(bot_id, button_key, text=t, style=s, icon_custom_emoji_id=i)

    def export_button_theme_json(self, bot_id: int) -> str:
        items = {}
        for b in self.list_ui_buttons_cached(bot_id):
            items[b["button_key"]] = {
                "text": b["text"],
                "style": b.get("style"),
                "icon": b.get("icon_custom_emoji_id"),
            }
        return json.dumps(items, ensure_ascii=False, separators=(",", ":"))

    async def import_button_theme_json(self, bot_id: int, raw_json: str) -> int:
        data = json.loads(raw_json)
        if not isinstance(data, dict):
            raise ValueError("Theme JSON must be an object.")
        updated = 0
        for k, v in data.items():
            if k not in DEFAULT_UI_BUTTONS or not isinstance(v, dict):
                continue
            txt = str(v.get("text", "")).strip()[:64]
            if not txt:
                continue
            st = v.get("style")
            if st not in VALID_BUTTON_STYLES:
                st = None
            ic = str(v.get("icon")).strip() if v.get("icon") else None
            await self.update_ui_button(bot_id, k, text=txt, style=st, icon_custom_emoji_id=ic)
            updated += 1
        return updated

    # -------------------- BATCHED STATS & REAL ANALYTICS --------------------

    def bump_stat(self, bot_id: int, field_name: str, delta: int = 1) -> None:
        if field_name not in STAT_FIELDS or delta == 0:
            return
        today = utc_today_str()
        self._pending_stats[(bot_id, today, field_name)] = self._pending_stats.get((bot_id, today, field_name), 0) + delta
        self._pending_stats[(bot_id, "ALL_TIME", field_name)] = self._pending_stats.get((bot_id, "ALL_TIME", field_name), 0) + delta

    def bump_channel_stat(self, bot_id: int, chat_id: int, field_name: str, delta: int = 1) -> None:
        if field_name not in ("join_dms_sent", "leave_dms_sent") or delta == 0:
            return
        self._pending_ch_stats[(bot_id, chat_id, field_name)] = self._pending_ch_stats.get((bot_id, chat_id, field_name), 0) + delta
        ch = self._channels_cache.get((bot_id, chat_id))
        if ch is not None:
            ch[field_name] = int(ch.get(field_name, 0)) + delta

    async def flush_stats(self) -> None:
        if self.conn is None:
            return
        if not self._pending_stats and not self._pending_ch_stats:
            return
        stats_snap = self._pending_stats
        ch_snap = self._pending_ch_stats
        self._pending_stats = {}
        self._pending_ch_stats = {}

        async with self._write_lock:
            for (bot_id, stat_date, field_name), delta in stats_snap.items():
                if bot_id not in self._bots_cache:
                    continue
                await self.conn.execute(
                    f"""
                    INSERT INTO bot_stats (bot_id, stat_date, {field_name})
                    VALUES (?, ?, ?)
                    ON CONFLICT(bot_id, stat_date) DO UPDATE SET
                        {field_name} = {field_name} + excluded.{field_name}
                    """,
                    (bot_id, stat_date, delta),
                )
            for (bot_id, chat_id, field_name), delta in ch_snap.items():
                await self.conn.execute(
                    f"UPDATE bot_channels SET {field_name} = {field_name} + ? WHERE bot_id = ? AND chat_id = ?",
                    (delta, bot_id, chat_id),
                )
            await self.conn.commit()

    async def get_bot_analytics(self, bot_id: int) -> Dict[str, Any]:
        assert self.conn is not None
        await self.flush_stats()
        today = utc_today_str()
        c24 = (datetime.now(timezone.utc) - timedelta(hours=24)).strftime("%Y-%m-%d %H:%M:%S")
        c7d = (datetime.now(timezone.utc) - timedelta(days=7)).strftime("%Y-%m-%d %H:%M:%S")

        cur = await self.conn.execute(
            """
            SELECT
                COUNT(*) AS total_users,
                SUM(CASE WHEN is_reachable = 1 AND is_banned = 0 THEN 1 ELSE 0 END) AS reachable_users,
                SUM(CASE WHEN is_banned = 1 THEN 1 ELSE 0 END) AS banned_users,
                SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END) AS active_24h,
                SUM(CASE WHEN last_seen >= ? THEN 1 ELSE 0 END) AS active_7d
            FROM bot_users WHERE bot_id = ?
            """,
            (c24, c7d, bot_id),
        )
        u_row = dict(await cur.fetchone())  # type: ignore[arg-type]

        cur = await self.conn.execute(
            "SELECT * FROM bot_stats WHERE bot_id = ? AND stat_date = ?",
            (bot_id, today),
        )
        t_row = await cur.fetchone()
        td = dict(t_row) if t_row else {}

        cur = await self.conn.execute(
            "SELECT * FROM bot_stats WHERE bot_id = ? AND stat_date = 'ALL_TIME'",
            (bot_id,),
        )
        a_row = await cur.fetchone()
        at = dict(a_row) if a_row else {}

        total_ch = len(self.list_bot_channels_cached(bot_id))
        req_today = int(td.get("join_dms_sent", 0))
        leave_today = int(td.get("leave_dms_sent", 0))
        start_today = int(td.get("start_dms_sent", 0))
        dms_today = req_today + leave_today + start_today

        req_all = int(at.get("join_dms_sent", 0))
        leave_all = int(at.get("leave_dms_sent", 0))
        start_all = int(at.get("start_dms_sent", 0))
        all_dms = req_all + leave_all + start_all
        all_failed = int(at.get("join_dms_failed", 0)) + int(at.get("leave_dms_failed", 0))
        success_pct = round((all_dms / (all_dms + all_failed) * 100.0), 1) if (all_dms + all_failed) > 0 else 100.0

        return {
            "total_users": int(u_row.get("total_users") or 0),
            "reachable_users": int(u_row.get("reachable_users") or 0),
            "banned_users": int(u_row.get("banned_users") or 0),
            "active_24h": int(u_row.get("active_24h") or 0),
            "active_7d": int(u_row.get("active_7d") or 0),
            "total_channels": total_ch,
            "new_today": int(td.get("new_users", 0)),
            "req_today": req_today,
            "leave_today": leave_today,
            "start_today": start_today,
            "dms_today": dms_today,
            "join_approved_all": int(at.get("join_approved", 0)),
            "join_dms_all": req_all,
            "leave_dms_all": leave_all,
            "start_dms_all": start_all,
            "all_time_dms": all_dms,
            "broadcasts_all": int(at.get("broadcasts_sent", 0)),
            "success_pct": success_pct,
        }

    async def get_fleet_summary(self) -> Dict[str, Any]:
        assert self.conn is not None
        await self.flush_stats()
        today = utc_today_str()
        cur = await self.conn.execute("SELECT bot_id, COUNT(*) AS c FROM bot_users GROUP BY bot_id")
        per_bot_users = {int(r["bot_id"]): int(r["c"]) for r in await cur.fetchall()}

        cur = await self.conn.execute(
            "SELECT SUM(start_dms_sent + join_dms_sent + leave_dms_sent) AS dms FROM bot_stats WHERE stat_date = ?",
            (today,),
        )
        row = await cur.fetchone()
        dms_today = int(row["dms"] or 0) if row else 0

        bots = self.get_all_bots_cached()
        running = sum(1 for b in bots if b.get("status") == "running")
        stopped = len(bots) - running
        return {
            "total_bots": len(bots),
            "running_bots": running,
            "stopped_bots": stopped,
            "total_network_users": sum(per_bot_users.values()),
            "dms_today": dms_today,
            "per_bot_users": per_bot_users,
        }

    # -------------------- CAMPAIGNS (FEATURE 4) --------------------

    async def create_campaign(self, bot_id: int, code: str, title: str) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO campaigns (bot_id, code, title, total_clicks, unique_new_users, created_at)
                VALUES (?, ?, ?, 0, 0, ?)
                """,
                (bot_id, code, title[:100], utc_now_iso()),
            )
            await self.conn.commit()

    async def record_campaign_hit(self, bot_id: int, code: str, is_new_user: bool) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                """
                UPDATE campaigns
                SET total_clicks = total_clicks + 1,
                    unique_new_users = unique_new_users + ?
                WHERE bot_id = ? AND code = ?
                """,
                (1 if is_new_user else 0, bot_id, code),
            )
            await self.conn.commit()

    async def list_campaigns(self, bot_id: int) -> List[Dict[str, Any]]:
        assert self.conn is not None
        cur = await self.conn.execute(
            "SELECT * FROM campaigns WHERE bot_id = ? ORDER BY total_clicks DESC, created_at DESC",
            (bot_id,),
        )
        return [dict(r) for r in await cur.fetchall()]

    async def delete_campaign(self, bot_id: int, code: str) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute("DELETE FROM campaigns WHERE bot_id = ? AND code = ?", (bot_id, code))
            await self.conn.commit()

    # -------------------- SCHEDULED DRIP DMS (FEATURE 2) --------------------

    async def enqueue_scheduled_dm(
        self,
        bot_id: int,
        user_id: int,
        trigger_type: str,
        payload: Dict[str, Any],
        delay_sec: int,
    ) -> None:
        assert self.conn is not None
        run_at = (datetime.now(timezone.utc) + timedelta(seconds=max(10, delay_sec))).strftime("%Y-%m-%d %H:%M:%S")
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO scheduled_dms (bot_id, user_id, trigger_type, payload_json, run_at_utc, status)
                VALUES (?, ?, ?, ?, ?, 'pending')
                """,
                (bot_id, user_id, trigger_type, json.dumps(payload, ensure_ascii=False), run_at),
            )
            await self.conn.commit()

    async def pop_due_scheduled_dms(self, limit: int = 100) -> List[Dict[str, Any]]:
        assert self.conn is not None
        now = utc_now_iso()
        async with self._write_lock:
            cur = await self.conn.execute(
                """
                SELECT * FROM scheduled_dms
                WHERE status = 'pending' AND run_at_utc <= ?
                ORDER BY job_id ASC LIMIT ?
                """,
                (now, limit),
            )
            rows = [dict(r) for r in await cur.fetchall()]
            if rows:
                ids = [r["job_id"] for r in rows]
                qmarks = ",".join("?" * len(ids))
                await self.conn.execute(
                    f"UPDATE scheduled_dms SET status = 'done' WHERE job_id IN ({qmarks})",
                    ids,
                )
                await self.conn.commit()
            return rows

    # -------------------- SCHEDULED BROADCASTS (FEATURE 3) --------------------

    async def create_scheduled_broadcast(
        self,
        bot_id: int,
        is_global: int,
        mode: str,
        target: str,
        content: Dict[str, Any],
        buttons_json: str,
        run_at_utc: str,
        created_by: int,
    ) -> int:
        assert self.conn is not None
        async with self._write_lock:
            cur = await self.conn.execute(
                """
                INSERT INTO scheduled_broadcasts
                (bot_id, is_global, mode, target, content_json, buttons_json, run_at_utc, created_by, status)
                VALUES (?, ?, ?, ?, ?, ?, ?, ?, 'pending')
                """,
                (bot_id, is_global, mode, target, json.dumps(content, ensure_ascii=False), buttons_json, run_at_utc, created_by),
            )
            await self.conn.commit()
            return int(cur.lastrowid or 0)

    async def list_scheduled_broadcasts(self, bot_id: Optional[int] = None, is_global: Optional[int] = None) -> List[Dict[str, Any]]:
        assert self.conn is not None
        conds = ["status = 'pending'"]
        params: List[Any] = []
        if bot_id is not None:
            conds.append("bot_id = ?")
            params.append(bot_id)
        if is_global is not None:
            conds.append("is_global = ?")
            params.append(is_global)
        cur = await self.conn.execute(
            f"SELECT * FROM scheduled_broadcasts WHERE {' AND '.join(conds)} ORDER BY run_at_utc ASC",
            params,
        )
        return [dict(r) for r in await cur.fetchall()]

    async def cancel_scheduled_broadcast(self, job_id: int) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute("UPDATE scheduled_broadcasts SET status = 'cancelled' WHERE job_id = ?", (job_id,))
            await self.conn.commit()

    async def pop_due_scheduled_broadcasts(self) -> List[Dict[str, Any]]:
        assert self.conn is not None
        now = utc_now_iso()
        async with self._write_lock:
            cur = await self.conn.execute(
                "SELECT * FROM scheduled_broadcasts WHERE status = 'pending' AND run_at_utc <= ? ORDER BY job_id ASC",
                (now,),
            )
            rows = [dict(r) for r in await cur.fetchall()]
            if rows:
                ids = [r["job_id"] for r in rows]
                qmarks = ",".join("?" * len(ids))
                await self.conn.execute(
                    f"UPDATE scheduled_broadcasts SET status = 'running' WHERE job_id IN ({qmarks})",
                    ids,
                )
                await self.conn.commit()
            return rows

    async def mark_scheduled_broadcast_done(self, job_id: int) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute("UPDATE scheduled_broadcasts SET status = 'done' WHERE job_id = ?", (job_id,))
            await self.conn.commit()

    # -------------------- CLONE BROADCAST QUOTA (15-DAY / 2-PER-MONTH) --------------------

    async def record_broadcast_usage(self, bot_id: int, triggered_by: int, is_owner: bool) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                """
                INSERT INTO bot_broadcast_logs (bot_id, triggered_by, is_owner, created_at)
                VALUES (?, ?, ?, ?)
                """,
                (bot_id, triggered_by, 1 if is_owner else 0, utc_now_iso()),
            )
            await self.conn.commit()

    async def check_clone_broadcast_quota(self, bot_id: int, owner_id: int) -> Tuple[bool, int, str]:
        """
        Enforces 1 broadcast every 15 days (max 2 per 30 days) for Clone Bot Admins,
        unless Owner enabled unlimited_broadcast for this bot.
        Returns (allowed, used_in_30d, status_message).
        """
        assert self.conn is not None
        brec = self.get_bot_cached(bot_id)
        if brec and int(brec.get("unlimited_broadcast", 0)) == 1:
            return True, 0, "♾️ Unlimited (Enabled by Owner)"
        now = datetime.now(timezone.utc)
        cutoff_30d = (now - timedelta(days=30)).strftime("%Y-%m-%d %H:%M:%S")
        cur = await self.conn.execute(
            """
            SELECT created_at FROM bot_broadcast_logs
            WHERE bot_id = ? AND is_owner = 0 AND created_at >= ?
            ORDER BY created_at DESC
            """,
            (bot_id, cutoff_30d),
        )
        past_times = [datetime.strptime(r["created_at"], "%Y-%m-%d %H:%M:%S").replace(tzinfo=timezone.utc) for r in await cur.fetchall()]

        # Also count pending non-owner scheduled broadcasts for this clone
        cur2 = await self.conn.execute(
            """
            SELECT run_at_utc FROM scheduled_broadcasts
            WHERE bot_id = ? AND is_global = 0 AND status = 'pending' AND created_by != ?
            """,
            (bot_id, owner_id),
        )
        pending_cnt = len(await cur2.fetchall())
        used_total = len(past_times) + pending_cnt

        def _fmt_rem(delta: timedelta) -> str:
            total_sec = max(60, int(delta.total_seconds()))
            days, rem = divmod(total_sec, 86400)
            hours, rem = divmod(rem, 3600)
            mins = rem // 60
            if days > 0:
                return f"{days}d {hours}h"
            return f"{hours}h {mins}m"

        if pending_cnt > 0:
            return False, used_total, "⏳ You already have a scheduled broadcast pending (cancel it first or wait 15 days after it runs)."

        if past_times:
            since_last = now - past_times[0]
            if since_last < timedelta(days=15):
                wait_str = _fmt_rem(timedelta(days=15) - since_last)
                return False, used_total, f"⏳ Cooldown active — next broadcast unlocks in <b>{wait_str}</b> (1 every 15 days)."

        if used_total >= 2 and len(past_times) >= 2:
            oldest = past_times[-1]
            wait_str = _fmt_rem((oldest + timedelta(days=30)) - now)
            return False, used_total, f"⏳ Monthly limit (2/30d) reached — next slot unlocks in <b>{wait_str}</b>."

        return True, used_total, f"🟢 Ready ({used_total}/2 used this month)"

    # -------------------- GLOBAL SETTINGS --------------------

    def get_support_url_cached(self, fallback_owner_id: int) -> str:
        val = (self._support_link_cache or "").strip()
        if val:
            return val
        return f"tg://user?id={fallback_owner_id}"

    async def set_support_link(self, raw_input: str) -> str:
        raw = (raw_input or "").strip()
        if not raw:
            normalized = ""
        elif raw.startswith("https://") or raw.startswith("http://") or raw.startswith("tg://"):
            normalized = raw
        else:
            uname = raw.lstrip("@").strip()
            normalized = f"https://t.me/{uname}" if uname else ""
        await self.set_global_setting("support_link", normalized)
        self._support_link_cache = normalized
        return normalized

    async def get_global_setting(self, key: str, default: str = "") -> str:
        assert self.conn is not None
        cur = await self.conn.execute("SELECT value FROM global_settings WHERE key = ?", (key,))
        row = await cur.fetchone()
        return str(row["value"]) if row else default

    async def set_global_setting(self, key: str, value: str) -> None:
        assert self.conn is not None
        async with self._write_lock:
            await self.conn.execute(
                "INSERT INTO global_settings (key, value) VALUES (?, ?) ON CONFLICT(key) DO UPDATE SET value = excluded.value",
                (key, str(value)),
            )
            await self.conn.commit()

    async def create_backup_copy(self, dest_path: str) -> None:
        assert self.conn is not None
        await self.flush_stats()
        async with self._write_lock:
            await self.conn.execute("PRAGMA wal_checkpoint(FULL);")
            shutil.copy2(self.db_path, dest_path)

    async def rebind_master_after_restore(
        self,
        current_master_id: int,
        username: str,
        first_name: str,
        encrypted_token: str,
        owner_id: int,
    ) -> Optional[int]:
        """
        Safely migrates a restored DB from another Master Bot ID to the currently running Master Bot ID.
        Preserves ALL customized ui_buttons (Premium Emojis), ui_screens, dm_templates, channels & stats.
        Returns old_master_id if migrated, else None.
        """
        assert self.conn is not None
        migrated_from: Optional[int] = None
        async with self._write_lock:
            cur = await self.conn.execute("SELECT bot_id FROM bots WHERE is_master = 1 LIMIT 1")
            row = await cur.fetchone()
            old_master_id = int(row["bot_id"]) if row else None

            if old_master_id is not None and old_master_id != current_master_id:
                migrated_from = old_master_id
                await self.conn.execute("PRAGMA foreign_keys = OFF;")
                try:
                    # Remove any conflicting clone row that happens to match current_master_id
                    await self.conn.execute("DELETE FROM bots WHERE bot_id = ?", (current_master_id,))
                    # Rebind master row in bots table
                    await self.conn.execute(
                        """
                        UPDATE bots
                        SET bot_id = ?, username = ?, first_name = ?, encrypted_token = ?,
                            owner_user_id = ?, admin_id = ?, is_master = 1, status = 'running',
                            last_error = '', started_at = ?
                        WHERE bot_id = ?
                        """,
                        (current_master_id, username, first_name, encrypted_token, owner_id, owner_id, utc_now_iso(), old_master_id),
                    )
                    # Migrate all child tables from old_master_id -> current_master_id
                    child_tables = (
                        "bot_admins",
                        "bot_users",
                        "bot_channels",
                        "dm_templates",
                        "channel_dm_overrides",
                        "ui_screens",
                        "ui_buttons",
                        "bot_stats",
                        "scheduled_dms",
                        "scheduled_broadcasts",
                        "campaigns",
                        "bot_broadcast_logs",
                    )
                    for tbl in child_tables:
                        await self.conn.execute(
                            f"UPDATE OR REPLACE {tbl} SET bot_id = ? WHERE bot_id = ?",
                            (current_master_id, old_master_id),
                        )
                    await self.conn.commit()
                finally:
                    await self.conn.execute("PRAGMA foreign_keys = ON;")
            else:
                # Same master ID or no master row existed — ensure current master row is valid & active
                now = utc_now_iso()
                await self.conn.execute(
                    """
                    INSERT INTO bots (
                        bot_id, username, first_name, encrypted_token,
                        owner_user_id, admin_id, is_master, status, last_error, created_at, started_at
                    ) VALUES (?, ?, ?, ?, ?, ?, 1, 'running', '', ?, ?)
                    ON CONFLICT(bot_id) DO UPDATE SET
                        username = excluded.username,
                        first_name = excluded.first_name,
                        encrypted_token = excluded.encrypted_token,
                        owner_user_id = excluded.owner_user_id,
                        admin_id = excluded.admin_id,
                        is_master = 1,
                        status = 'running',
                        last_error = '',
                        started_at = excluded.started_at
                    """,
                    (current_master_id, username, first_name, encrypted_token, owner_id, owner_id, now, now),
                )
                await self.conn.commit()

        self.master_bot_id = current_master_id
        await self.preload_caches()
        for bid in list(self._bots_cache.keys()):
            await self.seed_bot_defaults(bid)
        return migrated_from


# ==============================================================================
# SECTION 5: ASYNC DM ENGINE (3 TRIGGERS + OVERRIDES + DRIP + AUTO-DELETE)
# ==============================================================================


@dataclass
class DMJob:
    bot_id: int
    trigger_type: str               # 'join_request' | 'leave' | 'drip'
    target_chat_id: int
    user_id: int
    first_name: str
    username: str
    channel_id: int = 0
    channel_title: str = ""
    auto_approve: bool = False
    queued_at: float = field(default_factory=time.monotonic)
    retries: int = 0
    custom_payload: Optional[Dict[str, Any]] = None


class DMEngine:
    """Zero-overload async DM worker pool with per-bot token buckets and drip scheduler."""

    def __init__(
        self,
        config: Config,
        db: Database,
        logger: logging.Logger,
    ) -> None:
        self.config = config
        self.db = db
        self.logger = logger
        self.queue: asyncio.Queue[DMJob] = asyncio.Queue(maxsize=config.dm_queue_maxsize)
        self._limiters: Dict[int, RateLimiter] = {}
        self._workers: List[asyncio.Task] = []
        self._bg_tasks: Set[asyncio.Task] = set()
        self._running = False
        self.bot_manager: Optional["MultiBotManager"] = None

    def get_limiter(self, bot_id: int) -> RateLimiter:
        lim = self._limiters.get(bot_id)
        if lim is None:
            lim = RateLimiter(rate=self.config.dm_rate_per_bot)
            self._limiters[bot_id] = lim
        return lim

    def spawn_bg(self, coro: Awaitable[Any]) -> None:
        task = asyncio.create_task(coro)
        self._bg_tasks.add(task)
        task.add_done_callback(self._bg_tasks.discard)

    def enqueue_nowait(self, job: DMJob) -> bool:
        try:
            self.queue.put_nowait(job)
            return True
        except asyncio.QueueFull:
            self.logger.error("DM queue full (%s) — dropping %s job for bot %s", self.queue.maxsize, job.trigger_type, job.bot_id)
            return False

    async def start(self) -> None:
        if self._running:
            return
        self._running = True
        for i in range(self.config.dm_workers):
            self._workers.append(asyncio.create_task(self._worker_loop(i)))
        self._workers.append(asyncio.create_task(self._drip_scheduler_loop()))

    async def stop(self) -> None:
        self._running = False
        for t in self._workers:
            t.cancel()
        if self._workers:
            await asyncio.gather(*self._workers, return_exceptions=True)
        self._workers.clear()
        for t in list(self._bg_tasks):
            t.cancel()
        if self._bg_tasks:
            await asyncio.gather(*self._bg_tasks, return_exceptions=True)
        self._bg_tasks.clear()

    async def _worker_loop(self, worker_idx: int) -> None:
        while self._running:
            try:
                job = await self.queue.get()
            except asyncio.CancelledError:
                break
            try:
                await self._process_job(job)
            except asyncio.CancelledError:
                raise
            except Exception as exc:
                self.logger.error("DM worker #%s error: %s: %s", worker_idx, type(exc).__name__, exc)
            finally:
                self.queue.task_done()

    def _resolve_template(self, job: DMJob) -> Optional[Dict[str, Any]]:
        if job.custom_payload is not None:
            return job.custom_payload
        tpl = self.db.get_template_cached(job.bot_id, job.trigger_type)
        if not tpl or not int(tpl.get("enabled", 1)):
            return None
        # Feature 1: Per-Channel Custom Auto-DM Override
        if job.channel_id and job.trigger_type in ("join_request", "leave"):
            ov = self.db.get_channel_override_cached(job.bot_id, job.channel_id, job.trigger_type)
            if ov and int(ov.get("use_custom", 0)) == 1:
                merged = dict(tpl)
                merged["html_text"] = ov.get("html_text") or tpl["html_text"]
                merged["media_file_id"] = ov.get("media_file_id")
                merged["media_type"] = ov.get("media_type")
                merged["buttons_json"] = ov.get("buttons_json") or "[]"
                return merged
        return tpl

    def _format_vars(self, bot_rec: Dict[str, Any], job: DMJob) -> Dict[str, str]:
        fname = html_lib.escape(job.first_name or "User")
        uname = f"@{job.username}" if job.username else fname
        mention = f'<a href="tg://user?id={job.user_id}">{fname}</a>'
        return {
            "first_name": fname,
            "full_name": fname,
            "username": html_lib.escape(uname),
            "mention": mention,
            "user_id": str(job.user_id),
            "channel_title": html_lib.escape(job.channel_title or "our channel"),
            "bot_name": html_lib.escape(bot_rec.get("username", "")),
            "brand_name": html_lib.escape(bot_rec.get("brand_name", "AutoDM Pro")),
        }

    async def _process_job(self, job: DMJob) -> None:
        if self.bot_manager is None:
            return
        bot = self.bot_manager.get_bot(job.bot_id)
        bot_rec = self.db.get_bot_cached(job.bot_id)
        if bot is None or bot_rec is None:
            return

        tpl = self._resolve_template(job)
        if tpl is None:
            # Even if template is disabled, still honor auto_approve on join_request
            if job.trigger_type == "join_request" and job.auto_approve and job.channel_id:
                await self._approve_join_safe(bot, job.bot_id, job.channel_id, job.user_id)
            return

        delay_sec = int(tpl.get("delay_sec", 0))
        if delay_sec > 0 and job.retries == 0 and job.trigger_type != "join_request":
            # Non-blocking delayed delivery
            self.spawn_bg(self._delayed_send(job, tpl, delay_sec))
            return

        await self._execute_send(bot, bot_rec, job, tpl)

    async def _delayed_send(self, job: DMJob, tpl: Dict[str, Any], delay_sec: int) -> None:
        try:
            await asyncio.sleep(delay_sec)
            if not self._running or self.bot_manager is None:
                return
            bot = self.bot_manager.get_bot(job.bot_id)
            bot_rec = self.db.get_bot_cached(job.bot_id)
            if bot and bot_rec:
                await self._execute_send(bot, bot_rec, job, tpl)
        except asyncio.CancelledError:
            pass
        except Exception as exc:
            self.logger.error("Delayed DM error: %s", type(exc).__name__)

    async def _execute_send(self, bot: Bot, bot_rec: Dict[str, Any], job: DMJob, tpl: Dict[str, Any]) -> None:
        limiter = self.get_limiter(job.bot_id)

        # For join_request with auto_approve: DM MUST go BEFORE approve within Telegram's ~5min window.
        # Reserve slot with bounded wait so bursts never deadlock.
        max_wait = self.config.dm_slot_wait if (job.trigger_type == "join_request" and job.auto_approve) else None
        got_slot = await limiter.acquire(max_wait=max_wait)
        if not got_slot:
            # Burst saturation fallback: approve immediately so user isn't stuck
            if job.trigger_type == "join_request" and job.auto_approve and job.channel_id:
                await self._approve_join_safe(bot, job.bot_id, job.channel_id, job.user_id)
            return

        fmt_vars = self._format_vars(bot_rec, job)
        html_text = safe_format_template(tpl.get("html_text", ""), **fmt_vars)
        markup = build_custom_buttons_markup(tpl.get("buttons_json", "[]"))
        disable_preview = bool(int(tpl.get("disable_web_preview", 1)))
        protect = bool(int(tpl.get("protect_content", 0)))
        auto_del = int(tpl.get("auto_delete_sec", 0))

        sent_ok = False
        sent_msg: Optional[Message] = None
        try:
            sent_msg = await render_rich_message(
                bot=bot,
                chat_id=job.target_chat_id,
                html_text=html_text,
                media_file_id=tpl.get("media_file_id"),
                media_type=tpl.get("media_type"),
                reply_markup=markup,
                disable_web_page_preview=disable_preview,
                protect_content=protect,
            )
            sent_ok = sent_msg is not None
        except TelegramRetryAfter as exc:
            limiter.pause_for(exc.retry_after + 0.5)
            max_retries = 3 if job.trigger_type == "join_request" else 1
            if job.retries < max_retries:
                job.retries += 1
                self.spawn_bg(self._requeue_after(job, exc.retry_after + 0.6))
                return
        except TelegramForbiddenError:
            await self.db.set_user_reachable(job.bot_id, job.user_id, False)
        except TelegramBadRequest as exc:
            low = str(exc).lower()
            if any(p in low for p in ("chat not found", "user is deactivated", "bot can't initiate")):
                await self.db.set_user_reachable(job.bot_id, job.user_id, False)
        except Exception as exc:
            self.logger.error("DM send error (bot=%s, trigger=%s): %s", job.bot_id, job.trigger_type, type(exc).__name__)

        # Update stats
        if job.trigger_type == "join_request":
            if sent_ok:
                self.db.bump_stat(job.bot_id, "join_dms_sent", 1)
                if job.channel_id:
                    self.db.bump_channel_stat(job.bot_id, job.channel_id, "join_dms_sent", 1)
            else:
                self.db.bump_stat(job.bot_id, "join_dms_failed", 1)
            # DM-FIRST -> THEN APPROVE
            if job.auto_approve and job.channel_id:
                await self._approve_join_safe(bot, job.bot_id, job.channel_id, job.user_id)
        elif job.trigger_type == "leave":
            if sent_ok:
                self.db.bump_stat(job.bot_id, "leave_dms_sent", 1)
                if job.channel_id:
                    self.db.bump_channel_stat(job.bot_id, job.channel_id, "leave_dms_sent", 1)
            else:
                self.db.bump_stat(job.bot_id, "leave_dms_failed", 1)

        # Auto-delete timer
        if sent_ok and sent_msg is not None and auto_del > 0:
            self.spawn_bg(self._auto_delete_after(bot, job.target_chat_id, sent_msg.message_id, auto_del))

        # Feature 2: Schedule persistent Follow-Up Drip DM if enabled
        if sent_ok and job.custom_payload is None and int(tpl.get("drip_enabled", 0)) == 1:
            drip_html = (tpl.get("drip_html_text") or "").strip()
            if drip_html or tpl.get("drip_media_file_id"):
                drip_payload = {
                    "html_text": drip_html,
                    "media_file_id": tpl.get("drip_media_file_id"),
                    "media_type": tpl.get("drip_media_type"),
                    "buttons_json": tpl.get("drip_buttons_json") or "[]",
                    "disable_web_preview": int(tpl.get("disable_web_preview", 1)),
                    "protect_content": int(tpl.get("protect_content", 0)),
                    "auto_delete_sec": 0,
                    "first_name": job.first_name,
                    "username": job.username,
                    "channel_title": job.channel_title,
                }
                await self.db.enqueue_scheduled_dm(
                    bot_id=job.bot_id,
                    user_id=job.user_id,
                    trigger_type=job.trigger_type,
                    payload=drip_payload,
                    delay_sec=int(tpl.get("drip_delay_sec", 600)),
                )

    async def _approve_join_safe(self, bot: Bot, bot_id: int, channel_id: int, user_id: int) -> None:
        try:
            await bot.approve_chat_join_request(chat_id=channel_id, user_id=user_id)
            self.db.bump_stat(bot_id, "join_approved", 1)
        except TelegramBadRequest:
            pass
        except Exception as exc:
            self.logger.error("Approve join error (bot=%s, ch=%s): %s", bot_id, channel_id, type(exc).__name__)

    async def _requeue_after(self, job: DMJob, delay: float) -> None:
        try:
            await asyncio.sleep(delay)
            if self._running:
                self.enqueue_nowait(job)
        except asyncio.CancelledError:
            pass

    async def _auto_delete_after(self, bot: Bot, chat_id: int, msg_id: int, delay: int) -> None:
        try:
            await asyncio.sleep(delay)
            await safe_delete_by_id(bot, chat_id, msg_id)
        except asyncio.CancelledError:
            pass

    async def _drip_scheduler_loop(self) -> None:
        while self._running:
            try:
                await asyncio.sleep(15)
                due_jobs = await self.db.pop_due_scheduled_dms(limit=100)
                for row in due_jobs:
                    try:
                        payload = json.loads(row["payload_json"])
                    except Exception:
                        continue
                    self.enqueue_nowait(
                        DMJob(
                            bot_id=int(row["bot_id"]),
                            trigger_type="drip",
                            target_chat_id=int(row["user_id"]),
                            user_id=int(row["user_id"]),
                            first_name=str(payload.get("first_name", "User")),
                            username=str(payload.get("username", "")),
                            channel_title=str(payload.get("channel_title", "")),
                            custom_payload=payload,
                        )
                    )
            except asyncio.CancelledError:
                break
            except Exception as exc:
                self.logger.error("Drip scheduler error: %s", type(exc).__name__)


# ==============================================================================
# SECTION 6: ULTRA-FAST PER-BOT & GLOBAL ALL-BOTS BROADCAST ENGINE
# ==============================================================================


@dataclass
class BroadcastJobState:
    job_id: str
    cancelled: bool = False
    sent: int = 0
    failed: int = 0
    pruned: int = 0
    total: int = 0
    started_at: float = field(default_factory=time.monotonic)


class BroadcastManager:
    """High-speed per-bot and parallel global all-bots broadcast engine with live progress & cancel."""

    def __init__(
        self,
        config: Config,
        db: Database,
        dm_engine: DMEngine,
        logger: logging.Logger,
    ) -> None:
        self.config = config
        self.db = db
        self.dm_engine = dm_engine
        self.logger = logger
        self.bot_manager: Optional["MultiBotManager"] = None
        self.active_jobs: Dict[str, BroadcastJobState] = {}
        self._tasks: Set[asyncio.Task] = set()
        self._sched_task: Optional[asyncio.Task] = None
        self._running = False

    async def start(self) -> None:
        self._running = True
        self._sched_task = asyncio.create_task(self._scheduled_broadcast_loop())

    async def stop(self) -> None:
        self._running = False
        for js in self.active_jobs.values():
            js.cancelled = True
        if self._sched_task:
            self._sched_task.cancel()
            await asyncio.gather(self._sched_task, return_exceptions=True)
        for t in list(self._tasks):
            t.cancel()
        if self._tasks:
            await asyncio.gather(*self._tasks, return_exceptions=True)
        self._tasks.clear()

    def cancel_job(self, job_id: str) -> bool:
        js = self.active_jobs.get(job_id)
        if js:
            js.cancelled = True
            return True
        return False

    def _progress_bar(self, done: int, total: int, width: int = 12) -> str:
        if total <= 0:
            return "[" + "░" * width + "] 0%"
        ratio = min(1.0, max(0.0, done / total))
        filled = int(round(ratio * width))
        return f"[{'█' * filled}{'░' * (width - filled)}] {int(ratio * 100)}%"

    def launch_bot_broadcast(
        self,
        target_bot_id: int,
        report_bot: Bot,
        report_chat_id: int,
        report_msg_id: Optional[int],
        mode: str,
        target: str,
        content: Dict[str, Any],
        buttons_json: str,
    ) -> str:
        job_id = uuid.uuid4().hex[:10]
        state = BroadcastJobState(job_id=job_id)
        self.active_jobs[job_id] = state
        task = asyncio.create_task(
            self._run_single_bot_broadcast(
                state, target_bot_id, report_bot, report_chat_id, report_msg_id, mode, target, content, buttons_json
            )
        )
        self._tasks.add(task)
        task.add_done_callback(self._tasks.discard)
        return job_id

    async def _run_single_bot_broadcast(
        self,
        state: BroadcastJobState,
        target_bot_id: int,
        report_bot: Bot,
        report_chat_id: int,
        report_msg_id: Optional[int],
        mode: str,
        target: str,
        content: Dict[str, Any],
        buttons_json: str,
    ) -> None:
        assert self.bot_manager is not None
        send_bot = self.bot_manager.get_bot(target_bot_id)
        if send_bot is None:
            await safe_edit_by_id(report_bot, report_chat_id, report_msg_id, "❌ Target bot is not currently running.")
            self.active_jobs.pop(state.job_id, None)
            return

        total = await self.db.count_broadcast_targets(target_bot_id, target)
        state.total = total
        if total == 0:
            await safe_edit_by_id(
                report_bot,
                report_chat_id,
                report_msg_id,
                "ℹ️ <b>No reachable users matched this audience filter.</b>",
                reply_markup=InlineKeyboardMarkup(inline_keyboard=[[make_inline_button("◀️ Back", callback_data="a:bc:menu")]]),
            )
            self.active_jobs.pop(state.job_id, None)
            return

        markup = build_custom_buttons_markup(buttons_json) if mode == "copy" else None
        limiter = self.dm_engine.get_limiter(target_bot_id)
        sem = asyncio.Semaphore(self.config.broadcast_concurrency_per_bot)

        # If broadcasting from Master Bot to a DIFFERENT Clone Bot and content has media,
        # re-upload media once via temp file so the Clone Bot gets its own valid file_id.
        temp_media_path: Optional[str] = None
        clone_media_fid: Optional[str] = content.get("media_file_id")
        media_type: Optional[str] = content.get("media_type")
        source_bot_id = int(content.get("source_bot_id") or target_bot_id)
        needs_reupload = bool(clone_media_fid and media_type and source_bot_id != target_bot_id)

        if needs_reupload:
            src_bot = self.bot_manager.get_bot(source_bot_id) or report_bot
            temp_media_path = os.path.join(tempfile.gettempdir(), f"sbc_{state.job_id}.bin")
            try:
                finfo = await src_bot.get_file(clone_media_fid)  # type: ignore[arg-type]
                if finfo.file_path:
                    await src_bot.download_file(finfo.file_path, destination=temp_media_path)
            except Exception as exc:
                self.logger.error("Single-bot cross-media download error: %s", type(exc).__name__)
                temp_media_path = None
                needs_reupload = False

        reupload_lock = asyncio.Lock()
        resolved_fid: Optional[str] = None if needs_reupload else clone_media_fid

        async def _send_one(uid: int) -> None:
            nonlocal resolved_fid
            if state.cancelled:
                return
            async with sem:
                if state.cancelled:
                    return
                await limiter.acquire()
                if state.cancelled:
                    return
                try:
                    if mode == "forward" and source_bot_id == target_bot_id and content.get("from_chat_id") and content.get("message_id"):
                        await send_bot.forward_message(
                            chat_id=uid,
                            from_chat_id=int(content["from_chat_id"]),
                            message_id=int(content["message_id"]),
                        )
                    elif needs_reupload and temp_media_path and resolved_fid is None:
                        async with reupload_lock:
                            if resolved_fid is None:
                                sent_m = await self._send_fs_media(
                                    send_bot, uid, temp_media_path, media_type or "document",
                                    content.get("html_text", ""), markup,
                                )
                                if sent_m:
                                    fid, _ = extract_media_info(sent_m)
                                    resolved_fid = fid
                            else:
                                await render_rich_message(
                                    send_bot, uid, content.get("html_text", ""),
                                    resolved_fid, media_type, reply_markup=markup,
                                )
                    else:
                        await render_rich_message(
                            send_bot, uid, content.get("html_text", ""),
                            resolved_fid, media_type, reply_markup=markup,
                        )
                    state.sent += 1
                    self.db.bump_stat(target_bot_id, "broadcasts_sent", 1)
                except TelegramRetryAfter as exc:
                    limiter.pause_for(exc.retry_after + 0.5)
                    await asyncio.sleep(exc.retry_after + 0.5)
                    try:
                        await render_rich_message(
                            send_bot, uid, content.get("html_text", ""),
                            resolved_fid, media_type, reply_markup=markup,
                        )
                        state.sent += 1
                        self.db.bump_stat(target_bot_id, "broadcasts_sent", 1)
                    except Exception:
                        state.failed += 1
                except TelegramForbiddenError:
                    state.failed += 1
                    state.pruned += 1
                    await self.db.set_user_reachable(target_bot_id, uid, False)
                except TelegramBadRequest as exc:
                    low = str(exc).lower()
                    state.failed += 1
                    if any(p in low for p in ("chat not found", "user is deactivated", "bot was blocked")):
                        state.pruned += 1
                        await self.db.set_user_reachable(target_bot_id, uid, False)
                except Exception:
                    state.failed += 1

        stop_progress = asyncio.Event()

        async def _progress_updater() -> None:
            kb = InlineKeyboardMarkup(
                inline_keyboard=[[make_inline_button("⏹ Cancel Broadcast", callback_data=f"a:bc:stop:{state.job_id}", style="danger")]]
            )
            while not stop_progress.is_set():
                done = state.sent + state.failed
                elapsed = max(0.1, time.monotonic() - state.started_at)
                speed = done / elapsed
                eta = int((state.total - done) / speed) if speed > 0.1 else 0
                txt = (
                    f"📣 <b>Broadcast In Progress...</b>\n\n"
                    f"<code>{self._progress_bar(done, state.total)}</code>\n"
                    f"<blockquote>"
                    f"✅ Sent: <b>{state.sent:,}</b>\n"
                    f"❌ Failed: <b>{state.failed:,}</b> (Pruned: {state.pruned:,})\n"
                    f"⚡ Speed: <b>{speed:.1f} msg/s</b> | ETA: <b>{eta}s</b>\n"
                    f"👥 Progress: <b>{done:,} / {state.total:,}</b>"
                    f"</blockquote>"
                )
                await safe_edit_by_id(report_bot, report_chat_id, report_msg_id, txt, reply_markup=kb)
                try:
                    await asyncio.wait_for(stop_progress.wait(), timeout=2.5)
                except asyncio.TimeoutError:
                    pass

        prog_task = asyncio.create_task(_progress_updater())
        try:
            async for chunk in self.db.iter_broadcast_user_ids(target_bot_id, target, chunk_size=1000):
                if state.cancelled:
                    break
                await asyncio.gather(*(_send_one(uid) for uid in chunk), return_exceptions=True)
        finally:
            stop_progress.set()
            await asyncio.gather(prog_task, return_exceptions=True)
            if temp_media_path and os.path.exists(temp_media_path):
                try:
                    os.remove(temp_media_path)
                except OSError:
                    pass
            elapsed = max(0.1, time.monotonic() - state.started_at)
            done = state.sent + state.failed
            status_hdr = "⏹ <b>Broadcast Cancelled</b>" if state.cancelled else "✅ <b>Broadcast Completed!</b>"
            summary = (
                f"{status_hdr}\n\n"
                f"<blockquote>"
                f"✅ Delivered: <b>{state.sent:,}</b>\n"
                f"❌ Failed: <b>{state.failed:,}</b> (Pruned: <b>{state.pruned:,}</b>)\n"
                f"⏱ Duration: <b>{elapsed:.1f}s</b> ({done / elapsed:.1f} msg/s)"
                f"</blockquote>"
            )
            back_kb = InlineKeyboardMarkup(
                inline_keyboard=[[make_inline_button("◀️ Back to Admin", callback_data="a:home")]]
            )
            await safe_edit_by_id(report_bot, report_chat_id, report_msg_id, summary, reply_markup=back_kb)
            self.active_jobs.pop(state.job_id, None)

    async def _send_fs_media(
        self,
        bot: Bot,
        chat_id: int,
        file_path: str,
        media_type: str,
        html_text: str,
        markup: Optional[InlineKeyboardMarkup],
    ) -> Optional[Message]:
        inp = FSInputFile(file_path)
        caption = (html_text or "")[:1024] or None
        if media_type == "photo":
            return await bot.send_photo(chat_id=chat_id, photo=inp, caption=caption, parse_mode=ParseMode.HTML, reply_markup=markup)
        if media_type == "video":
            return await bot.send_video(chat_id=chat_id, video=inp, caption=caption, parse_mode=ParseMode.HTML, reply_markup=markup)
        if media_type == "animation":
            return await bot.send_animation(chat_id=chat_id, animation=inp, caption=caption, parse_mode=ParseMode.HTML, reply_markup=markup)
        return await bot.send_document(chat_id=chat_id, document=inp, caption=caption, parse_mode=ParseMode.HTML, reply_markup=markup)

    # -------------------- OWNER GLOBAL ALL-BOTS BROADCAST --------------------

    def launch_global_broadcast(
        self,
        bot_ids: List[int],
        master_bot: Bot,
        report_chat_id: int,
        report_msg_id: Optional[int],
        mode: str,
        content: Dict[str, Any],
        buttons_json: str,
    ) -> str:
        job_id = "g" + uuid.uuid4().hex[:9]
        state = BroadcastJobState(job_id=job_id)
        self.active_jobs[job_id] = state
        task = asyncio.create_task(
            self._run_global_broadcast(
                state, bot_ids, master_bot, report_chat_id, report_msg_id, mode, content, buttons_json
            )
        )
        self._tasks.add(task)
        task.add_done_callback(self._tasks.discard)
        return job_id

    async def _run_global_broadcast(
        self,
        state: BroadcastJobState,
        bot_ids: List[int],
        master_bot: Bot,
        report_chat_id: int,
        report_msg_id: Optional[int],
        mode: str,
        content: Dict[str, Any],
        buttons_json: str,
    ) -> None:
        assert self.bot_manager is not None
        active_bots = [bid for bid in bot_ids if self.bot_manager.get_bot(bid) is not None]
        if not active_bots:
            await safe_edit_by_id(master_bot, report_chat_id, report_msg_id, "❌ No running bots available for global broadcast.")
            self.active_jobs.pop(state.job_id, None)
            return

        # Download media ONCE via Master Bot for cross-bot re-upload
        temp_media_path: Optional[str] = None
        media_fid: Optional[str] = content.get("media_file_id")
        media_type: Optional[str] = content.get("media_type")
        if media_fid and media_type:
            temp_media_path = os.path.join(tempfile.gettempdir(), f"gbc_{state.job_id}.bin")
            try:
                finfo = await master_bot.get_file(media_fid)
                if finfo.file_path:
                    await master_bot.download_file(finfo.file_path, destination=temp_media_path)
            except Exception as exc:
                self.logger.error("Global broadcast media download failed: %s", type(exc).__name__)
                temp_media_path = None

        markup = build_custom_buttons_markup(buttons_json) if mode == "copy" else None
        bots_done = 0
        total_bots = len(active_bots)
        bot_sem = asyncio.Semaphore(10)

        async def _broadcast_for_bot(bid: int) -> None:
            nonlocal bots_done
            async with bot_sem:
                if state.cancelled:
                    bots_done += 1
                    return
                b = self.bot_manager.get_bot(bid)  # type: ignore[union-attr]
                if b is None:
                    bots_done += 1
                    return

                limiter = self.dm_engine.get_limiter(bid)
                user_sem = asyncio.Semaphore(self.config.broadcast_concurrency_per_bot)
                is_master = (bid == master_bot.id)
                local_fid: Optional[str] = media_fid if is_master else None
                fid_lock = asyncio.Lock()

                async def _send_u(uid: int) -> None:
                    nonlocal local_fid
                    if state.cancelled:
                        return
                    async with user_sem:
                        if state.cancelled:
                            return
                        await limiter.acquire()
                        if state.cancelled:
                            return
                        try:
                            if mode == "forward" and is_master and content.get("from_chat_id") and content.get("message_id"):
                                await b.forward_message(
                                    chat_id=uid,
                                    from_chat_id=int(content["from_chat_id"]),
                                    message_id=int(content["message_id"]),
                                )
                            elif media_type and temp_media_path and local_fid is None:
                                async with fid_lock:
                                    if local_fid is None:
                                        sent_m = await self._send_fs_media(
                                            b, uid, temp_media_path, media_type,
                                            content.get("html_text", ""), markup,
                                        )
                                        if sent_m:
                                            fid, _ = extract_media_info(sent_m)
                                            local_fid = fid
                                    else:
                                        await render_rich_message(
                                            b, uid, content.get("html_text", ""),
                                            local_fid, media_type, reply_markup=markup,
                                        )
                            else:
                                await render_rich_message(
                                    b, uid, content.get("html_text", ""),
                                    local_fid, media_type, reply_markup=markup,
                                )
                            state.sent += 1
                            self.db.bump_stat(bid, "broadcasts_sent", 1)
                        except TelegramRetryAfter as exc:
                            limiter.pause_for(exc.retry_after + 0.5)
                            await asyncio.sleep(exc.retry_after + 0.5)
                            try:
                                await render_rich_message(
                                    b, uid, content.get("html_text", ""),
                                    local_fid, media_type, reply_markup=markup,
                                )
                                state.sent += 1
                                self.db.bump_stat(bid, "broadcasts_sent", 1)
                            except Exception:
                                state.failed += 1
                        except TelegramForbiddenError:
                            state.failed += 1
                            state.pruned += 1
                            await self.db.set_user_reachable(bid, uid, False)
                        except TelegramBadRequest as exc:
                            state.failed += 1
                            low = str(exc).lower()
                            if any(p in low for p in ("chat not found", "user is deactivated", "bot was blocked")):
                                state.pruned += 1
                                await self.db.set_user_reachable(bid, uid, False)
                        except Exception:
                            state.failed += 1

                async for chunk in self.db.iter_broadcast_user_ids(bid, "all", chunk_size=1000):
                    if state.cancelled:
                        break
                    await asyncio.gather(*(_send_u(uid) for uid in chunk), return_exceptions=True)
                bots_done += 1

        stop_prog = asyncio.Event()

        async def _global_progress() -> None:
            kb = InlineKeyboardMarkup(
                inline_keyboard=[[make_inline_button("⏹ Stop All Broadcasts", callback_data=f"o:gbc:stop:{state.job_id}", style="danger")]]
            )
            while not stop_prog.is_set():
                done = state.sent + state.failed
                elapsed = max(0.1, time.monotonic() - state.started_at)
                txt = (
                    f"🌐 <b>Global All-Bots Broadcast Running...</b>\n\n"
                    f"<blockquote>"
                    f"🤖 Bots Completed: <b>{bots_done} / {total_bots}</b>\n"
                    f"✅ Total Sent: <b>{state.sent:,}</b>\n"
                    f"❌ Failed / Pruned: <b>{state.failed:,}</b> / <b>{state.pruned:,}</b>\n"
                    f"⚡ Network Speed: <b>{done / elapsed:.1f} msg/s</b>"
                    f"</blockquote>"
                )
                await safe_edit_by_id(master_bot, report_chat_id, report_msg_id, txt, reply_markup=kb)
                try:
                    await asyncio.wait_for(stop_prog.wait(), timeout=2.5)
                except asyncio.TimeoutError:
                    pass

        prog_task = asyncio.create_task(_global_progress())
        try:
            await asyncio.gather(*(_broadcast_for_bot(bid) for bid in active_bots), return_exceptions=True)
        finally:
            stop_prog.set()
            await asyncio.gather(prog_task, return_exceptions=True)
            if temp_media_path and os.path.exists(temp_media_path):
                try:
                    os.remove(temp_media_path)
                except OSError:
                    pass
            elapsed = max(0.1, time.monotonic() - state.started_at)
            done = state.sent + state.failed
            hdr = "⏹ <b>Global Broadcast Stopped</b>" if state.cancelled else "✅ <b>Global Broadcast Completed!</b>"
            summary = (
                f"{hdr}\n\n"
                f"<blockquote>"
                f"🤖 Bots Processed: <b>{bots_done} / {total_bots}</b>\n"
                f"✅ Total Sent: <b>{state.sent:,}</b>\n"
                f"❌ Failed: <b>{state.failed:,}</b> (Pruned: <b>{state.pruned:,}</b>)\n"
                f"⏱ Duration: <b>{elapsed:.1f}s</b> ({done / elapsed:.1f} msg/s)"
                f"</blockquote>"
            )
            kb = InlineKeyboardMarkup(inline_keyboard=[[make_inline_button("◀️ Back to Admin", callback_data="a:home")]])
            await safe_edit_by_id(master_bot, report_chat_id, report_msg_id, summary, reply_markup=kb)
            self.active_jobs.pop(state.job_id, None)

    async def _scheduled_broadcast_loop(self) -> None:
        while self._running:
            try:
                await asyncio.sleep(20)
                if self.bot_manager is None:
                    continue
                due = await self.db.pop_due_scheduled_broadcasts()
                for row in due:
                    try:
                        content = json.loads(row["content_json"])
                    except Exception:
                        continue
                    is_global = int(row["is_global"]) == 1
                    created_by = int(row["created_by"])
                    if is_global:
                        master = self.bot_manager.master_bot
                        if master is None:
                            continue
                        bot_ids = content.get("selected_bot_ids") or [
                            b["bot_id"] for b in self.db.get_all_bots_cached() if b.get("status") == "running"
                        ]
                        msg = await master.send_message(created_by, "🕒 <b>Starting Scheduled Global Broadcast...</b>", parse_mode=ParseMode.HTML)
                        self.launch_global_broadcast(
                            bot_ids=bot_ids,
                            master_bot=master,
                            report_chat_id=created_by,
                            report_msg_id=msg.message_id,
                            mode=row["mode"],
                            content=content,
                            buttons_json=row["buttons_json"],
                        )
                    else:
                        bid = int(row["bot_id"])
                        b = self.bot_manager.get_bot(bid) or self.bot_manager.master_bot
                        if b is None:
                            continue
                        msg = await b.send_message(created_by, "🕒 <b>Starting Scheduled Broadcast...</b>", parse_mode=ParseMode.HTML)
                        await self.db.record_broadcast_usage(bid, created_by, is_owner=(created_by == self.config.owner_id))
                        self.launch_bot_broadcast(
                            target_bot_id=bid,
                            report_bot=b,
                            report_chat_id=created_by,
                            report_msg_id=msg.message_id,
                            mode=row["mode"],
                            target=row["target"],
                            content=content,
                            buttons_json=row["buttons_json"],
                        )
                    await self.db.mark_scheduled_broadcast_done(int(row["job_id"]))
            except asyncio.CancelledError:
                break
            except Exception as exc:
                self.logger.error("Scheduled broadcast loop error: %s", type(exc).__name__)


# ==============================================================================
# SECTION 7: MULTI-BOT RUNTIME ENGINE & CRASH SUPERVISOR
# ==============================================================================

ALLOWED_UPDATES = ["message", "callback_query", "chat_join_request", "my_chat_member", "chat_member"]


@dataclass
class BotRuntime:
    bot_id: int
    bot: Bot
    task: Optional[asyncio.Task] = None
    started_at: float = field(default_factory=time.time)
    restart_count: int = 0
    consecutive_errors: int = 0
    intended_running: bool = True


class MultiBotManager:
    """Supervises Master Bot + N dynamic Clone Bots inside one low-RAM async process."""

    def __init__(
        self,
        config: Config,
        db: Database,
        crypto: TokenCrypto,
        dp: Dispatcher,
        logger: logging.Logger,
    ) -> None:
        self.config = config
        self.db = db
        self.crypto = crypto
        self.dp = dp
        self.logger = logger
        self.runtimes: Dict[int, BotRuntime] = {}
        self.master_bot_id: Optional[int] = None
        self._update_sem = asyncio.Semaphore(500)
        self._update_tasks: Set[asyncio.Task] = set()
        self._health_task: Optional[asyncio.Task] = None
        self._running = False

    @property
    def master_bot(self) -> Optional[Bot]:
        if self.master_bot_id is None:
            return None
        rt = self.runtimes.get(self.master_bot_id)
        return rt.bot if rt else None

    def get_bot(self, bot_id: int) -> Optional[Bot]:
        rt = self.runtimes.get(bot_id)
        return rt.bot if rt else None

    def get_uptime(self, bot_id: int) -> str:
        rt = self.runtimes.get(bot_id)
        if not rt or not rt.task or rt.task.done():
            return "Offline"
        return format_uptime(rt.started_at)

    def running_count(self) -> int:
        return sum(1 for rt in self.runtimes.values() if rt.task and not rt.task.done())

    async def start_master_and_clones(self) -> None:
        self._running = True
        master = Bot(
            token=self.config.master_bot_token,
            default=DefaultBotProperties(parse_mode=ParseMode.HTML),
        )
        me = await master.get_me()
        self.master_bot_id = me.id
        enc_tok = self.crypto.encrypt(self.config.master_bot_token)
        await self.db.rebind_master_after_restore(
            current_master_id=me.id,
            username=me.username or "MasterBot",
            first_name=me.first_name or "Master Bot",
            encrypted_token=enc_tok,
            owner_id=self.config.owner_id,
        )
        await self._launch_runtime(me.id, master)
        self.logger.info("Master Bot @%s (%s) started.", me.username, me.id)

        # Start all approved clones marked 'running'
        for rec in self.db.get_all_bots_cached():
            bid = int(rec["bot_id"])
            if bid == me.id or int(rec.get("is_master", 0)) == 1:
                continue
            if rec.get("status") == "running":
                await self.start_bot(bid)

        self._health_task = asyncio.create_task(self._clone_health_loop())

    async def _launch_runtime(self, bot_id: int, bot: Bot) -> None:
        rt = BotRuntime(bot_id=bot_id, bot=bot, started_at=time.time(), intended_running=True)
        self.runtimes[bot_id] = rt
        rt.task = asyncio.create_task(self._poll_single_bot(rt))

    async def start_bot(self, bot_id: int) -> Tuple[bool, str]:
        if bot_id in self.runtimes and self.runtimes[bot_id].task and not self.runtimes[bot_id].task.done():
            return True, "Already running"
        rec = self.db.get_bot_cached(bot_id)
        if not rec:
            return False, "Bot record not found"
        raw_token = self.crypto.decrypt(rec.get("encrypted_token", ""))
        if not raw_token:
            await self.db.set_bot_status(bot_id, "error", "Failed to decrypt token")
            return False, "Failed to decrypt bot token"

        bot = Bot(token=raw_token, default=DefaultBotProperties(parse_mode=ParseMode.HTML))
        try:
            me = await bot.get_me()
            await self.db.update_bot_fields(
                bot_id,
                username=me.username or rec["username"],
                first_name=me.first_name or rec["first_name"],
                status="running",
                last_error="",
                started_at=utc_now_iso(),
            )
            await self._launch_runtime(bot_id, bot)
            return True, f"Started @{me.username}"
        except TelegramUnauthorizedError:
            await bot.session.close()
            await self.db.set_bot_status(bot_id, "error", "Token revoked / unauthorized")
            return False, "Token revoked or unauthorized"
        except Exception as exc:
            await bot.session.close()
            err = f"{type(exc).__name__}: {scrub_secrets(str(exc))[:120]}"
            await self.db.set_bot_status(bot_id, "error", err)
            return False, err

    async def stop_bot(self, bot_id: int, new_status: str = "stopped") -> bool:
        rt = self.runtimes.pop(bot_id, None)
        if rt is not None:
            rt.intended_running = False
            if rt.task and not rt.task.done():
                rt.task.cancel()
                await asyncio.gather(rt.task, return_exceptions=True)
            try:
                await rt.bot.session.close()
            except Exception:
                pass
        if self.db.get_bot_cached(bot_id):
            await self.db.set_bot_status(bot_id, new_status)
        return True

    async def restart_bot(self, bot_id: int) -> Tuple[bool, str]:
        await self.stop_bot(bot_id, new_status="stopped")
        return await self.start_bot(bot_id)

    async def stop_all_clones(self) -> None:
        clone_ids = [bid for bid in list(self.runtimes.keys()) if bid != self.master_bot_id]
        for bid in clone_ids:
            rt = self.runtimes.pop(bid, None)
            if rt:
                rt.intended_running = False
                if rt.task and not rt.task.done():
                    rt.task.cancel()
                    await asyncio.gather(rt.task, return_exceptions=True)
                try:
                    await rt.bot.session.close()
                except Exception:
                    pass

    async def stop_all(self) -> None:
        self._running = False
        if self._health_task:
            self._health_task.cancel()
            await asyncio.gather(self._health_task, return_exceptions=True)
        for bid in list(self.runtimes.keys()):
            rt = self.runtimes.pop(bid, None)
            if rt:
                rt.intended_running = False
                if rt.task and not rt.task.done():
                    rt.task.cancel()
                    await asyncio.gather(rt.task, return_exceptions=True)
                try:
                    await rt.bot.session.close()
                except Exception:
                    pass
        for t in list(self._update_tasks):
            t.cancel()
        if self._update_tasks:
            await asyncio.gather(*self._update_tasks, return_exceptions=True)
        self._update_tasks.clear()

    async def _feed_bounded(self, bot: Bot, update: Any) -> None:
        async with self._update_sem:
            try:
                await self.dp.feed_update(bot=bot, update=update)
            except Exception as exc:
                self.logger.error("Unhandled feed_update error (bot=%s): %s", bot.id, type(exc).__name__)

    async def _poll_single_bot(self, rt: BotRuntime) -> None:
        offset: Optional[int] = None
        backoff = 1.0
        try:
            await rt.bot.delete_webhook(drop_pending_updates=False)
        except Exception:
            pass

        while self._running and rt.intended_running:
            try:
                updates = await rt.bot.get_updates(
                    offset=offset,
                    timeout=30,
                    allowed_updates=ALLOWED_UPDATES,
                )
                backoff = 1.0
                rt.consecutive_errors = 0
                for upd in updates:
                    offset = upd.update_id + 1
                    task = asyncio.create_task(self._feed_bounded(rt.bot, upd))
                    self._update_tasks.add(task)
                    task.add_done_callback(self._update_tasks.discard)
            except asyncio.CancelledError:
                raise
            except TelegramUnauthorizedError:
                await self.db.set_bot_status(rt.bot_id, "error", "Bot token revoked or unauthorized")
                await self._notify_owner_bot_alert(rt.bot_id, "Token revoked or unauthorized")
                break
            except TelegramConflictError:
                await self.db.set_bot_status(rt.bot_id, "error", "Conflict: token running elsewhere")
                await self._notify_owner_bot_alert(rt.bot_id, "Conflict: token already polling elsewhere")
                break
            except TelegramRetryAfter as exc:
                await asyncio.sleep(exc.retry_after + 0.5)
            except (TelegramNetworkError, asyncio.TimeoutError):
                rt.consecutive_errors += 1
                await asyncio.sleep(backoff)
                backoff = min(backoff * 2.0, 30.0)
            except Exception as exc:
                rt.consecutive_errors += 1
                self.logger.error("Poller error (bot=%s): %s", rt.bot_id, type(exc).__name__)
                await asyncio.sleep(backoff)
                backoff = min(backoff * 2.0, 30.0)

    async def _notify_owner_bot_alert(self, bot_id: int, reason: str) -> None:
        master = self.master_bot
        if master is None or bot_id == self.master_bot_id:
            return
        rec = self.db.get_bot_cached(bot_id)
        uname = f"@{rec['username']}" if rec else str(bot_id)
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [
                    make_inline_button("🔄 Force Restart", callback_data=f"o:bm:restart:{bot_id}", style="primary"),
                    make_inline_button("⏹ Disable Bot", callback_data=f"o:bm:stop:{bot_id}", style="danger"),
                ]
            ]
        )
        try:
            await master.send_message(
                chat_id=self.config.owner_id,
                text=(
                    f"🚨 <b>Clone Bot Alert — {html_lib.escape(uname)}</b>\n\n"
                    f"<blockquote>"
                    f"Bot ID: <code>{bot_id}</code>\n"
                    f"Issue: <code>{html_lib.escape(reason)}</code>"
                    f"</blockquote>"
                ),
                parse_mode=ParseMode.HTML,
                reply_markup=kb,
            )
        except Exception:
            pass

    async def _clone_health_loop(self) -> None:
        """Feature 8: Check clone bot health every 5 minutes and auto-restart or alert Owner."""
        while self._running:
            try:
                await asyncio.sleep(300)
                for rec in self.db.get_all_bots_cached():
                    bid = int(rec["bot_id"])
                    if bid == self.master_bot_id or rec.get("status") != "running":
                        continue
                    rt = self.runtimes.get(bid)
                    is_dead = rt is None or rt.task is None or rt.task.done() or rt.consecutive_errors >= 3
                    if not is_dead:
                        continue
                    restarts = rt.restart_count if rt else 0
                    if restarts < 3:
                        ok, _ = await self.restart_bot(bid)
                        new_rt = self.runtimes.get(bid)
                        if new_rt:
                            new_rt.restart_count = restarts + 1
                        if not ok:
                            await self._notify_owner_bot_alert(bid, "Auto-restart failed after poll crash")
                    else:
                        await self.db.set_bot_status(bid, "error", "Exceeded max auto-restarts")
                        await self._notify_owner_bot_alert(bid, "Exceeded 3 consecutive auto-restarts")
            except asyncio.CancelledError:
                break
            except Exception as exc:
                self.logger.error("Clone health loop error: %s", type(exc).__name__)


# ==============================================================================
# SECTION 8: APPLICATION CONTEXT, FSM STATES, MIDDLEWARES & SHARED HELPERS
# ==============================================================================


class AppContext:
    """Shared runtime container injected into middlewares and routers."""

    def __init__(
        self,
        config: Config,
        crypto: TokenCrypto,
        db: Database,
        dm_engine: DMEngine,
        bc_manager: BroadcastManager,
        bot_manager: MultiBotManager,
        logger: logging.Logger,
    ) -> None:
        self.config = config
        self.crypto = crypto
        self.db = db
        self.dm_engine = dm_engine
        self.bc_manager = bc_manager
        self.bot_manager = bot_manager
        self.logger = logger
        self.anti_spam = AntiSpamShield()
        self.leave_guard = LeaveLoopGuard()
        # Positive Force Subscribe cache: (bot_id, user_id) -> expires_monotonic
        self.fsub_cache: Dict[Tuple[int, int], float] = {}


APP: AppContext  # Initialized in main() before polling starts


class CloneFlow(StatesGroup):
    waiting_token = State()
    waiting_admin_id = State()
    confirm = State()


class BotAdminFlow(StatesGroup):
    edit_template = State()
    tpl_delay_input = State()
    tpl_autodel_input = State()
    drip_edit_content = State()
    drip_delay_input = State()
    ch_override_edit = State()
    btn_add_text = State()
    btn_add_url = State()
    btn_add_style = State()
    btn_add_icon = State()
    btn_add_placement = State()
    channel_add_forward = State()
    bc_content = State()
    bc_schedule_time = State()
    cms_edit_screen = State()
    cms_edit_btn_label = State()
    cms_edit_btn_icon = State()
    cms_theme_import = State()
    cms_edit_support_link = State()
    fsub_add_channel = State()
    user_search = State()
    support_reply = State()
    coadmin_add = State()
    antispam_cooldown = State()
    leave_cooldown = State()
    log_channel_input = State()
    maint_text_edit = State()
    brand_name_edit = State()
    campaign_create = State()


class OwnerFlow(StatesGroup):
    decline_reason = State()
    message_requester = State()
    bm_change_admin = State()
    bm_message_admin = State()
    bm_single_bc_content = State()
    gbc_content = State()
    gbc_schedule_time = State()


def _extract_event_user_id(event: TelegramObject, data: Dict[str, Any]) -> int:
    efu = data.get("event_from_user")
    if efu is not None and getattr(efu, "id", None):
        return int(efu.id)
    direct = getattr(event, "from_user", None)
    if direct is not None and getattr(direct, "id", None):
        return int(direct.id)
    for attr in ("message", "callback_query", "edited_message", "my_chat_member", "chat_member", "chat_join_request"):
        sub = getattr(event, attr, None)
        u = getattr(sub, "from_user", None) if sub is not None else None
        if u is not None and getattr(u, "id", None):
            return int(u.id)
    return 0


class BotContextMiddleware(BaseMiddleware):
    """Injects bot_id, bot_record, is_owner, and is_bot_admin into every update."""

    async def __call__(
        self,
        handler: Callable[[TelegramObject, Dict[str, Any]], Awaitable[Any]],
        event: TelegramObject,
        data: Dict[str, Any],
    ) -> Any:
        bot: Bot = data["bot"]
        bot_id = bot.id
        bot_rec = APP.db.get_bot_cached(bot_id)
        uid = _extract_event_user_id(event, data)
        is_owner = uid == APP.config.owner_id
        is_bot_admin = APP.db.is_bot_admin(bot_id, uid, APP.config.owner_id) if uid else False

        data["bot_id"] = bot_id
        data["bot_record"] = bot_rec or {}
        data["is_owner"] = is_owner
        data["is_bot_admin"] = is_bot_admin
        return await handler(event, data)


async def check_fsub_missing(bot: Bot, bot_id: int, bot_rec: Dict[str, Any], user_id: int, force_refresh: bool = False) -> List[Dict[str, Any]]:
    if not int(bot_rec.get("fsub_enabled", 0)):
        return []
    try:
        channels = json.loads(bot_rec.get("fsub_channels_json") or "[]")
    except Exception:
        channels = []
    if not channels:
        return []

    now = time.monotonic()
    ckey = (bot_id, user_id)
    if not force_refresh and APP.fsub_cache.get(ckey, 0.0) > now:
        return []

    missing: List[Dict[str, Any]] = []
    for ch in channels:
        cid = ch.get("chat_id")
        if not cid:
            continue
        try:
            mem = await bot.get_chat_member(chat_id=int(cid), user_id=user_id)
            if mem.status in (ChatMemberStatus.LEFT, ChatMemberStatus.KICKED):
                missing.append(ch)
        except Exception:
            # If bot cannot check channel, don't lock out users permanently
            continue

    if not missing:
        if len(APP.fsub_cache) >= 50000:
            APP.fsub_cache.clear()
        APP.fsub_cache[ckey] = now + 60.0
    else:
        APP.fsub_cache.pop(ckey, None)
    return missing


def build_fsub_keyboard(bot_id: int, missing: List[Dict[str, Any]]) -> InlineKeyboardMarkup:
    rows: List[List[InlineKeyboardButton]] = []
    for idx, ch in enumerate(missing, start=1):
        title = str(ch.get("title") or f"Channel {idx}")[:32]
        link = str(ch.get("invite_link") or "")
        if link:
            rows.append([make_inline_button(f"📢 Join {title}", url=link, style="primary")])
    rows.append([APP.db.ui_btn(bot_id, "fsub_verify", callback_data="u:fsub_verify")])
    return InlineKeyboardMarkup(inline_keyboard=rows)


class UserGateMiddleware(BaseMiddleware):
    """Enforces user registration, ban check, maintenance mode, anti-spam, and Force Subscribe."""

    async def __call__(
        self,
        handler: Callable[[TelegramObject, Dict[str, Any]], Awaitable[Any]],
        event: TelegramObject,
        data: Dict[str, Any],
    ) -> Any:
        if not isinstance(event, (Message, CallbackQuery)):
            return await handler(event, data)

        # Only gate private chats
        chat = event.chat if isinstance(event, Message) else (event.message.chat if event.message else None)
        if chat is None or chat.type != ChatType.PRIVATE:
            return await handler(event, data)

        user = event.from_user
        if user is None or user.is_bot:
            return await handler(event, data)

        bot: Bot = data["bot"]
        bot_id: int = data["bot_id"]
        bot_rec: Dict[str, Any] = data["bot_record"]
        is_owner = user.id == APP.config.owner_id
        is_bot_admin = is_owner or APP.db.is_bot_admin(bot_id, user.id, APP.config.owner_id)
        data["is_owner"] = is_owner
        data["is_bot_admin"] = is_bot_admin

        # Touch user (debounced, non-blocking fast path)
        is_new = await APP.db.touch_user(bot_id, user.id, user.username, user.first_name, source="start")
        data["is_new_user"] = is_new

        if is_bot_admin:
            return await handler(event, data)

        # Ban check
        urec = await APP.db.get_user(bot_id, user.id)
        if urec and int(urec.get("is_banned", 0)) == 1:
            ban_txt = APP.db.get_screen_cached(bot_id, "banned_notice")["html_text"]
            if isinstance(event, CallbackQuery):
                await event.answer(re.sub(r"<[^>]+>", "", ban_txt)[:180], show_alert=True)
            else:
                await event.answer(ban_txt, parse_mode=ParseMode.HTML)
            return None

        # Burst-only anti-spam shield (never throttles button clicks or normal fast typing)
        if isinstance(event, Message) and int(bot_rec.get("anti_spam_enabled", 0)) == 1:
            cd = int(bot_rec.get("anti_spam_cooldown_sec", 2))
            if APP.anti_spam.is_limited(bot_id, user.id, cd):
                return None

        # Maintenance mode check
        if int(bot_rec.get("maintenance_mode", 0)) == 1:
            maint_txt = (bot_rec.get("maintenance_text") or "").strip()
            if not maint_txt:
                maint_txt = APP.db.get_screen_cached(bot_id, "maintenance")["html_text"]
            formatted = safe_format_template(
                maint_txt,
                first_name=html_lib.escape(user.first_name or "User"),
                brand_name=html_lib.escape(bot_rec.get("brand_name", "AutoDM Pro")),
                bot_name=html_lib.escape(bot_rec.get("username", "")),
            )
            if isinstance(event, CallbackQuery):
                await event.answer("🛠 Bot is under maintenance.", show_alert=True)
            else:
                await event.answer(formatted, parse_mode=ParseMode.HTML)
            return None

        # Force Subscribe check (allow u:fsub_verify callback through)
        if isinstance(event, CallbackQuery) and event.data == "u:fsub_verify":
            return await handler(event, data)

        missing = await check_fsub_missing(bot, bot_id, bot_rec, user.id)
        if missing:
            scr = APP.db.get_screen_cached(bot_id, "fsub_prompt")
            fname = html_lib.escape(user.first_name or "User")
            txt = safe_format_template(
                scr["html_text"],
                first_name=fname,
                mention=f'<a href="tg://user?id={user.id}">{fname}</a>',
                brand_name=html_lib.escape(bot_rec.get("brand_name", "AutoDM Pro")),
                bot_name=html_lib.escape(bot_rec.get("username", "")),
            )
            kb = build_fsub_keyboard(bot_id, missing)
            if isinstance(event, CallbackQuery):
                await event.answer("🔒 Please join required channel(s) first.", show_alert=True)
                if event.message:
                    await safe_edit(event.message, txt, reply_markup=kb)
            else:
                await render_rich_message(
                    bot, chat.id, txt, scr.get("media_file_id"), scr.get("media_type"), reply_markup=kb
                )
            return None

        return await handler(event, data)


async def send_log_channel_notice(bot: Bot, bot_rec: Dict[str, Any], html_text: str) -> None:
    log_ch = str(bot_rec.get("log_channel_id") or "").strip()
    if not log_ch:
        return
    try:
        cid: Any = int(log_ch) if log_ch.lstrip("-").isdigit() else log_ch
        await bot.send_message(chat_id=cid, text=html_text, parse_mode=ParseMode.HTML, disable_web_page_preview=True)
    except Exception:
        pass


def parse_schedule_time_utc(raw: str) -> Optional[str]:
    """Parse relative ('30m', '2h', '1d') or exact ('YYYY-MM-DD HH:MM' IST) into UTC ISO string."""
    s = raw.strip().lower()
    m = re.fullmatch(r"(\d+)\s*([mhd])", s)
    if m:
        val = int(m.group(1))
        unit = m.group(2)
        if val <= 0:
            return None
        delta = timedelta(minutes=val) if unit == "m" else (timedelta(hours=val) if unit == "h" else timedelta(days=val))
        return (datetime.now(timezone.utc) + delta).strftime("%Y-%m-%d %H:%M:%S")

    clean = re.sub(r"\s*ist\s*$", "", raw.strip(), flags=re.IGNORECASE)
    for fmt in ("%Y-%m-%d %H:%M", "%Y-%m-%d %H:%M:%S"):
        try:
            dt_ist = datetime.strptime(clean, fmt).replace(tzinfo=IST)
            dt_utc = dt_ist.astimezone(timezone.utc)
            if dt_utc <= datetime.now(timezone.utc):
                return None
            return dt_utc.strftime("%Y-%m-%d %H:%M:%S")
        except ValueError:
            continue
    return None


def extract_channel_target_from_message(message: Message) -> Tuple[Optional[Any], Optional[str]]:
    """Extract channel chat_id or @username from forwarded post or text message."""
    origin = getattr(message, "forward_origin", None)
    if origin is not None:
        otype = getattr(origin, "type", "")
        if otype == "channel" and getattr(origin, "chat", None):
            return origin.chat.id, None
        if otype == "chat" and getattr(origin, "sender_chat", None):
            return origin.sender_chat.id, None
        if otype == "hidden_user":
            return None, "Hidden forwards don't contain the Channel ID. Forward a channel post or paste the -100... ID."
    if message.forward_from_chat is not None:
        return message.forward_from_chat.id, None
    txt = (message.text or "").strip()
    if not txt:
        return None, "Please forward a channel post OR send its @username or numeric -100... Channel ID."
    if txt.lstrip("-").isdigit():
        return int(txt), None
    if txt.startswith("@") and len(txt) > 3:
        return txt, None
    return None, "Invalid channel input. Forward a channel post, or send @username or -100... Channel ID."


def build_master_start_platform_kb(bot_id: int, bot_username: str) -> InlineKeyboardMarkup:
    support_url = APP.db.get_support_url_cached(APP.config.owner_id)
    return InlineKeyboardMarkup(
        inline_keyboard=[
            [
                APP.db.ui_btn(bot_id, "create_clone", callback_data="u:clone:start"),
                APP.db.ui_btn(bot_id, "my_clones", callback_data="u:my_clones:0"),
            ],
            [
                APP.db.ui_btn(bot_id, "help_menu", callback_data="u:help"),
            ],
            [
                APP.db.ui_btn(bot_id, "support_btn", url=support_url),
            ],
        ]
    )


async def send_user_start_screen(
    bot: Bot,
    bot_id: int,
    bot_rec: Dict[str, Any],
    chat_id: int,
    user_id: int,
    first_name: str,
    username: str,
    replace_message: Optional[Message] = None,
) -> Optional[Message]:
    tpl = APP.db.get_template_cached(bot_id, "start")
    fname = html_lib.escape(first_name or "User")
    uname = f"@{username}" if username else fname
    fmt = {
        "first_name": fname,
        "full_name": fname,
        "username": html_lib.escape(uname),
        "mention": f'<a href="tg://user?id={user_id}">{fname}</a>',
        "user_id": str(user_id),
        "channel_title": "",
        "bot_name": html_lib.escape(bot_rec.get("username", "")),
        "brand_name": html_lib.escape(bot_rec.get("brand_name", "AutoDM Pro")),
    }
    html_text = safe_format_template(tpl.get("html_text", ""), **fmt)
    custom_kb = build_custom_buttons_markup(tpl.get("buttons_json", "[]"))
    if int(bot_rec.get("is_master", 0)) == 1:
        plat_kb = build_master_start_platform_kb(bot_id, bot_rec.get("username", ""))
        final_kb = merge_keyboards(custom_kb, plat_kb)
    else:
        final_kb = custom_kb

    sent = await render_rich_message(
        bot=bot,
        chat_id=chat_id,
        html_text=html_text,
        media_file_id=tpl.get("media_file_id"),
        media_type=tpl.get("media_type"),
        reply_markup=final_kb,
        disable_web_page_preview=bool(int(tpl.get("disable_web_preview", 1))),
        protect_content=bool(int(tpl.get("protect_content", 0))),
        replace_message=replace_message,
    )
    APP.db.bump_stat(bot_id, "start_dms_sent", 1)

    # Auto-delete if configured on start template
    auto_del = int(tpl.get("auto_delete_sec", 0))
    if sent and auto_del > 0 and replace_message is None:
        APP.dm_engine.spawn_bg(APP.dm_engine._auto_delete_after(bot, chat_id, sent.message_id, auto_del))

    # Schedule Start Drip DM if enabled
    if int(tpl.get("drip_enabled", 0)) == 1 and replace_message is None:
        drip_html = (tpl.get("drip_html_text") or "").strip()
        if drip_html or tpl.get("drip_media_file_id"):
            await APP.db.enqueue_scheduled_dm(
                bot_id=bot_id,
                user_id=user_id,
                trigger_type="start",
                payload={
                    "html_text": drip_html,
                    "media_file_id": tpl.get("drip_media_file_id"),
                    "media_type": tpl.get("drip_media_type"),
                    "buttons_json": tpl.get("drip_buttons_json") or "[]",
                    "disable_web_preview": int(tpl.get("disable_web_preview", 1)),
                    "protect_content": int(tpl.get("protect_content", 0)),
                    "first_name": first_name,
                    "username": username,
                    "channel_title": "",
                },
                delay_sec=int(tpl.get("drip_delay_sec", 600)),
            )
    return sent


# ==============================================================================
# SECTION 9: USER ROUTER (/start, CLONE WIZARD, AUTO-DM EVENT HOOKS, SUPPORT)
# ==============================================================================

user_router = Router(name="user_router")


@user_router.message(StateFilter("*"), CommandStart(), F.chat.type == ChatType.PRIVATE)
async def cmd_start(
    message: Message,
    command: CommandObject,
    state: FSMContext,
    bot: Bot,
    bot_id: int,
    bot_record: Dict[str, Any],
    is_new_user: bool = False,
) -> None:
    await state.clear()
    user = message.from_user
    if user is None:
        return

    # Feature 4: Deep-link campaign tracking (?start=c_<code>)
    args = (command.args or "").strip()
    if args.startswith("c_") and len(args) > 2:
        code = args[2:40]
        await APP.db.record_campaign_hit(bot_id, code, is_new_user=is_new_user)

    if is_new_user:
        await send_log_channel_notice(
            bot,
            bot_record,
            f"🆕 <b>New User</b> on @{html_lib.escape(bot_record.get('username', ''))}\n"
            f"User: {html_lib.escape(user.first_name or 'User')} (<code>{user.id}</code>)",
        )

    await send_user_start_screen(
        bot=bot,
        bot_id=bot_id,
        bot_rec=bot_record,
        chat_id=message.chat.id,
        user_id=user.id,
        first_name=user.first_name or "User",
        username=user.username or "",
    )


@user_router.callback_query(StateFilter("*"), F.data == "u:start")
async def cb_user_start(
    callback: CallbackQuery,
    state: FSMContext,
    bot: Bot,
    bot_id: int,
    bot_record: Dict[str, Any],
) -> None:
    await state.clear()
    await callback.answer()
    if callback.message is None:
        return
    u = callback.from_user
    await send_user_start_screen(
        bot=bot,
        bot_id=bot_id,
        bot_rec=bot_record,
        chat_id=callback.message.chat.id,
        user_id=u.id,
        first_name=u.first_name or "User",
        username=u.username or "",
        replace_message=callback.message,
    )


@user_router.callback_query(F.data == "u:fsub_verify")
async def cb_fsub_verify(
    callback: CallbackQuery,
    bot: Bot,
    bot_id: int,
    bot_record: Dict[str, Any],
) -> None:
    u = callback.from_user
    missing = await check_fsub_missing(bot, bot_id, bot_record, u.id, force_refresh=True)
    if missing:
        await callback.answer("❌ You haven't joined all required channels yet!", show_alert=True)
        if callback.message:
            scr = APP.db.get_screen_cached(bot_id, "fsub_prompt")
            fname = html_lib.escape(u.first_name or "User")
            txt = safe_format_template(
                scr["html_text"],
                first_name=fname,
                mention=f'<a href="tg://user?id={u.id}">{fname}</a>',
                brand_name=html_lib.escape(bot_record.get("brand_name", "AutoDM Pro")),
                bot_name=html_lib.escape(bot_record.get("username", "")),
            )
            await safe_edit(callback.message, txt, reply_markup=build_fsub_keyboard(bot_id, missing))
        return
    await callback.answer("✅ Membership verified!", show_alert=False)
    if callback.message:
        await send_user_start_screen(
            bot=bot,
            bot_id=bot_id,
            bot_rec=bot_record,
            chat_id=callback.message.chat.id,
            user_id=u.id,
            first_name=u.first_name or "User",
            username=u.username or "",
            replace_message=callback.message,
        )


@user_router.callback_query(F.data == "u:help")
async def cb_user_help(callback: CallbackQuery, bot: Bot, bot_id: int, bot_record: Dict[str, Any]) -> None:
    await callback.answer()
    if callback.message is None:
        return
    scr = APP.db.get_screen_cached(bot_id, "help")
    u = callback.from_user
    txt = safe_format_template(
        scr["html_text"],
        first_name=html_lib.escape(u.first_name or "User"),
        brand_name=html_lib.escape(bot_record.get("brand_name", "AutoDM Pro")),
        bot_name=html_lib.escape(bot_record.get("username", "")),
    )
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="u:start")]])
    await render_rich_message(
        bot, callback.message.chat.id, txt, scr.get("media_file_id"), scr.get("media_type"),
        reply_markup=kb, replace_message=callback.message,
    )


@user_router.callback_query(F.data.startswith("u:my_clones:"))
async def cb_my_clones(callback: CallbackQuery, bot_id: int) -> None:
    await callback.answer()
    if callback.message is None:
        return
    page = max(0, int(callback.data.split(":")[2]))  # type: ignore[union-attr]
    clones = APP.db.get_user_clones(callback.from_user.id)
    per_page = 6
    total_pages = max(1, (len(clones) + per_page - 1) // per_page)
    page = min(page, total_pages - 1)
    chunk = clones[page * per_page : (page + 1) * per_page]

    if not clones:
        txt = APP.db.get_screen_cached(bot_id, "my_clones_empty")["html_text"]
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [APP.db.ui_btn(bot_id, "create_clone", callback_data="u:clone:start")],
                [APP.db.ui_btn(bot_id, "back", callback_data="u:start")],
            ]
        )
    else:
        lines = ["📋 <b>My Clone Bots</b>\n"]
        rows: List[List[InlineKeyboardButton]] = []
        for b in chunk:
            badge = "🟢 Running" if b.get("status") == "running" else f"🔴 {b.get('status', 'stopped').title()}"
            lines.append(
                f"• <b>@{html_lib.escape(b['username'])}</b> — {badge} | Admin: <code>{b['admin_id']}</code>"
            )
            rows.append([make_inline_button(f"🤖 Open @{b['username']}", url=f"https://t.me/{b['username']}", style="primary")])
        nav: List[InlineKeyboardButton] = []
        if page > 0:
            nav.append(make_inline_button("◀️ Prev", callback_data=f"u:my_clones:{page - 1}"))
        if page + 1 < total_pages:
            nav.append(make_inline_button("Next ▶️", callback_data=f"u:my_clones:{page + 1}"))
        if nav:
            rows.append(nav)
        rows.append([APP.db.ui_btn(bot_id, "create_clone", callback_data="u:clone:start")])
        rows.append([APP.db.ui_btn(bot_id, "back", callback_data="u:start")])
        txt = "\n".join(lines)
        kb = InlineKeyboardMarkup(inline_keyboard=rows)
    await safe_edit(callback.message, txt, reply_markup=kb)


@user_router.callback_query(F.data.startswith("u:my_channels:"))
async def cb_my_channels(callback: CallbackQuery, bot_id: int, bot_record: Dict[str, Any]) -> None:
    await callback.answer()
    if callback.message is None:
        return
    page = max(0, int(callback.data.split(":")[2]))  # type: ignore[union-attr]
    uid = callback.from_user.id
    all_chs = APP.db.list_bot_channels_cached(bot_id)
    if APP.db.is_bot_admin(bot_id, uid, APP.config.owner_id):
        my_chs = all_chs
    else:
        my_chs = [c for c in all_chs if int(c.get("added_by", 0)) == uid]

    bot_uname = bot_record.get("username", "")
    add_ch_url = f"https://t.me/{bot_uname}?startchannel=true&admin=invite_users+post_messages+manage_chat"
    if not my_chs:
        txt = "📢 <b>My Connected Channels</b>\n\nNo channels connected yet. Add this bot as Admin to your channel!"
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [make_inline_button("➕ Add to Channel", url=add_ch_url, style="primary")],
                [APP.db.ui_btn(bot_id, "back", callback_data="u:start")],
            ]
        )
        await safe_edit(callback.message, txt, reply_markup=kb)
        return

    per_page = 6
    total_pages = max(1, (len(my_chs) + per_page - 1) // per_page)
    page = min(page, total_pages - 1)
    chunk = my_chs[page * per_page : (page + 1) * per_page]
    lines = ["📢 <b>My Connected Channels</b>\n"]
    for c in chunk:
        j_st = "🟢" if int(c.get("join_dm_enabled", 1)) else "🔴"
        l_st = "🟢" if int(c.get("leave_dm_enabled", 1)) else "🔴"
        lines.append(
            f"• <b>{html_lib.escape(c['title'])}</b> (<code>{c['chat_id']}</code>)\n"
            f"  Join DM: {j_st} ({c.get('join_dms_sent', 0)}) | Leave DM: {l_st} ({c.get('leave_dms_sent', 0)})"
        )
    rows: List[List[InlineKeyboardButton]] = []
    nav: List[InlineKeyboardButton] = []
    if page > 0:
        nav.append(make_inline_button("◀️ Prev", callback_data=f"u:my_channels:{page - 1}"))
    if page + 1 < total_pages:
        nav.append(make_inline_button("Next ▶️", callback_data=f"u:my_channels:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([make_inline_button("➕ Add to Channel", url=add_ch_url, style="primary")])
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="u:start")])
    await safe_edit(callback.message, "\n".join(lines), reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


# -------------------- CLONE BOT CREATION WIZARD (/create) --------------------


async def _open_clone_step1(bot_id: int, bot_record: Dict[str, Any], target_msg: Message, state: FSMContext, is_callback: bool) -> None:
    if int(bot_record.get("is_master", 0)) != 1:
        txt = "ℹ️ Clone bot creation is only available on the Master Bot."
        if is_callback:
            await safe_edit(target_msg, txt)
        else:
            await target_msg.answer(txt)
        return
    if APP.db.count_clones() >= APP.config.max_clone_bots:
        txt = "⚠️ Maximum hosted clone bot capacity has been reached. Please contact the Owner."
        if is_callback:
            await safe_edit(target_msg, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="u:start")]]))
        else:
            await target_msg.answer(txt)
        return

    txt = APP.db.get_screen_cached(bot_id, "clone_step1")["html_text"]
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="u:start")]])
    sent = await safe_edit(target_msg, txt, reply_markup=kb) if is_callback else await target_msg.answer(txt, reply_markup=kb)
    await state.set_state(CloneFlow.waiting_token)
    if sent:
        await state.update_data(prompt_msg_id=sent.message_id)


@user_router.message(StateFilter("*"), Command("create"), F.chat.type == ChatType.PRIVATE)
async def cmd_create_clone(message: Message, state: FSMContext, bot_id: int, bot_record: Dict[str, Any]) -> None:
    await _open_clone_step1(bot_id, bot_record, message, state, is_callback=False)


@user_router.callback_query(F.data == "u:clone:start")
async def cb_clone_start(callback: CallbackQuery, state: FSMContext, bot_id: int, bot_record: Dict[str, Any]) -> None:
    await callback.answer()
    if callback.message:
        await _open_clone_step1(bot_id, bot_record, callback.message, state, is_callback=True)


@user_router.message(StateFilter(CloneFlow.waiting_token), F.chat.type == ChatType.PRIVATE)
async def fsm_clone_token(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    cancel_kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="u:start")]])

    if not raw or not re.fullmatch(r"\d{6,12}:[A-Za-z0-9_-]{30,}", raw):
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "❌ <b>Invalid Bot Token Format.</b>\n\nPlease paste a valid HTTP API token from @BotFather (e.g. <code>123456789:ABCdef...</code>).",
            reply_markup=cancel_kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    # Verify token live via temporary Bot instance
    temp_bot = Bot(token=raw)
    try:
        me = await temp_bot.get_me()
    except Exception:
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "❌ <b>Token Verification Failed.</b>\n\nThis token is invalid or revoked. Please send a working token from @BotFather.",
            reply_markup=cancel_kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    finally:
        try:
            await temp_bot.session.close()
        except Exception:
            pass

    if APP.db.get_bot_cached(me.id) is not None:
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            f"⚠️ <b>@{html_lib.escape(me.username or str(me.id))}</b> is already hosted on this platform.",
            reply_markup=cancel_kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    if await APP.db.has_pending_request_for_bot(me.id):
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            f"⏳ A clone request for <b>@{html_lib.escape(me.username or str(me.id))}</b> is already pending Owner review.",
            reply_markup=cancel_kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    enc_token = APP.crypto.encrypt(raw)
    uid = message.from_user.id if message.from_user else 0
    await state.update_data(
        clone_bot_id=me.id,
        clone_bot_username=me.username or f"bot_{me.id}",
        clone_bot_first_name=me.first_name or "Clone Bot",
        clone_enc_token=enc_token,
    )
    await state.set_state(CloneFlow.waiting_admin_id)
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button(f"👤 Use My Own ID ({uid})", callback_data="u:clone:use_my_id", style="primary")],
            [APP.db.ui_btn(bot_id, "cancel", callback_data="u:start")],
        ]
    )
    sent = await safe_edit_by_id(
        bot,
        message.chat.id,
        prompt_msg_id,
        safe_format_template(
            APP.db.get_screen_cached(bot_id, "clone_step2")["html_text"],
            clone_first_name=html_lib.escape(me.first_name or "Bot"),
            clone_username=html_lib.escape(me.username or ""),
        ),
        reply_markup=kb,
    )
    if sent:
        await state.update_data(prompt_msg_id=sent.message_id)


async def _show_clone_confirm(bot: Bot, chat_id: int, prompt_msg_id: Optional[int], state: FSMContext, bot_id: int, admin_id: int) -> None:
    data = await state.get_data()
    await state.update_data(requested_admin_id=admin_id)
    await state.set_state(CloneFlow.confirm)
    txt = safe_format_template(
        APP.db.get_screen_cached(bot_id, "clone_confirm")["html_text"],
        clone_first_name=html_lib.escape(data["clone_bot_first_name"]),
        clone_username=html_lib.escape(data["clone_bot_username"]),
        clone_bot_id=str(data["clone_bot_id"]),
        admin_id=str(admin_id),
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("✅ Confirm & Submit", callback_data="u:clone:submit", style="success"),
                APP.db.ui_btn(bot_id, "cancel", callback_data="u:start"),
            ]
        ]
    )
    sent = await safe_edit_by_id(bot, chat_id, prompt_msg_id, txt, reply_markup=kb)
    if sent:
        await state.update_data(prompt_msg_id=sent.message_id)


@user_router.callback_query(F.data == "u:clone:use_my_id", StateFilter(CloneFlow.waiting_admin_id))
async def cb_clone_use_my_id(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int) -> None:
    await callback.answer()
    if callback.message:
        await _show_clone_confirm(bot, callback.message.chat.id, callback.message.message_id, state, bot_id, callback.from_user.id)


@user_router.message(StateFilter(CloneFlow.waiting_admin_id), F.chat.type == ChatType.PRIVATE)
async def fsm_clone_admin_id(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    uid = message.from_user.id if message.from_user else 0
    if not raw.isdigit() or int(raw) <= 0:
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [make_inline_button(f"👤 Use My Own ID ({uid})", callback_data="u:clone:use_my_id", style="primary")],
                [APP.db.ui_btn(bot_id, "cancel", callback_data="u:start")],
            ]
        )
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "❌ <b>Invalid Admin ID.</b>\n\nPlease send a valid positive numeric Telegram User ID, or tap <b>Use My Own ID</b>.",
            reply_markup=kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await _show_clone_confirm(bot, message.chat.id, prompt_msg_id, state, bot_id, int(raw))


@user_router.callback_query(F.data == "u:clone:submit", StateFilter(CloneFlow.confirm))
async def cb_clone_submit(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, bot_record: Dict[str, Any]) -> None:
    data = await state.get_data()
    await state.clear()
    await callback.answer("⏳ Request submitted!", show_alert=False)

    u = callback.from_user
    req_id = await APP.db.create_clone_request(
        requester_id=u.id,
        requester_name=u.first_name or "User",
        requester_username=f"@{u.username}" if u.username else "No username",
        bot_id=int(data["clone_bot_id"]),
        bot_username=data["clone_bot_username"],
        bot_first_name=data["clone_bot_first_name"],
        encrypted_token=data["clone_enc_token"],
        requested_admin_id=int(data["requested_admin_id"]),
    )

    if callback.message:
        await safe_edit(
            callback.message,
            safe_format_template(
                APP.db.get_screen_cached(bot_id, "clone_submitted")["html_text"],
                request_id=str(req_id),
                clone_username=html_lib.escape(data["clone_bot_username"]),
            ),
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="u:start")]]),
        )

    # Send Approval Card to Master Owner
    owner_card = (
        f"🔔 <b>New Clone Bot Approval Request (#{req_id})</b>\n\n"
        f"<blockquote>"
        f"<b>Requester:</b> {html_lib.escape(u.first_name or 'User')} ({html_lib.escape('@' + u.username if u.username else 'None')})\n"
        f"<b>Requester ID:</b> <code>{u.id}</code>\n"
        f"<b>Bot Name:</b> {html_lib.escape(data['clone_bot_first_name'])}\n"
        f"<b>Bot Username:</b> @{html_lib.escape(data['clone_bot_username'])}\n"
        f"<b>Bot ID:</b> <code>{data['clone_bot_id']}</code>\n"
        f"<b>Requested Admin ID:</b> <code>{data['requested_admin_id']}</code>\n"
        f"<b>Submitted:</b> <code>{utc_now_iso()} UTC</code>"
        f"</blockquote>"
    )
    owner_kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                APP.db.ui_btn(bot_id, "req_confirm", callback_data=f"o:req_approve:{req_id}"),
                APP.db.ui_btn(bot_id, "req_decline", callback_data=f"o:req_decline:{req_id}"),
            ],
            [APP.db.ui_btn(bot_id, "req_message", callback_data=f"o:req_msg:{req_id}")],
        ]
    )
    try:
        omsg = await bot.send_message(APP.config.owner_id, owner_card, parse_mode=ParseMode.HTML, reply_markup=owner_kb)
        await APP.db.set_clone_request_owner_msg(req_id, omsg.message_id)
    except Exception as exc:
        APP.logger.error("Failed to send clone approval card to owner: %s", type(exc).__name__)

    await send_log_channel_notice(bot, bot_record, owner_card)


# -------------------- CHANNEL AUTO-DETECT, JOIN REQUEST & LEAVE TRIGGERS --------------------


@user_router.my_chat_member()
async def on_my_chat_member(event: ChatMemberUpdated, bot: Bot, bot_id: int, bot_record: Dict[str, Any]) -> None:
    chat = event.chat
    if chat.type not in (ChatType.CHANNEL, ChatType.SUPERGROUP, ChatType.GROUP):
        return
    new_st = event.new_chat_member.status
    actor_id = event.from_user.id if event.from_user else 0

    if new_st in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.CREATOR):
        await APP.db.upsert_channel(
            bot_id=bot_id,
            chat_id=chat.id,
            title=chat.title or str(chat.id),
            chat_type=str(chat.type.value if hasattr(chat.type, "value") else chat.type),
            added_by=actor_id,
        )
        can_invite = bool(getattr(event.new_chat_member, "can_invite_users", True))
        card = (
            "✅ <b>Channel Connected Automatically!</b>\n\n"
            "<blockquote>"
            f"📢 Title: <b>{html_lib.escape(chat.title or str(chat.id))}</b>\n"
            f"🆔 Channel ID: <code>{chat.id}</code>\n"
            f"🔑 Invite Users Permission: <b>{'✅ Granted' if can_invite else '⚠️ Missing'}</b>"
            "</blockquote>"
        )
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [
                    make_inline_button("⚙️ Configure This Channel", callback_data=f"a:ch:view:{chat.id}", style="primary"),
                    make_inline_button("📢 All Channels", callback_data="a:ch:list:0"),
                ]
            ]
        )
        notify_targets = {int(bot_record.get("admin_id", 0))}
        if actor_id:
            notify_targets.add(actor_id)
        for tid in notify_targets:
            if tid > 0:
                try:
                    await bot.send_message(tid, card, parse_mode=ParseMode.HTML, reply_markup=kb)
                except Exception:
                    pass
        await send_log_channel_notice(bot, bot_record, card)
    elif new_st in (ChatMemberStatus.LEFT, ChatMemberStatus.KICKED, ChatMemberStatus.MEMBER):
        if APP.db.get_channel_cached(bot_id, chat.id) is not None:
            await APP.db.delete_channel(bot_id, chat.id)


@user_router.chat_join_request()
async def on_chat_join_request(join_req: ChatJoinRequest, bot_id: int, bot_record: Dict[str, Any]) -> None:
    user = join_req.from_user
    if user.is_bot or not (user.first_name or "").strip():
        return
    chat = join_req.chat
    ch_rec = APP.db.get_channel_cached(bot_id, chat.id)
    if ch_rec is None:
        # Auto-register silently in background
        APP.dm_engine.spawn_bg(
            APP.db.upsert_channel(bot_id, chat.id, chat.title or str(chat.id), str(chat.type.value if hasattr(chat.type, "value") else chat.type))
        )
        join_dm_on = True
        auto_approve = False
    else:
        join_dm_on = bool(int(ch_rec.get("join_dm_enabled", 1)))
        auto_approve = bool(int(ch_rec.get("auto_approve_join", 0)))

    # Register user asynchronously (non-blocking)
    APP.dm_engine.spawn_bg(
        APP.db.touch_user(bot_id, user.id, user.username, user.first_name, source="join_request")
    )

    if not join_dm_on:
        if auto_approve:
            b = APP.bot_manager.get_bot(bot_id)
            if b:
                APP.dm_engine.spawn_bg(APP.dm_engine._approve_join_safe(b, bot_id, chat.id, user.id))
        return

    # Owner Override: Unlimited Repeat Join DM bypasses cooldown completely!
    if int(bot_record.get("unlimited_join_dm", 0)) != 1:
        cd_sec = int(bot_record.get("leave_cooldown_sec", 21600))
        if not APP.leave_guard.allow(bot_id, chat.id, user.id, "join_request", cd_sec):
            if auto_approve:
                b = APP.bot_manager.get_bot(bot_id)
                if b:
                    APP.dm_engine.spawn_bg(APP.dm_engine._approve_join_safe(b, bot_id, chat.id, user.id))
            return

    APP.dm_engine.enqueue_nowait(
        DMJob(
            bot_id=bot_id,
            trigger_type="join_request",
            target_chat_id=join_req.user_chat_id or user.id,
            user_id=user.id,
            first_name=user.first_name or "User",
            username=user.username or "",
            channel_id=chat.id,
            channel_title=chat.title or "our channel",
            auto_approve=auto_approve,
        )
    )


@user_router.chat_member()
async def on_chat_member_leave(event: ChatMemberUpdated, bot_id: int, bot_record: Dict[str, Any]) -> None:
    old_st = event.old_chat_member.status
    new_st = event.new_chat_member.status
    if old_st not in (ChatMemberStatus.MEMBER, ChatMemberStatus.RESTRICTED):
        return
    if new_st != ChatMemberStatus.LEFT:
        return

    user = event.new_chat_member.user
    if user.is_bot or not (user.first_name or "").strip():
        return

    chat = event.chat
    ch_rec = APP.db.get_channel_cached(bot_id, chat.id)
    if ch_rec is not None and not int(ch_rec.get("leave_dm_enabled", 1)):
        return

    # Feature 6: Leave-Loop Guard
    cd_sec = int(bot_record.get("leave_cooldown_sec", 21600))
    if not APP.leave_guard.allow(bot_id, chat.id, user.id, "leave", cd_sec):
        return

    APP.dm_engine.spawn_bg(
        APP.db.touch_user(bot_id, user.id, user.username, user.first_name, source="leave")
    )
    APP.dm_engine.enqueue_nowait(
        DMJob(
            bot_id=bot_id,
            trigger_type="leave",
            target_chat_id=user.id,
            user_id=user.id,
            first_name=user.first_name or "User",
            username=user.username or "",
            channel_id=chat.id,
            channel_title=chat.title or "our channel",
            auto_approve=False,
        )
    )


# -------------------- FEATURE 5: 2-WAY LIVE SUPPORT RELAY --------------------


@user_router.message(
    StateFilter(None),
    F.chat.type == ChatType.PRIVATE,
    lambda m: not (m.text and m.text.startswith("/")),
)
async def on_user_support_relay(
    message: Message,
    bot: Bot,
    bot_id: int,
    bot_record: Dict[str, Any],
    is_bot_admin: bool,
) -> None:
    user = message.from_user
    if user is None or user.is_bot:
        return

    # Owner-controlled per-bot feature: Any message from user -> auto-send Join Request DM post!
    if not is_bot_admin and int(bot_record.get("auto_reply_join_post", 0)) == 1:
        tpl = APP.db.get_template_cached(bot_id, "join_request")
        if tpl:
            fname = html_lib.escape(user.first_name or "User")
            uname = f"@{user.username}" if user.username else fname
            html_text = safe_format_template(
                tpl.get("html_text", ""),
                first_name=fname,
                full_name=fname,
                username=html_lib.escape(uname),
                mention=f'<a href="tg://user?id={user.id}">{fname}</a>',
                user_id=str(user.id),
                channel_title=html_lib.escape(bot_record.get("brand_name", "AutoDM Pro")),
                bot_name=html_lib.escape(bot_record.get("username", "")),
                brand_name=html_lib.escape(bot_record.get("brand_name", "AutoDM Pro")),
            )
            kb = build_custom_buttons_markup(tpl.get("buttons_json", "[]"))
            try:
                sent = await render_rich_message(
                    bot=bot,
                    chat_id=message.chat.id,
                    html_text=html_text,
                    media_file_id=tpl.get("media_file_id"),
                    media_type=tpl.get("media_type"),
                    reply_markup=kb,
                    disable_web_page_preview=bool(int(tpl.get("disable_web_preview", 1))),
                    protect_content=bool(int(tpl.get("protect_content", 0))),
                )
                APP.db.bump_stat(bot_id, "join_dms_sent", 1)
                auto_del = int(tpl.get("auto_delete_sec", 0))
                if sent and auto_del > 0:
                    APP.dm_engine.spawn_bg(APP.dm_engine._auto_delete_after(bot, message.chat.id, sent.message_id, auto_del))
            except Exception:
                pass

    if is_bot_admin:
        return
    if not int(bot_record.get("support_relay_enabled", 0)):
        return
    admin_id = int(bot_record.get("admin_id", 0))
    if not admin_id:
        return

    uname = f"@{user.username}" if user.username else "No username"
    header = (
        f"💬 <b>Support Message</b> from {html_lib.escape(user.first_name or 'User')} "
        f"({html_lib.escape(uname)} | <code>{user.id}</code>):"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("↩️ Reply to User", callback_data=f"a:sup:reply:{user.id}", style="primary"),
                make_inline_button("🚫 Ban User", callback_data=f"a:u:ban:{user.id}", style="danger"),
            ]
        ]
    )
    try:
        await bot.send_message(admin_id, header, parse_mode=ParseMode.HTML)
        await bot.copy_message(chat_id=admin_id, from_chat_id=message.chat.id, message_id=message.message_id, reply_markup=kb)
    except Exception:
        pass


# ==============================================================================
# SECTION 10: PER-BOT ADMIN ROUTER (PART A: HOME, TRIGGERS, BUTTONS, CHANNELS, BROADCAST)
# ==============================================================================

admin_router = Router(name="admin_router")

TRIGGER_LABELS = {
    "join_request": "📩 Join Request DM",
    "start": "🚀 Start Message",
    "leave": "👋 Leave Message",
}


async def _require_admin_cb(callback: CallbackQuery, is_bot_admin: bool) -> bool:
    if not is_bot_admin:
        await callback.answer("⛔ Unauthorized.", show_alert=True)
        return False
    return True


async def render_admin_home(
    bot: Bot,
    bot_id: int,
    bot_record: Dict[str, Any],
    is_owner: bool,
    target_msg: Optional[Message] = None,
    chat_id: Optional[int] = None,
) -> Optional[Message]:
    stats = await APP.db.get_bot_analytics(bot_id)
    bname = html_lib.escape(bot_record.get("first_name", "Bot"))
    buname = html_lib.escape(bot_record.get("username", ""))
    txt = (
        f"👑 <b>Admin Control Panel</b> — <i>{bname} (@{buname})</i>\n\n"
        f"<blockquote>"
        f"👥 Real Users: <b>{stats['total_users']:,}</b> (+{stats['new_today']:,} today)\n"
        f"🔥 Active (24h / 7d): <b>{stats['active_24h']:,}</b> / <b>{stats['active_7d']:,}</b>\n"
        f"📢 Connected Channels: <b>{stats['total_channels']:,}</b>\n"
        f"📨 DMs Sent Today: <b>{stats['dms_today']:,}</b> "
        f"(Req: {stats['req_today']:,} | Leave: {stats['leave_today']:,} | Start: {stats['start_today']:,})\n"
        f"🟢 Reachable: <b>{stats['reachable_users']:,}</b> | 🚫 Banned: <b>{stats['banned_users']:,}</b>"
        f"</blockquote>"
    )
    rows: List[List[InlineKeyboardButton]] = [
        [
            APP.db.ui_btn(bot_id, "adm_join_dm", callback_data="a:tpl:join_request"),
            APP.db.ui_btn(bot_id, "adm_start_dm", callback_data="a:tpl:start"),
        ],
        [
            APP.db.ui_btn(bot_id, "adm_leave_dm", callback_data="a:tpl:leave"),
            APP.db.ui_btn(bot_id, "adm_broadcast", callback_data="a:bc:menu"),
        ],
        [
            APP.db.ui_btn(bot_id, "adm_channels", callback_data="a:ch:list:0"),
            APP.db.ui_btn(bot_id, "adm_analytics", callback_data="a:stats"),
        ],
        [
            APP.db.ui_btn(bot_id, "adm_fsub", callback_data="a:fsub:menu"),
            APP.db.ui_btn(bot_id, "adm_users", callback_data="a:users:menu"),
        ],
        [
            APP.db.ui_btn(bot_id, "adm_security", callback_data="a:sec:menu"),
            APP.db.ui_btn(bot_id, "adm_cleaner", callback_data="a:cleaner"),
        ],
        (
            [
                APP.db.ui_btn(bot_id, "adm_cms", callback_data="a:cms:home"),
                APP.db.ui_btn(bot_id, "adm_system", callback_data="a:sys:menu"),
            ]
            if is_owner
            else [APP.db.ui_btn(bot_id, "adm_system", callback_data="a:sys:menu")]
        ),
    ]
    if is_owner and int(bot_record.get("is_master", 0)) == 1:
        pending_cnt = await APP.db.count_pending_clone_requests()
        app_style = "danger" if pending_cnt > 0 else None
        rows.append([
            APP.db.ui_btn(bot_id, "own_bot_manager", callback_data="o:bm:list:0"),
            APP.db.ui_btn(bot_id, "own_global_bc", callback_data="o:gbc:menu"),
        ])
        rows.append([
            APP.db.ui_btn(bot_id, "own_approvals", callback_data="o:req:list:0", text_suffix=f" ({pending_cnt})", style_override=app_style),
            APP.db.ui_btn(bot_id, "own_backup", callback_data="o:backup:menu"),
        ])
    rows.append([APP.db.ui_btn(bot_id, "exit_user", callback_data="u:start")])
    kb = InlineKeyboardMarkup(inline_keyboard=rows)

    if target_msg is not None:
        return await safe_edit(target_msg, txt, reply_markup=kb)
    assert chat_id is not None
    return await bot.send_message(chat_id, txt, parse_mode=ParseMode.HTML, reply_markup=kb)


@admin_router.message(StateFilter("*"), Command("admin", "owner"), F.chat.type == ChatType.PRIVATE)
async def cmd_admin(
    message: Message,
    state: FSMContext,
    bot: Bot,
    bot_id: int,
    bot_record: Dict[str, Any],
    is_owner: bool,
    is_bot_admin: bool,
) -> None:
    await state.clear()
    # Stealth security: non-admins silently see normal /start screen
    if not is_bot_admin:
        u = message.from_user
        if u:
            await send_user_start_screen(
                bot, bot_id, bot_record, message.chat.id, u.id, u.first_name or "User", u.username or ""
            )
        return
    await render_admin_home(bot, bot_id, bot_record, is_owner, chat_id=message.chat.id)


@admin_router.callback_query(StateFilter("*"), F.data == "a:home")
async def cb_admin_home(
    callback: CallbackQuery,
    state: FSMContext,
    bot: Bot,
    bot_id: int,
    bot_record: Dict[str, Any],
    is_owner: bool,
    is_bot_admin: bool,
) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    if callback.message:
        await render_admin_home(bot, bot_id, bot_record, is_owner, target_msg=callback.message)


# -------------------- DEDICATED AUTO-DM TRIGGER EDITOR --------------------


async def _render_trigger_editor(bot: Bot, chat_id: int, msg_id: Optional[int], bot_id: int, ttype: str, replace_msg: Optional[Message] = None) -> Optional[Message]:
    tpl = APP.db.get_template_cached(bot_id, ttype)
    enabled = bool(int(tpl.get("enabled", 1)))
    mtype = tpl.get("media_type") or "Text Only"
    try:
        btns = json.loads(tpl.get("buttons_json") or "[]")
        btn_cnt = sum(len(r) for r in btns if isinstance(r, list))
    except Exception:
        btn_cnt = 0
    delay_s = int(tpl.get("delay_sec", 0))
    autodel_s = int(tpl.get("auto_delete_sec", 0))
    prot = bool(int(tpl.get("protect_content", 0)))
    drip_on = bool(int(tpl.get("drip_enabled", 0)))
    drip_d = int(tpl.get("drip_delay_sec", 600))

    # NO nested <blockquote>! Show clean metadata header + line break + Send Live Preview button.
    txt = (
        f"⚙️ <b>{TRIGGER_LABELS.get(ttype, ttype)} Editor</b>\n\n"
        f"• Status: <b>{'ON 🟢' if enabled else 'OFF 🔴'}</b>\n"
        f"• Media: <b>{html_lib.escape(str(mtype).title())}</b> | Custom Buttons: <b>{btn_cnt}</b>\n"
        f"• Delay: <b>{delay_s}s</b> | Auto-Delete: <b>{autodel_s}s</b> | Protect: <b>{'ON' if prot else 'OFF'}</b>\n"
        f"• Follow-Up Drip DM: <b>{'ON 🟢 (' + str(drip_d) + 's)' if drip_on else 'OFF 🔴'}</b>\n\n"
        f"<i>Tap 👁 Send Live Preview to inspect exact formatting, Premium Emojis, media &amp; buttons.</i>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button(
                    f"Status: {'ON 🟢' if enabled else 'OFF 🔴'}",
                    callback_data=f"a:tpl_tog:{ttype}",
                    style="success" if enabled else "danger",
                ),
                APP.db.ui_btn(bot_id, "btn_live_preview", callback_data=f"a:tpl_prev:{ttype}"),
            ],
            [APP.db.ui_btn(bot_id, "btn_edit_content", callback_data=f"a:tpl_edit:{ttype}")],
            [
                APP.db.ui_btn(bot_id, "btn_custom_buttons", callback_data=f"a:btn:open:tpl:{ttype}", text_suffix=f" ({btn_cnt})"),
                make_inline_button("🗑 Remove Media", callback_data=f"a:tpl_clrmedia:{ttype}", style="danger"),
            ],
            [
                make_inline_button(f"⏱ Delay: {delay_s}s", callback_data=f"a:tpl_delay:{ttype}"),
                make_inline_button(f"⏳ Auto-Delete: {autodel_s}s", callback_data=f"a:tpl_autodel:{ttype}"),
            ],
            [
                make_inline_button(f"⏳ Follow-Up Drip DM ({'ON' if drip_on else 'OFF'})", callback_data=f"a:tpl_drip:{ttype}", style="primary"),
                make_inline_button(f"🛡 Protect: {'ON' if prot else 'OFF'}", callback_data=f"a:tpl_prot:{ttype}"),
            ],
            [
                make_inline_button("♻️ Reset Default", callback_data=f"a:tpl_rst:{ttype}", style="danger"),
                APP.db.ui_btn(bot_id, "back", callback_data="a:home"),
            ],
        ]
    )
    if replace_msg is not None:
        return await safe_edit(replace_msg, txt, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, txt, reply_markup=kb)


@admin_router.callback_query(F.data.startswith("a:tpl:"))
async def cb_tpl_open(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    if callback.message:
        await _render_trigger_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:tpl_tog:"))
async def cb_tpl_toggle(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    tpl = APP.db.get_template_cached(bot_id, ttype)
    new_val = 0 if int(tpl.get("enabled", 1)) else 1
    await APP.db.update_template(bot_id, ttype, enabled=new_val)
    await callback.answer(f"{'Enabled' if new_val else 'Disabled'}!")
    if callback.message:
        await _render_trigger_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:tpl_prot:"))
async def cb_tpl_prot(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    tpl = APP.db.get_template_cached(bot_id, ttype)
    new_val = 0 if int(tpl.get("protect_content", 0)) else 1
    await APP.db.update_template(bot_id, ttype, protect_content=new_val)
    await callback.answer(f"Protect Content: {'ON' if new_val else 'OFF'}")
    if callback.message:
        await _render_trigger_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:tpl_clrmedia:"))
async def cb_tpl_clrmedia(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    await APP.db.update_template(bot_id, ttype, media_file_id=None, media_type=None)
    await callback.answer("🗑 Media removed.")
    if callback.message:
        await _render_trigger_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:tpl_rst:"))
async def cb_tpl_reset(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    await APP.db.reset_template(bot_id, ttype)
    await callback.answer("♻️ Reset to default!")
    if callback.message:
        await _render_trigger_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:tpl_prev:"))
async def cb_tpl_preview(callback: CallbackQuery, bot: Bot, bot_id: int, bot_record: Dict[str, Any], is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer("👁 Sending live preview...")
    if callback.message is None:
        return
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    tpl = APP.db.get_template_cached(bot_id, ttype)
    u = callback.from_user
    fname = html_lib.escape(u.first_name or "User")
    html_text = safe_format_template(
        tpl.get("html_text", ""),
        first_name=fname,
        full_name=fname,
        username=html_lib.escape(f"@{u.username}" if u.username else fname),
        mention=f'<a href="tg://user?id={u.id}">{fname}</a>',
        user_id=str(u.id),
        channel_title="Sample Channel",
        bot_name=html_lib.escape(bot_record.get("username", "")),
        brand_name=html_lib.escape(bot_record.get("brand_name", "AutoDM Pro")),
    )
    kb = build_custom_buttons_markup(tpl.get("buttons_json", "[]"))
    await render_rich_message(
        bot=bot,
        chat_id=callback.message.chat.id,
        html_text=html_text,
        media_file_id=tpl.get("media_file_id"),
        media_type=tpl.get("media_type"),
        reply_markup=kb,
        disable_web_page_preview=bool(int(tpl.get("disable_web_preview", 1))),
        protect_content=bool(int(tpl.get("protect_content", 0))),
    )


@admin_router.callback_query(F.data.startswith("a:tpl_edit:"))
async def cb_tpl_edit(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.edit_template)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:tpl:{ttype}")]])
    txt = (
        f"✏️ <b>Set Content for {TRIGGER_LABELS.get(ttype, ttype)}</b>\n\n"
        f"Send any <b>Text, Photo, Video, GIF, or Document</b> (with caption).\n"
        f"All Telegram <b>Premium Custom Emojis</b>, bold, italic, blockquotes &amp; links are preserved automatically!\n\n"
        f"<b>Placeholders:</b> <code>{{first_name}}</code>, <code>{{mention}}</code>, <code>{{username}}</code>, "
        f"<code>{{user_id}}</code>, <code>{{channel_title}}</code>, <code>{{brand_name}}</code>"
    )
    if callback.message:
        sent = await safe_edit(callback.message, txt, reply_markup=kb)
        await state.update_data(edit_ttype=ttype, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.edit_template), F.chat.type == ChatType.PRIVATE)
async def fsm_tpl_edit(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    data = await state.get_data()
    ttype = data["edit_ttype"]
    prompt_msg_id = data.get("prompt_msg_id")

    fid, mtype = extract_media_info(message)
    html_txt = extract_rich_html(message)
    await safe_delete_message(message)

    if not html_txt and not fid:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:tpl:{ttype}")]])
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "❌ <b>Unsupported input.</b> Please send text, photo, video, GIF, or document.",
            reply_markup=kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    await APP.db.update_template(bot_id, ttype, html_text=html_txt, media_file_id=fid, media_type=mtype)
    await state.clear()
    await _render_trigger_editor(bot, message.chat.id, prompt_msg_id, bot_id, ttype)


@admin_router.callback_query(F.data.startswith("a:tpl_delay:"))
async def cb_tpl_delay(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.tpl_delay_input)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:tpl:{ttype}")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            f"⏱ <b>Set Send Delay ({TRIGGER_LABELS.get(ttype, ttype)})</b>\n\nSend a number of seconds between <code>0</code> and <code>30</code> (0 = instant).",
            reply_markup=kb,
        )
        await state.update_data(edit_ttype=ttype, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.tpl_delay_input), F.chat.type == ChatType.PRIVATE)
async def fsm_tpl_delay(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    data = await state.get_data()
    ttype = data["edit_ttype"]
    prompt_msg_id = data.get("prompt_msg_id")
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    if not raw.isdigit() or not (0 <= int(raw) <= 30):
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:tpl:{ttype}")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Send a valid integer between <code>0</code> and <code>30</code>.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await APP.db.update_template(bot_id, ttype, delay_sec=int(raw))
    await state.clear()
    await _render_trigger_editor(bot, message.chat.id, prompt_msg_id, bot_id, ttype)


@admin_router.callback_query(F.data.startswith("a:tpl_autodel:"))
async def cb_tpl_autodel(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.tpl_autodel_input)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:tpl:{ttype}")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            f"⏳ <b>Set Auto-Delete Timer ({TRIGGER_LABELS.get(ttype, ttype)})</b>\n\nSend seconds before auto-deleting sent DM (<code>0</code> = keep forever, max <code>86400</code>).",
            reply_markup=kb,
        )
        await state.update_data(edit_ttype=ttype, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.tpl_autodel_input), F.chat.type == ChatType.PRIVATE)
async def fsm_tpl_autodel(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    data = await state.get_data()
    ttype = data["edit_ttype"]
    prompt_msg_id = data.get("prompt_msg_id")
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    if not raw.isdigit() or not (0 <= int(raw) <= 86400):
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:tpl:{ttype}")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Send a valid integer between <code>0</code> and <code>86400</code>.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await APP.db.update_template(bot_id, ttype, auto_delete_sec=int(raw))
    await state.clear()
    await _render_trigger_editor(bot, message.chat.id, prompt_msg_id, bot_id, ttype)


# -------------------- FEATURE 2: FOLLOW-UP DRIP DM EDITOR --------------------


async def _render_drip_editor(bot: Bot, chat_id: int, msg_id: Optional[int], bot_id: int, ttype: str, replace_msg: Optional[Message] = None) -> Optional[Message]:
    tpl = APP.db.get_template_cached(bot_id, ttype)
    drip_on = bool(int(tpl.get("drip_enabled", 0)))
    delay_s = int(tpl.get("drip_delay_sec", 600))
    has_content = bool((tpl.get("drip_html_text") or "").strip() or tpl.get("drip_media_file_id"))
    txt = (
        f"⏳ <b>Follow-Up Drip DM — {TRIGGER_LABELS.get(ttype, ttype)}</b>\n\n"
        f"• Status: <b>{'ON 🟢' if drip_on else 'OFF 🔴'}</b>\n"
        f"• Delay After 1st DM: <b>{delay_s}s</b> (~{round(delay_s / 60, 1)} min)\n"
        f"• Content Configured: <b>{'✅ Yes' if has_content else '⚠️ Not Set Yet'}</b>\n\n"
        f"<i>Drip jobs are persisted in SQLite and survive server restarts.</i>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button(f"Drip: {'ON 🟢' if drip_on else 'OFF 🔴'}", callback_data=f"a:drip_tog:{ttype}", style="success" if drip_on else "danger"),
                make_inline_button("✏️ Set Drip Message", callback_data=f"a:drip_edit:{ttype}", style="primary"),
            ],
            [
                make_inline_button("5m", callback_data=f"a:drip_setd:{ttype}:300"),
                make_inline_button("30m", callback_data=f"a:drip_setd:{ttype}:1800"),
                make_inline_button("1h", callback_data=f"a:drip_setd:{ttype}:3600"),
                make_inline_button("6h", callback_data=f"a:drip_setd:{ttype}:21600"),
                make_inline_button("24h", callback_data=f"a:drip_setd:{ttype}:86400"),
            ],
            [APP.db.ui_btn(bot_id, "back", callback_data=f"a:tpl:{ttype}")],
        ]
    )
    if replace_msg is not None:
        return await safe_edit(replace_msg, txt, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, txt, reply_markup=kb)


@admin_router.callback_query(F.data.startswith("a:tpl_drip:"))
async def cb_drip_open(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    if callback.message:
        await _render_drip_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:drip_tog:"))
async def cb_drip_tog(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    tpl = APP.db.get_template_cached(bot_id, ttype)
    new_v = 0 if int(tpl.get("drip_enabled", 0)) else 1
    await APP.db.update_template(bot_id, ttype, drip_enabled=new_v)
    await callback.answer(f"Follow-Up Drip {'Enabled' if new_v else 'Disabled'}!")
    if callback.message:
        await _render_drip_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:drip_setd:"))
async def cb_drip_setd(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    parts = callback.data.split(":")  # type: ignore[union-attr]
    ttype, sec = parts[2], int(parts[3])
    await APP.db.update_template(bot_id, ttype, drip_delay_sec=sec)
    await callback.answer(f"Drip delay set to {sec}s!")
    if callback.message:
        await _render_drip_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:drip_edit:"))
async def cb_drip_edit(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    ttype = callback.data.split(":")[2]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.drip_edit_content)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:tpl_drip:{ttype}")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "✏️ <b>Send Follow-Up Drip Message</b>\n\nSend text, photo, video, GIF, or document (Premium Emojis preserved).",
            reply_markup=kb,
        )
        await state.update_data(edit_ttype=ttype, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.drip_edit_content), F.chat.type == ChatType.PRIVATE)
async def fsm_drip_edit(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    data = await state.get_data()
    ttype = data["edit_ttype"]
    prompt_msg_id = data.get("prompt_msg_id")
    fid, mtype = extract_media_info(message)
    html_txt = extract_rich_html(message)
    await safe_delete_message(message)
    if not html_txt and not fid:
        return
    await APP.db.update_template(bot_id, ttype, drip_html_text=html_txt, drip_media_file_id=fid, drip_media_type=mtype, drip_enabled=1)
    await state.clear()
    await _render_drip_editor(bot, message.chat.id, prompt_msg_id, bot_id, ttype)


# -------------------- SHARED INTERACTIVE CUSTOM INLINE BUTTON BUILDER --------------------


async def _load_buttons_for_scope(bot_id: int, scope: str, state: FSMContext) -> Tuple[List[List[Dict[str, Any]]], str]:
    """Return (rows_list, back_callback_data) for button builder scope."""
    if scope.startswith("tpl:"):
        ttype = scope.split(":", 1)[1]
        tpl = APP.db.get_template_cached(bot_id, ttype)
        raw = tpl.get("buttons_json") or "[]"
        back = f"a:tpl:{ttype}"
    elif scope.startswith("ov:"):
        _, cid_s, ttype = scope.split(":", 2)
        ov = APP.db.get_channel_override_cached(bot_id, int(cid_s), ttype)
        raw = (ov.get("buttons_json") if ov else "[]") or "[]"
        back = f"a:ch_ov:{cid_s}:{ttype}"
    elif scope == "bc":
        data = await state.get_data()
        raw = data.get("bc_buttons_json") or "[]"
        back = "a:bc:menu"
    elif scope == "gbc":
        data = await state.get_data()
        raw = data.get("gbc_buttons_json") or "[]"
        back = "o:gbc:menu"
    else:
        raw = "[]"
        back = "a:home"
    try:
        parsed = json.loads(raw)
        return (parsed if isinstance(parsed, list) else []), back
    except Exception:
        return [], back


async def _save_buttons_for_scope(bot_id: int, scope: str, rows_data: List[List[Dict[str, Any]]], state: FSMContext) -> None:
    dumped = json.dumps(rows_data, ensure_ascii=False)
    if scope.startswith("tpl:"):
        ttype = scope.split(":", 1)[1]
        await APP.db.update_template(bot_id, ttype, buttons_json=dumped)
    elif scope.startswith("ov:"):
        _, cid_s, ttype = scope.split(":", 2)
        await APP.db.upsert_channel_override(bot_id, int(cid_s), ttype, buttons_json=dumped)
    elif scope == "bc":
        await state.update_data(bc_buttons_json=dumped)
    elif scope == "gbc":
        await state.update_data(gbc_buttons_json=dumped)


async def _render_button_builder(bot: Bot, chat_id: int, msg_id: Optional[int], bot_id: int, scope: str, state: FSMContext, replace_msg: Optional[Message] = None) -> Optional[Message]:
    rows_data, back_cb = await _load_buttons_for_scope(bot_id, scope, state)
    await state.update_data(btn_scope=scope)

    kb_rows: List[List[InlineKeyboardButton]] = []
    lines = ["🔘 <b>Custom Inline Button Builder</b>\n"]
    if not rows_data:
        lines.append("<i>No custom buttons added yet. Tap ➕ Add Button below!</i>")
    else:
        for r_idx, row in enumerate(rows_data):
            btn_row: List[InlineKeyboardButton] = []
            for c_idx, item in enumerate(row):
                label = str(item.get("text", "Button"))[:24]
                st = item.get("style")
                ic = item.get("icon_custom_emoji_id")
                btn_row.append(
                    make_inline_button(f"🗑 {label}", callback_data=f"a:btn:del:{r_idx}:{c_idx}", style=st, icon_custom_emoji_id=ic)
                )
            if btn_row:
                kb_rows.append(btn_row)
        lines.append("<i>Tap any button above to delete it, or add a new styled button below.</i>")

    kb_rows.append([
        make_inline_button("➕ Add Button", callback_data="a:btn:add", style="success"),
        make_inline_button("🗑 Clear All", callback_data="a:btn:clear", style="danger"),
    ])
    kb_rows.append([APP.db.ui_btn(bot_id, "back", callback_data=back_cb)])
    kb = InlineKeyboardMarkup(inline_keyboard=kb_rows)
    txt = "\n".join(lines)
    if replace_msg is not None:
        return await safe_edit(replace_msg, txt, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, txt, reply_markup=kb)


@admin_router.callback_query(F.data.startswith("a:btn:open:"))
async def cb_btn_open(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    scope = callback.data[len("a:btn:open:"):]  # type: ignore[index]
    await state.set_state(None)
    if callback.message:
        await _render_button_builder(bot, callback.message.chat.id, callback.message.message_id, bot_id, scope, state, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:btn:del:"))
async def cb_btn_del(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    parts = callback.data.split(":")  # type: ignore[union-attr]
    r_idx, c_idx = int(parts[3]), int(parts[4])
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    rows_data, _ = await _load_buttons_for_scope(bot_id, scope, state)
    if 0 <= r_idx < len(rows_data) and 0 <= c_idx < len(rows_data[r_idx]):
        rows_data[r_idx].pop(c_idx)
        if not rows_data[r_idx]:
            rows_data.pop(r_idx)
        await _save_buttons_for_scope(bot_id, scope, rows_data, state)
    await callback.answer("🗑 Button deleted.")
    if callback.message:
        await _render_button_builder(bot, callback.message.chat.id, callback.message.message_id, bot_id, scope, state, replace_msg=callback.message)


@admin_router.callback_query(F.data == "a:btn:clear")
async def cb_btn_clear(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    await _save_buttons_for_scope(bot_id, scope, [], state)
    await callback.answer("🗑 All buttons cleared.")
    if callback.message:
        await _render_button_builder(bot, callback.message.chat.id, callback.message.message_id, bot_id, scope, state, replace_msg=callback.message)


@admin_router.callback_query(F.data == "a:btn:add")
async def cb_btn_add_start(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    await state.set_state(BotAdminFlow.btn_add_text)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:btn:open:{scope}")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "1️⃣ <b>Step 1/4 — Button Label</b>\n\nSend the text for this button (max 64 chars).\n<i>Tip: Include a Premium Emoji to auto-capture its icon!</i>",
            reply_markup=kb,
        )
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.btn_add_text), F.chat.type == ChatType.PRIVATE)
async def fsm_btn_add_text(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    txt = (message.text or "").strip()[:64]
    auto_icon = extract_custom_emoji_id(message)
    await safe_delete_message(message)
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    prompt_msg_id = data.get("prompt_msg_id")
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:btn:open:{scope}")]])

    if not txt:
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Please send non-empty text for the button label.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    await state.update_data(new_btn_text=txt, new_btn_icon=auto_icon)
    await state.set_state(BotAdminFlow.btn_add_url)
    sent = await safe_edit_by_id(
        bot, message.chat.id, prompt_msg_id,
        f"2️⃣ <b>Step 2/4 — Target URL</b>\n\nLabel: <b>{html_lib.escape(txt)}</b>\nSend the target link (<code>https://...</code> or <code>tg://...</code>).",
        reply_markup=kb,
    )
    if sent:
        await state.update_data(prompt_msg_id=sent.message_id)


@admin_router.message(StateFilter(BotAdminFlow.btn_add_url), F.chat.type == ChatType.PRIVATE)
async def fsm_btn_add_url(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    url = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    prompt_msg_id = data.get("prompt_msg_id")
    cancel_kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:btn:open:{scope}")]])

    if not (url.startswith("https://") or url.startswith("http://") or url.startswith("tg://")):
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Invalid URL. Must start with <code>https://</code>, <code>http://</code>, or <code>tg://</code>.", reply_markup=cancel_kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    await state.update_data(new_btn_url=url)
    await state.set_state(BotAdminFlow.btn_add_style)
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("⚪ Default", callback_data="a:btn:style:none"),
                make_inline_button("🔵 Blue", callback_data="a:btn:style:primary", style="primary"),
            ],
            [
                make_inline_button("🟢 Green", callback_data="a:btn:style:success", style="success"),
                make_inline_button("🔴 Red", callback_data="a:btn:style:danger", style="danger"),
            ],
            [APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:btn:open:{scope}")],
        ]
    )
    sent = await safe_edit_by_id(
        bot, message.chat.id, prompt_msg_id,
        "3️⃣ <b>Step 3/4 — Choose Bot API 9.4 Button Color</b>",
        reply_markup=kb,
    )
    if sent:
        await state.update_data(prompt_msg_id=sent.message_id)


@admin_router.callback_query(F.data.startswith("a:btn:style:"), StateFilter(BotAdminFlow.btn_add_style))
async def cb_btn_style(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    st_raw = callback.data.split(":")[3]  # type: ignore[union-attr]
    style = None if st_raw == "none" else st_raw
    await state.update_data(new_btn_style=style)
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    await state.set_state(BotAdminFlow.btn_add_icon)
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button("⏭ Skip / Keep Captured Icon", callback_data="a:btn:icon_skip", style="primary")],
            [APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:btn:open:{scope}")],
        ]
    )
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "4️⃣ <b>Step 4/4 — Optional Premium Custom Emoji Icon</b>\n\nSend any Telegram Premium Emoji (or numeric <code>custom_emoji_id</code>), or tap <b>Skip</b>.",
            reply_markup=kb,
        )
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


async def _ask_btn_placement(bot: Bot, chat_id: int, prompt_msg_id: Optional[int], state: FSMContext, bot_id: int) -> None:
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    await state.set_state(BotAdminFlow.btn_add_placement)
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("➕ New Row", callback_data="a:btn:place:new", style="success"),
                make_inline_button("➡️ Same Row (Side-by-Side)", callback_data="a:btn:place:same", style="primary"),
            ],
            [APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:btn:open:{scope}")],
        ]
    )
    sent = await safe_edit_by_id(bot, chat_id, prompt_msg_id, "📐 <b>Choose Row Placement</b>", reply_markup=kb)
    if sent:
        await state.update_data(prompt_msg_id=sent.message_id)


@admin_router.callback_query(F.data == "a:btn:icon_skip", StateFilter(BotAdminFlow.btn_add_icon))
async def cb_btn_icon_skip(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    if callback.message:
        await _ask_btn_placement(bot, callback.message.chat.id, callback.message.message_id, state, bot_id)


@admin_router.message(StateFilter(BotAdminFlow.btn_add_icon), F.chat.type == ChatType.PRIVATE)
async def fsm_btn_icon(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    cid = extract_custom_emoji_id(message)
    if not cid and message.text and message.text.strip().isdigit():
        cid = message.text.strip()
    await safe_delete_message(message)
    if cid:
        await state.update_data(new_btn_icon=cid)
    data = await state.get_data()
    await _ask_btn_placement(bot, message.chat.id, data.get("prompt_msg_id"), state, bot_id)


@admin_router.callback_query(F.data.startswith("a:btn:place:"), StateFilter(BotAdminFlow.btn_add_placement))
async def cb_btn_place(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    place = callback.data.split(":")[3]  # type: ignore[union-attr]
    data = await state.get_data()
    scope = data.get("btn_scope", "bc")
    rows_data, _ = await _load_buttons_for_scope(bot_id, scope, state)
    new_item = {
        "text": data.get("new_btn_text", "Link"),
        "url": data.get("new_btn_url", "https://t.me"),
        "style": data.get("new_btn_style"),
        "icon_custom_emoji_id": data.get("new_btn_icon"),
    }
    if place == "same" and rows_data:
        rows_data[-1].append(new_item)
    else:
        rows_data.append([new_item])
    await _save_buttons_for_scope(bot_id, scope, rows_data, state)
    await state.set_state(None)
    await callback.answer("✅ Button added!")
    if callback.message:
        await _render_button_builder(bot, callback.message.chat.id, callback.message.message_id, bot_id, scope, state, replace_msg=callback.message)


# -------------------- DUAL-MODE CHANNELS MANAGER & PER-CHANNEL OVERRIDES --------------------


async def _render_channels_list(bot_id: int, page: int, msg: Message) -> None:
    chs = APP.db.list_bot_channels_cached(bot_id)
    per_page = 6
    total_pages = max(1, (len(chs) + per_page - 1) // per_page)
    page = max(0, min(page, total_pages - 1))
    chunk = chs[page * per_page : (page + 1) * per_page]

    rows: List[List[InlineKeyboardButton]] = [
        [APP.db.ui_btn(bot_id, "btn_add_channel_inspect", callback_data="a:ch:add")]
    ]
    for c in chunk:
        j = "🟢" if int(c.get("join_dm_enabled", 1)) else "🔴"
        l = "🟢" if int(c.get("leave_dm_enabled", 1)) else "🔴"
        rows.append([
            make_inline_button(
                f"{j}/{l} {c['title'][:28]}",
                callback_data=f"a:ch:view:{c['chat_id']}",
            )
        ])
    nav: List[InlineKeyboardButton] = []
    if page > 0:
        nav.append(make_inline_button("◀️ Prev", callback_data=f"a:ch:list:{page - 1}"))
    if page + 1 < total_pages:
        nav.append(make_inline_button("Next ▶️", callback_data=f"a:ch:list:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:home")])

    txt = (
        f"📢 <b>Channels Manager</b> ({len(chs)} connected)\n\n"
        f"<i>Select a channel below to configure Join DM, Leave DM, Auto-Approve, or Custom Channel Overrides.\n"
        f"Badge: JoinDM / LeaveDM</i>"
    )
    await safe_edit(msg, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


async def _render_channel_card(bot: Bot, chat_id: int, msg_id: Optional[int], bot_id: int, ch_id: int, replace_msg: Optional[Message] = None) -> Optional[Message]:
    ch = APP.db.get_channel_cached(bot_id, ch_id)
    if ch is None:
        if replace_msg:
            await safe_edit(replace_msg, "❌ Channel not found.", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:ch:list:0")]]))
        return None
    j_on = bool(int(ch.get("join_dm_enabled", 1)))
    l_on = bool(int(ch.get("leave_dm_enabled", 1)))
    ap_on = bool(int(ch.get("auto_approve_join", 0)))
    ov_j = APP.db.get_channel_override_cached(bot_id, ch_id, "join_request")
    ov_l = APP.db.get_channel_override_cached(bot_id, ch_id, "leave")
    ov_j_on = bool(ov_j and int(ov_j.get("use_custom", 0)))
    ov_l_on = bool(ov_l and int(ov_l.get("use_custom", 0)))

    txt = (
        f"📢 <b>Channel Control — {html_lib.escape(ch['title'])}</b>\n\n"
        f"<blockquote>"
        f"🆔 Chat ID: <code>{ch_id}</code> ({html_lib.escape(ch.get('chat_type', 'channel'))})\n"
        f"📩 Join DMs Sent: <b>{ch.get('join_dms_sent', 0):,}</b>\n"
        f"👋 Leave DMs Sent: <b>{ch.get('leave_dms_sent', 0):,}</b>\n"
        f"🎯 Join DM Mode: <b>{'Custom Override' if ov_j_on else 'Global Default'}</b>\n"
        f"🎯 Leave DM Mode: <b>{'Custom Override' if ov_l_on else 'Global Default'}</b>"
        f"</blockquote>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button(f"📩 Join DM: {'ON 🟢' if j_on else 'OFF 🔴'}", callback_data=f"a:ch_tj:{ch_id}", style="success" if j_on else "danger"),
                make_inline_button(f"👋 Leave DM: {'ON 🟢' if l_on else 'OFF 🔴'}", callback_data=f"a:ch_tl:{ch_id}", style="success" if l_on else "danger"),
            ],
            [
                make_inline_button(
                    f"✅ Auto-Approve Join: {'ON 🟢' if ap_on else 'OFF (DM Only)'}",
                    callback_data=f"a:ch_ta:{ch_id}",
                    style="success" if ap_on else None,
                )
            ],
            [
                make_inline_button(f"🎨 Custom Join DM ({'ON' if ov_j_on else 'OFF'})", callback_data=f"a:ch_ov:{ch_id}:join_request", style="primary"),
                make_inline_button(f"🎨 Custom Leave DM ({'ON' if ov_l_on else 'OFF'})", callback_data=f"a:ch_ov:{ch_id}:leave", style="primary"),
            ],
            [
                make_inline_button("🗑 Disconnect", callback_data=f"a:ch_del:{ch_id}", style="danger"),
                APP.db.ui_btn(bot_id, "back", callback_data="a:ch:list:0"),
            ],
        ]
    )
    if replace_msg is not None:
        return await safe_edit(replace_msg, txt, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, txt, reply_markup=kb)


@admin_router.callback_query(F.data.startswith("a:ch:list:"))
async def cb_ch_list(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    page = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if callback.message:
        await _render_channels_list(bot_id, page, callback.message)


@admin_router.callback_query(F.data == "a:ch:add")
async def cb_ch_add(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.channel_add_forward)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:ch:list:0")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "➕ <b>Add or Inspect a Channel / Group</b>\n\n"
            "Forward <b>any post</b> from your channel/group here, <b>OR</b> send its <code>@username</code> or numeric <code>-100...</code> Channel ID.\n"
            "<i>Make sure this bot is added as an Admin in that channel first.</i>",
            reply_markup=kb,
        )
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


async def _inspect_and_render_channel(bot: Bot, chat_id: int, prompt_msg_id: Optional[int], bot_id: int, bot_record: Dict[str, Any], target_ch: Any) -> Optional[Message]:
    try:
        chat = await bot.get_chat(target_ch)
        member_count = await bot.get_chat_member_count(chat.id)
        bot_mem = await bot.get_chat_member(chat.id, bot.id)
    except Exception as exc:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:ch:list:0")]])
        return await safe_edit_by_id(
            bot, chat_id, prompt_msg_id,
            f"❌ <b>Could not inspect channel.</b>\nMake sure the bot is added as an Admin first.\n<code>{html_lib.escape(type(exc).__name__)}</code>",
            reply_markup=kb,
        )

    is_admin = bot_mem.status in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.CREATOR)
    can_invite = bool(getattr(bot_mem, "can_invite_users", False)) if is_admin else False
    can_post = bool(getattr(bot_mem, "can_post_messages", False)) if is_admin else False
    uname_disp = f"@{chat.username}" if chat.username else "Private Channel"

    txt = (
        "🔎 <b>Channel Detected &amp; Analyzed</b>\n\n"
        "<blockquote>"
        f"📢 Title: <b>{html_lib.escape(chat.title or str(chat.id))}</b>\n"
        f"🔗 Username: <b>{html_lib.escape(uname_disp)}</b>\n"
        f"🆔 Channel ID: <code>{chat.id}</code>\n"
        f"👥 Members: <b>{member_count:,}</b>\n"
        f"🤖 Bot Admin Status: <b>{'✅ Administrator' if is_admin else '❌ Not Admin Yet'}</b>\n"
        f"• Invite Users (Join Requests): <b>{'✅ Yes' if can_invite else '❌ Missing'}</b>\n"
        f"• Manage Chat (Leave Events): <b>{'✅ Yes' if is_admin else '❌ Missing'}</b>\n"
        f"• Post Messages: <b>{'✅ Yes' if can_post else '❌ Missing'}</b>"
        "</blockquote>"
    )
    if is_admin:
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [
                    make_inline_button("✅ Save & Select Channel", callback_data=f"a:ch:confirm_add:{chat.id}", style="success"),
                    APP.db.ui_btn(bot_id, "cancel", callback_data="a:ch:list:0"),
                ]
            ]
        )
    else:
        add_url = f"https://t.me/{bot_record.get('username', '')}?startchannel=true&admin=invite_users+post_messages+manage_chat"
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [make_inline_button("➕ Add Bot as Admin Now", url=add_url, style="primary")],
                [
                    make_inline_button("🔄 Re-Check Permissions", callback_data=f"a:ch:recheck:{chat.id}", style="primary"),
                    APP.db.ui_btn(bot_id, "cancel", callback_data="a:ch:list:0"),
                ],
            ]
        )
    return await safe_edit_by_id(bot, chat_id, prompt_msg_id, txt, reply_markup=kb)


@admin_router.message(StateFilter(BotAdminFlow.channel_add_forward), F.chat.type == ChatType.PRIVATE)
async def fsm_ch_add_forward(message: Message, state: FSMContext, bot: Bot, bot_id: int, bot_record: Dict[str, Any]) -> None:
    target, err = extract_channel_target_from_message(message)
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if err or target is None:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:ch:list:0")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"⚠️ {html_lib.escape(err or 'Invalid input')}", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await state.clear()
    await _inspect_and_render_channel(bot, message.chat.id, prompt_msg_id, bot_id, bot_record, target)


@admin_router.callback_query(F.data.startswith("a:ch:recheck:"))
async def cb_ch_recheck(callback: CallbackQuery, bot: Bot, bot_id: int, bot_record: Dict[str, Any], is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer("🔄 Checking...")
    cid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if callback.message:
        await _inspect_and_render_channel(bot, callback.message.chat.id, callback.message.message_id, bot_id, bot_record, cid)


@admin_router.callback_query(F.data.startswith("a:ch:confirm_add:"))
async def cb_ch_confirm_add(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    cid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    try:
        chat = await bot.get_chat(cid)
        await APP.db.upsert_channel(
            bot_id=bot_id,
            chat_id=chat.id,
            title=chat.title or str(chat.id),
            chat_type=str(chat.type.value if hasattr(chat.type, "value") else chat.type),
            added_by=callback.from_user.id,
        )
        await callback.answer("✅ Channel saved!")
        if callback.message:
            await _render_channel_card(bot, callback.message.chat.id, callback.message.message_id, bot_id, chat.id, replace_msg=callback.message)
    except Exception:
        await callback.answer("❌ Could not fetch channel.", show_alert=True)


@admin_router.callback_query(F.data.startswith("a:ch:view:"))
async def cb_ch_view(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    cid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if callback.message:
        await _render_channel_card(bot, callback.message.chat.id, callback.message.message_id, bot_id, cid, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:ch_tj:"))
async def cb_ch_toggle_join(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    cid = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    ch = APP.db.get_channel_cached(bot_id, cid)
    if ch:
        nv = 0 if int(ch.get("join_dm_enabled", 1)) else 1
        await APP.db.update_channel_fields(bot_id, cid, join_dm_enabled=nv)
        await callback.answer(f"Join DM {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_channel_card(bot, callback.message.chat.id, callback.message.message_id, bot_id, cid, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:ch_tl:"))
async def cb_ch_toggle_leave(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    cid = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    ch = APP.db.get_channel_cached(bot_id, cid)
    if ch:
        nv = 0 if int(ch.get("leave_dm_enabled", 1)) else 1
        await APP.db.update_channel_fields(bot_id, cid, leave_dm_enabled=nv)
        await callback.answer(f"Leave DM {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_channel_card(bot, callback.message.chat.id, callback.message.message_id, bot_id, cid, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:ch_ta:"))
async def cb_ch_toggle_approve(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    cid = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    ch = APP.db.get_channel_cached(bot_id, cid)
    if ch:
        nv = 0 if int(ch.get("auto_approve_join", 0)) else 1
        await APP.db.update_channel_fields(bot_id, cid, auto_approve_join=nv)
        await callback.answer(f"Auto-Approve {'ON (DM+Approve)' if nv else 'OFF (DM Only)'}")
    if callback.message:
        await _render_channel_card(bot, callback.message.chat.id, callback.message.message_id, bot_id, cid, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:ch_del:"))
async def cb_ch_del(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    cid = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    await APP.db.delete_channel(bot_id, cid)
    await callback.answer("🗑 Channel disconnected.")
    if callback.message:
        await _render_channels_list(bot_id, 0, callback.message)


# Feature 1: Per-Channel Custom Auto-DM Override Editor
async def _render_ch_override_editor(bot: Bot, chat_id: int, msg_id: Optional[int], bot_id: int, ch_id: int, ttype: str, replace_msg: Optional[Message] = None) -> Optional[Message]:
    ov = APP.db.get_channel_override_cached(bot_id, ch_id, ttype)
    use_c = bool(ov and int(ov.get("use_custom", 0)))
    mtype = (ov.get("media_type") if ov else None) or "Text Only"
    try:
        btns = json.loads((ov.get("buttons_json") if ov else "[]") or "[]")
        btn_cnt = sum(len(r) for r in btns if isinstance(r, list))
    except Exception:
        btn_cnt = 0

    txt = (
        f"🎨 <b>Channel Custom Override — {TRIGGER_LABELS.get(ttype, ttype)}</b>\n\n"
        f"• Channel ID: <code>{ch_id}</code>\n"
        f"• Override Active: <b>{'ON 🟢 (Custom)' if use_c else 'OFF 🔴 (Uses Global Template)'}</b>\n"
        f"• Media: <b>{html_lib.escape(str(mtype).title())}</b> | Buttons: <b>{btn_cnt}</b>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button(f"Override: {'ON 🟢' if use_c else 'OFF 🔴'}", callback_data=f"a:ch_ov_tog:{ch_id}:{ttype}", style="success" if use_c else "danger")],
            [make_inline_button("✏️ Set Custom Text / Media", callback_data=f"a:ch_ov_edit:{ch_id}:{ttype}", style="primary")],
            [make_inline_button(f"🔘 Custom Buttons ({btn_cnt})", callback_data=f"a:btn:open:ov:{ch_id}:{ttype}", style="primary")],
            [APP.db.ui_btn(bot_id, "back", callback_data=f"a:ch:view:{ch_id}")],
        ]
    )
    if replace_msg is not None:
        return await safe_edit(replace_msg, txt, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, txt, reply_markup=kb)


@admin_router.callback_query(F.data.startswith("a:ch_ov:"))
async def cb_ch_ov_open(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    parts = callback.data.split(":")  # type: ignore[union-attr]
    cid, ttype = int(parts[2]), parts[3]
    if callback.message:
        await _render_ch_override_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, cid, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:ch_ov_tog:"))
async def cb_ch_ov_tog(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    parts = callback.data.split(":")  # type: ignore[union-attr]
    cid, ttype = int(parts[2]), parts[3]
    ov = APP.db.get_channel_override_cached(bot_id, cid, ttype)
    nv = 0 if (ov and int(ov.get("use_custom", 0))) else 1
    await APP.db.upsert_channel_override(bot_id, cid, ttype, use_custom=nv)
    await callback.answer(f"Custom override {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_ch_override_editor(bot, callback.message.chat.id, callback.message.message_id, bot_id, cid, ttype, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:ch_ov_edit:"))
async def cb_ch_ov_edit(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    parts = callback.data.split(":")  # type: ignore[union-attr]
    cid, ttype = int(parts[2]), parts[3]
    await state.set_state(BotAdminFlow.ch_override_edit)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:ch_ov:{cid}:{ttype}")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "✏️ <b>Send Channel-Specific Auto-DM Content</b>\n\nSend text, photo, video, GIF, or document (Premium Emojis preserved).",
            reply_markup=kb,
        )
        await state.update_data(ov_cid=cid, ov_ttype=ttype, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.ch_override_edit), F.chat.type == ChatType.PRIVATE)
async def fsm_ch_ov_edit(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    data = await state.get_data()
    cid, ttype = int(data["ov_cid"]), data["ov_ttype"]
    prompt_msg_id = data.get("prompt_msg_id")
    fid, mtype = extract_media_info(message)
    html_txt = extract_rich_html(message)
    await safe_delete_message(message)
    if not html_txt and not fid:
        return
    await APP.db.upsert_channel_override(bot_id, cid, ttype, use_custom=1, html_text=html_txt, media_file_id=fid, media_type=mtype)
    await state.clear()
    await _render_ch_override_editor(bot, message.chat.id, prompt_msg_id, bot_id, cid, ttype)


# -------------------- PER-BOT ULTRA-FAST BROADCAST STUDIO + SCHEDULER --------------------


async def _render_bc_menu(bot_id: int, state: FSMContext, msg: Message, is_owner: bool = False) -> None:
    data = await state.get_data()
    mode = data.get("bc_mode", "copy")
    target = data.get("bc_target", "all")
    btns_json = data.get("bc_buttons_json", "[]")
    try:
        b_rows = json.loads(btns_json)
        btn_cnt = sum(len(r) for r in b_rows if isinstance(r, list))
    except Exception:
        btn_cnt = 0

    est = await APP.db.count_broadcast_targets(bot_id, target)
    target_labels = {"all": "👥 All Reachable", "active_24h": "🔥 Active 24h", "active_7d": "📈 Active 7d", "join_request": "📩 Join Requesters"}
    if is_owner:
        quota_line = "👑 Quota: <b>Unlimited (Platform Owner)</b>"
    else:
        _, _, q_msg = await APP.db.check_clone_broadcast_quota(bot_id, APP.config.owner_id)
        quota_line = f"📊 Monthly Quota: {q_msg}"

    txt = (
        "📣 <b>Ultra-Fast Broadcast Studio</b>\n\n"
        "<blockquote>"
        f"• Delivery Mode: <b>{'📋 Copy Mode (Clean)' if mode == 'copy' else '↪️ Forward Mode'}</b>\n"
        f"• Audience: <b>{target_labels.get(target, target)}</b> (~<b>{est:,}</b> users)\n"
        f"• Attached Buttons: <b>{btn_cnt}</b> (Copy Mode)\n"
        f"• {quota_line}"
        "</blockquote>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("📋 Copy Mode", callback_data="a:bc:mode:copy", style="primary" if mode == "copy" else None),
                make_inline_button("↪️ Forward Mode", callback_data="a:bc:mode:forward", style="primary" if mode == "forward" else None),
            ],
            [
                make_inline_button("👥 All", callback_data="a:bc:tgt:all", style="primary" if target == "all" else None),
                make_inline_button("🔥 24h", callback_data="a:bc:tgt:active_24h", style="primary" if target == "active_24h" else None),
                make_inline_button("📈 7d", callback_data="a:bc:tgt:active_7d", style="primary" if target == "active_7d" else None),
                make_inline_button("📩 Req", callback_data="a:bc:tgt:join_request", style="primary" if target == "join_request" else None),
            ],
            [make_inline_button(f"🔘 Attach Custom Buttons ({btn_cnt})", callback_data="a:btn:open:bc", style="primary")],
            [
                APP.db.ui_btn(bot_id, "btn_send_now", callback_data="a:bc:prompt:now"),
                APP.db.ui_btn(bot_id, "btn_schedule_later", callback_data="a:bc:prompt:sched"),
            ],
            [
                make_inline_button("📅 Scheduled Queue", callback_data="a:bc:sched_list"),
                APP.db.ui_btn(bot_id, "back", callback_data="a:home"),
            ],
        ]
    )
    await safe_edit(msg, txt, reply_markup=kb)


@admin_router.callback_query(F.data == "a:bc:menu")
async def cb_bc_menu(callback: CallbackQuery, state: FSMContext, bot_id: int, is_owner: bool, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.set_state(None)
    await callback.answer()
    if callback.message:
        await _render_bc_menu(bot_id, state, callback.message, is_owner=is_owner)


@admin_router.callback_query(F.data.startswith("a:bc:mode:"))
async def cb_bc_mode(callback: CallbackQuery, state: FSMContext, bot_id: int, is_owner: bool, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    mode = callback.data.split(":")[3]  # type: ignore[union-attr]
    await state.update_data(bc_mode=mode)
    await callback.answer(f"Mode: {mode.title()}")
    if callback.message:
        await _render_bc_menu(bot_id, state, callback.message, is_owner=is_owner)


@admin_router.callback_query(F.data.startswith("a:bc:tgt:"))
async def cb_bc_tgt(callback: CallbackQuery, state: FSMContext, bot_id: int, is_owner: bool, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    tgt = callback.data.split(":")[3]  # type: ignore[union-attr]
    await state.update_data(bc_target=tgt)
    await callback.answer(f"Audience updated.")
    if callback.message:
        await _render_bc_menu(bot_id, state, callback.message, is_owner=is_owner)


@admin_router.callback_query(F.data.startswith("a:bc:prompt:"))
async def cb_bc_prompt(callback: CallbackQuery, state: FSMContext, bot_id: int, is_owner: bool, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    if not is_owner:
        allowed, _, q_msg = await APP.db.check_clone_broadcast_quota(bot_id, APP.config.owner_id)
        if not allowed:
            await callback.answer(re.sub(r"<[^>]+>", "", q_msg)[:190], show_alert=True)
            return
    await callback.answer()
    when = callback.data.split(":")[3]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.bc_content)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:bc:menu")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "📣 <b>Send Broadcast Content</b>\n\nSend any Text, Photo, Video, GIF, or Document (with Premium Emojis &amp; formatting).",
            reply_markup=kb,
        )
        await state.update_data(bc_when=when, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.bc_content), F.chat.type == ChatType.PRIVATE)
async def fsm_bc_content(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    data = await state.get_data()
    mode = data.get("bc_mode", "copy")
    target = data.get("bc_target", "all")
    btns_json = data.get("bc_buttons_json", "[]")
    when = data.get("bc_when", "now")
    prompt_msg_id = data.get("prompt_msg_id")

    fid, mtype = extract_media_info(message)
    html_txt = extract_rich_html(message)
    content = {
        "html_text": html_txt,
        "media_file_id": fid,
        "media_type": mtype,
        "from_chat_id": message.chat.id,
        "message_id": message.message_id,
        "source_bot_id": bot_id,
    }
    if mode != "forward":
        await safe_delete_message(message)

    if not html_txt and not fid:
        return

    if when == "sched":
        await state.update_data(bc_pending_content=content)
        await state.set_state(BotAdminFlow.bc_schedule_time)
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:bc:menu")]])
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "🕒 <b>When should this broadcast run?</b>\n\nSend a relative delay like <code>30m</code>, <code>2h</code>, <code>1d</code>\n"
            "OR an exact IST time like <code>2026-12-03 20:00 IST</code>.",
            reply_markup=kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    uid = message.from_user.id if message.from_user else 0
    is_own = uid == APP.config.owner_id
    if not is_own:
        allowed, _, q_msg = await APP.db.check_clone_broadcast_quota(bot_id, APP.config.owner_id)
        if not allowed:
            await state.clear()
            await safe_edit_by_id(
                bot, message.chat.id, prompt_msg_id,
                f"🚫 <b>Broadcast Limit Reached</b>\n\n{q_msg}",
                reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:bc:menu")]]),
            )
            return
    await APP.db.record_broadcast_usage(bot_id, uid, is_owner=is_own)
    await state.clear()
    APP.bc_manager.launch_bot_broadcast(
        target_bot_id=bot_id,
        report_bot=bot,
        report_chat_id=message.chat.id,
        report_msg_id=prompt_msg_id,
        mode=mode,
        target=target,
        content=content,
        buttons_json=btns_json,
    )


@admin_router.message(StateFilter(BotAdminFlow.bc_schedule_time), F.chat.type == ChatType.PRIVATE)
async def fsm_bc_sched_time(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    run_at = parse_schedule_time_utc(raw)
    if not run_at:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:bc:menu")]])
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "❌ Invalid future time. Try <code>30m</code>, <code>2h</code>, or <code>YYYY-MM-DD HH:MM IST</code>.",
            reply_markup=kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    jid = await APP.db.create_scheduled_broadcast(
        bot_id=bot_id,
        is_global=0,
        mode=data.get("bc_mode", "copy"),
        target=data.get("bc_target", "all"),
        content=data["bc_pending_content"],
        buttons_json=data.get("bc_buttons_json", "[]"),
        run_at_utc=run_at,
        created_by=message.from_user.id if message.from_user else 0,
    )
    await state.clear()
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:bc:menu")]])
    await safe_edit_by_id(
        bot, message.chat.id, prompt_msg_id,
        f"✅ <b>Broadcast Scheduled (#{jid})</b>\n\nScheduled UTC time: <code>{run_at}</code>",
        reply_markup=kb,
    )


@admin_router.callback_query(F.data == "a:bc:sched_list")
async def cb_bc_sched_list(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    jobs = await APP.db.list_scheduled_broadcasts(bot_id=bot_id, is_global=0)
    rows: List[List[InlineKeyboardButton]] = []
    if not jobs:
        txt = "📅 <b>Scheduled Broadcasts</b>\n\n<i>No pending scheduled broadcasts.</i>"
    else:
        lines = ["📅 <b>Scheduled Broadcasts</b>\n"]
        for j in jobs[:10]:
            lines.append(f"• <b>#{j['job_id']}</b> — <code>{j['run_at_utc']} UTC</code> ({j['mode']} / {j['target']})")
            rows.append([make_inline_button(f"🗑 Cancel #{j['job_id']}", callback_data=f"a:bc:sched_del:{j['job_id']}", style="danger")])
        txt = "\n".join(lines)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:bc:menu")])
    if callback.message:
        await safe_edit(callback.message, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@admin_router.callback_query(F.data.startswith("a:bc:sched_del:"))
async def cb_bc_sched_del(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    jid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    await APP.db.cancel_scheduled_broadcast(jid)
    await callback.answer("🗑 Scheduled broadcast cancelled.")
    await cb_bc_sched_list(callback, bot_id, is_bot_admin)


@admin_router.callback_query(F.data.startswith("a:bc:stop:"))
async def cb_bc_stop(callback: CallbackQuery, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    jid = callback.data.split(":")[3]  # type: ignore[union-attr]
    APP.bc_manager.cancel_job(jid)
    await callback.answer("⏹ Stopping broadcast...", show_alert=False)


# ==============================================================================
# SECTION 11: PER-BOT ADMIN ROUTER (PART B: ANALYTICS, CMS, FSUB, USERS, SECURITY, SYSTEM)
# ==============================================================================


# -------------------- REAL ANALYTICS + CAMPAIGNS + CSV EXPORT --------------------


@admin_router.callback_query(F.data == "a:stats")
async def cb_admin_stats(callback: CallbackQuery, state: FSMContext, bot_id: int, bot_record: Dict[str, Any], is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    s = await APP.db.get_bot_analytics(bot_id)
    ram = get_ram_mb()
    qdepth = APP.dm_engine.queue.qsize()
    txt = (
        f"📊 <b>Real Usage Analytics — @{html_lib.escape(bot_record.get('username', ''))}</b>\n\n"
        f"<blockquote>"
        f"👥 Total Real Users: <b>{s['total_users']:,}</b> (+{s['new_today']:,} today)\n"
        f"🟢 Reachable: <b>{s['reachable_users']:,}</b> | 🔴 Blocked/Dead: <b>{max(0, s['total_users'] - s['reachable_users'] - s['banned_users']):,}</b> | 🚫 Banned: <b>{s['banned_users']:,}</b>\n"
        f"🔥 Active (24h / 7d): <b>{s['active_24h']:,}</b> / <b>{s['active_7d']:,}</b>\n"
        f"📢 Connected Channels: <b>{s['total_channels']:,}</b>\n\n"
        f"📨 <b>Today's DMs:</b> {s['dms_today']:,} (Join: {s['req_today']:,} | Leave: {s['leave_today']:,} | Start: {s['start_today']:,})\n"
        f"📈 <b>All-Time DMs:</b> {s['all_time_dms']:,} (Join: {s['join_dms_all']:,} | Leave: {s['leave_dms_all']:,} | Start: {s['start_dms_all']:,})\n"
        f"✅ Join Approved: <b>{s['join_approved_all']:,}</b> | 📣 Broadcasts: <b>{s['broadcasts_all']:,}</b>\n"
        f"🎯 Delivery Success Rate: <b>{s['success_pct']}%</b>\n\n"
        f"⚙️ Live Queue Depth: <b>{qdepth}</b> | Process RAM: <b>{ram} MB</b>"
        f"</blockquote>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                APP.db.ui_btn(bot_id, "btn_campaigns", callback_data="a:camp:list"),
                APP.db.ui_btn(bot_id, "btn_export_csv", callback_data="a:csv:export"),
            ],
            [
                make_inline_button("🔄 Refresh", callback_data="a:stats"),
                APP.db.ui_btn(bot_id, "back", callback_data="a:home"),
            ],
        ]
    )
    if callback.message:
        await safe_edit(callback.message, txt, reply_markup=kb)


@admin_router.callback_query(F.data == "a:csv:export")
async def cb_csv_export(callback: CallbackQuery, bot: Bot, bot_id: int, bot_record: Dict[str, Any], is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer("📥 Generating CSV export...")
    if callback.message is None:
        return
    tmp_path = os.path.join(tempfile.gettempdir(), f"users_{bot_id}_{int(time.time())}.csv")
    try:
        cnt = await APP.db.export_bot_users_csv(bot_id, tmp_path)
        await bot.send_document(
            chat_id=callback.message.chat.id,
            document=FSInputFile(tmp_path, filename=f"{bot_record.get('username', bot_id)}_users.csv"),
            caption=f"📥 <b>Real Users Export</b> — <b>{cnt:,}</b> records.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if os.path.exists(tmp_path):
            try:
                os.remove(tmp_path)
            except OSError:
                pass


# Feature 4: Deep-Link Campaign Tracking
@admin_router.callback_query(F.data == "a:camp:list")
async def cb_camp_list(callback: CallbackQuery, state: FSMContext, bot_id: int, bot_record: Dict[str, Any], is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    camps = await APP.db.list_campaigns(bot_id)
    uname = bot_record.get("username", "")
    rows: List[List[InlineKeyboardButton]] = [
        [make_inline_button("➕ Create Campaign Link", callback_data="a:camp:new", style="success")]
    ]
    if not camps:
        txt = "🔗 <b>Campaign &amp; Referral Links</b>\n\n<i>No tracking links created yet.</i>"
    else:
        lines = ["🔗 <b>Campaign &amp; Referral Links</b>\n"]
        for c in camps[:10]:
            link = f"https://t.me/{uname}?start=c_{c['code']}"
            lines.append(
                f"• <b>{html_lib.escape(c['title'])}</b> — Clicks: <b>{c['total_clicks']:,}</b> | New: <b>{c['unique_new_users']:,}</b>\n"
                f"  <code>{link}</code>"
            )
            rows.append([make_inline_button(f"🗑 Delete {c['title'][:22]}", callback_data=f"a:camp:del:{c['code']}", style="danger")])
        txt = "\n".join(lines)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:stats")])
    if callback.message:
        await safe_edit(callback.message, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@admin_router.callback_query(F.data == "a:camp:new")
async def cb_camp_new(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.campaign_create)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:camp:list")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "➕ <b>Create Tracking Campaign</b>\n\nSend a short name for this campaign (e.g. <code>Instagram Bio</code> or <code>YouTube Promo</code>).",
            reply_markup=kb,
        )
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.campaign_create), F.chat.type == ChatType.PRIVATE)
async def fsm_camp_create(message: Message, state: FSMContext, bot: Bot, bot_id: int, bot_record: Dict[str, Any]) -> None:
    title = (message.text or "").strip()[:80]
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if not title:
        return
    code = uuid.uuid4().hex[:8]
    await APP.db.create_campaign(bot_id, code, title)
    await state.clear()
    link = f"https://t.me/{bot_record.get('username', '')}?start=c_{code}"
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:camp:list")]])
    await safe_edit_by_id(
        bot, message.chat.id, prompt_msg_id,
        f"✅ <b>Campaign Created!</b>\n\n"
        f"Title: <b>{html_lib.escape(title)}</b>\n"
        f"Tracking URL:\n<code>{link}</code>",
        reply_markup=kb,
    )


@admin_router.callback_query(F.data.startswith("a:camp:del:"))
async def cb_camp_del(callback: CallbackQuery, state: FSMContext, bot_id: int, bot_record: Dict[str, Any], is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    code = callback.data.split(":")[3]  # type: ignore[union-attr]
    await APP.db.delete_campaign(bot_id, code)
    await callback.answer("🗑 Campaign deleted.")
    await cb_camp_list(callback, state, bot_id, bot_record, is_bot_admin)


# -------------------- DYNAMIC UI & PREMIUM EMOJI CMS --------------------


async def _require_cms_owner_cb(callback: CallbackQuery) -> bool:
    if callback.from_user.id != APP.config.owner_id:
        await callback.answer("⛔ Only the Platform Owner can edit UI & Emoji CMS.", show_alert=True)
        return False
    return True


@admin_router.callback_query(F.data == "a:cms:home")
async def cb_cms_home(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    cur_sup = APP.db.get_support_url_cached(APP.config.owner_id)
    txt = (
        "🎨 <b>UI &amp; Premium Emoji CMS (Owner Only)</b>\n\n"
        "Customize every system screen, every Bot API 9.4+ button label, color style, Premium Custom Emoji icon, and Support redirect link.\n\n"
        f"💬 Current Support Link: <code>{html_lib.escape(cur_sup)}</code>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("🔘 Button Editor", callback_data="a:cms:btns:0", style="primary"),
                make_inline_button("📄 Screen Text Editor", callback_data="a:cms:screens", style="primary"),
            ],
            [
                make_inline_button("💬 Set Support Username / Link", callback_data="a:cms:sup_link", style="success"),
                make_inline_button("🎨 Theme Export / Import", callback_data="a:cms:theme"),
            ],
            [APP.db.ui_btn(bot_id, "back", callback_data="a:home")],
        ]
    )
    if callback.message:
        await safe_edit(callback.message, txt, reply_markup=kb)


@admin_router.callback_query(F.data == "a:cms:sup_link")
async def cb_cms_sup_link(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.cms_edit_support_link)
    cur_sup = APP.db.get_support_url_cached(APP.config.owner_id)
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button("♻️ Reset to Owner ID", callback_data="a:cms:sup_reset", style="danger")],
            [APP.db.ui_btn(bot_id, "cancel", callback_data="a:cms:home")],
        ]
    )
    if callback.message:
        sent = await safe_edit(
            callback.message,
            f"💬 <b>Set Support Button Redirect</b>\n\n"
            f"Current: <code>{html_lib.escape(cur_sup)}</code>\n\n"
            f"Send your Telegram <code>@username</code> (e.g. <code>@YourUsername</code>) or full link (<code>https://t.me/...</code>).\n"
            f"<i>To change the button's label, color, or Premium Emoji, edit <code>support_btn</code> in Button Editor.</i>",
            reply_markup=kb,
        )
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.callback_query(F.data == "a:cms:sup_reset")
async def cb_cms_sup_reset(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await state.clear()
    await APP.db.set_support_link("")
    await callback.answer("♻️ Reset to Owner ID!")
    await cb_cms_home(callback, state, bot_id, is_bot_admin)


@admin_router.message(StateFilter(BotAdminFlow.cms_edit_support_link), F.chat.type == ChatType.PRIVATE)
async def fsm_cms_sup_link(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if not raw or " " in raw:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:cms:home")]])
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "❌ Send a valid <code>@username</code> or <code>https://t.me/...</code> link (no spaces).",
            reply_markup=kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    saved_url = await APP.db.set_support_link(raw)
    await state.clear()
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:cms:home")]])
    await safe_edit_by_id(
        bot, message.chat.id, prompt_msg_id,
        f"✅ <b>Support Link Saved!</b>\n\nTapping the Support button on <code>/start</code> will now redirect users to:\n<code>{html_lib.escape(saved_url)}</code>",
        reply_markup=kb,
    )


@admin_router.callback_query(F.data == "a:cms:screens")
async def cb_cms_screens(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    rows: List[List[InlineKeyboardButton]] = [
        [make_inline_button("🚀 Edit Welcome / Start Message", callback_data="a:tpl:start", style="success")]
    ]
    keys = list(DEFAULT_UI_SCREENS.keys())
    for i in range(0, len(keys), 2):
        r = [make_inline_button(f"📄 {k}", callback_data=f"a:cms:scr_v:{k}", style="primary") for k in keys[i : i + 2]]
        rows.append(r)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:cms:home")])
    if callback.message:
        await safe_edit(
            callback.message,
            "📄 <b>All Bot Messages &amp; Screens Editor (Owner Only)</b>\n\n"
            "<i>Edit any system message below with HTML, media &amp; Premium Emojis. Changes apply across the entire platform!</i>",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=rows),
        )


@admin_router.callback_query(F.data.startswith("a:cms:scr_v:"))
async def cb_cms_scr_view(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    skey = callback.data.split(":")[3]  # type: ignore[union-attr]
    scr = APP.db.get_screen_cached(bot_id, skey)
    mtype = scr.get("media_type") or "Text Only"
    txt = f"📄 <b>Screen Editor: <code>{html_lib.escape(skey)}</code></b>\n\nMedia: <b>{html_lib.escape(str(mtype).title())}</b>\nTap 👁 Live Preview to see exact formatting."
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("✏️ Edit Content", callback_data=f"a:cms:scr_e:{skey}", style="primary"),
                make_inline_button("👁 Live Preview", callback_data=f"a:cms:scr_p:{skey}", style="success"),
            ],
            [
                make_inline_button("♻️ Reset Default", callback_data=f"a:cms:scr_r:{skey}", style="danger"),
                APP.db.ui_btn(bot_id, "back", callback_data="a:cms:screens"),
            ],
        ]
    )
    if callback.message:
        await safe_edit(callback.message, txt, reply_markup=kb)


@admin_router.callback_query(F.data.startswith("a:cms:scr_p:"))
async def cb_cms_scr_prev(callback: CallbackQuery, bot: Bot, bot_id: int, bot_record: Dict[str, Any], is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await callback.answer("👁 Sending preview...")
    skey = callback.data.split(":")[3]  # type: ignore[union-attr]
    scr = APP.db.get_screen_cached(bot_id, skey)
    u = callback.from_user
    fname = html_lib.escape(u.first_name or "User")
    txt = safe_format_template(
        scr["html_text"],
        first_name=fname,
        mention=f'<a href="tg://user?id={u.id}">{fname}</a>',
        brand_name=html_lib.escape(bot_record.get("brand_name", "AutoDM Pro")),
        bot_name=html_lib.escape(bot_record.get("username", "")),
    )
    if callback.message:
        await render_rich_message(bot, callback.message.chat.id, txt, scr.get("media_file_id"), scr.get("media_type"))


@admin_router.callback_query(F.data.startswith("a:cms:scr_r:"))
async def cb_cms_scr_reset(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    skey = callback.data.split(":")[3]  # type: ignore[union-attr]
    await APP.db.reset_screen(bot_id, skey)
    await callback.answer("♻️ Screen reset!")
    await cb_cms_scr_view(callback, state, bot_id, is_bot_admin)


@admin_router.callback_query(F.data.startswith("a:cms:scr_e:"))
async def cb_cms_scr_edit(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await callback.answer()
    skey = callback.data.split(":")[3]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.cms_edit_screen)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:cms:scr_v:{skey}")]])
    if callback.message:
        sent = await safe_edit(callback.message, f"✏️ Send new text or media+caption for <code>{html_lib.escape(skey)}</code>.", reply_markup=kb)
        await state.update_data(cms_skey=skey, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.cms_edit_screen), F.chat.type == ChatType.PRIVATE)
async def fsm_cms_scr_edit(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    data = await state.get_data()
    skey = data["cms_skey"]
    prompt_msg_id = data.get("prompt_msg_id")
    fid, mtype = extract_media_info(message)
    html_txt = extract_rich_html(message)
    await safe_delete_message(message)
    if not html_txt and not fid:
        return
    await APP.db.update_screen(bot_id, skey, html_txt, fid, mtype)
    await state.clear()
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data=f"a:cms:scr_v:{skey}")]])
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Updated <code>{html_lib.escape(skey)}</code> screen!", reply_markup=kb)


@admin_router.callback_query(F.data.startswith("a:cms:btns:"))
async def cb_cms_btns(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    page = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    all_btns = APP.db.list_ui_buttons_cached(bot_id)
    per_page = 8
    total_pages = max(1, (len(all_btns) + per_page - 1) // per_page)
    page = max(0, min(page, total_pages - 1))
    chunk = all_btns[page * per_page : (page + 1) * per_page]

    rows: List[List[InlineKeyboardButton]] = []
    for i in range(0, len(chunk), 2):
        r = []
        for b in chunk[i : i + 2]:
            r.append(
                make_inline_button(
                    text=b["text"],
                    callback_data=f"a:cms:bv:{b['button_key']}",
                    style=b.get("style"),
                    icon_custom_emoji_id=b.get("icon_custom_emoji_id"),
                )
            )
        rows.append(r)

    nav: List[InlineKeyboardButton] = []
    if page > 0:
        nav.append(make_inline_button("◀️ Prev", callback_data=f"a:cms:btns:{page - 1}"))
    if page + 1 < total_pages:
        nav.append(make_inline_button("Next ▶️", callback_data=f"a:cms:btns:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:cms:home")])
    if callback.message:
        await safe_edit(
            callback.message,
            f"🔘 <b>Button CMS Editor</b> (Page {page + 1}/{total_pages})\n\n<i>Tap any live button below to edit its label, color, or Premium Emoji icon.</i>",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=rows),
        )


async def _render_cms_btn_inspector(bot: Bot, chat_id: int, msg_id: Optional[int], bot_id: int, bkey: str, replace_msg: Optional[Message] = None) -> Optional[Message]:
    txt_val, st, ic = APP.db.get_ui_button_cfg(bot_id, bkey)
    body = (
        f"🔘 <b>Button Inspector: <code>{html_lib.escape(bkey)}</code></b>\n\n"
        f"• Label: <b>{html_lib.escape(txt_val)}</b>\n"
        f"• Color Style: <b>{st or 'Default'}</b>\n"
        f"• Premium Emoji ID: <code>{ic or 'None'}</code>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button(f"Preview: {txt_val}", callback_data="a:noop", style=st, icon_custom_emoji_id=ic)],
            [
                make_inline_button("✏️ Edit Label", callback_data=f"a:cms:bl:{bkey}", style="primary"),
                make_inline_button("✨ Set Premium Icon", callback_data=f"a:cms:bi:{bkey}", style="primary"),
            ],
            [
                make_inline_button("⚪ Default", callback_data=f"a:cms:bs:{bkey}:none"),
                make_inline_button("🔵 Blue", callback_data=f"a:cms:bs:{bkey}:primary", style="primary"),
                make_inline_button("🟢 Green", callback_data=f"a:cms:bs:{bkey}:success", style="success"),
                make_inline_button("🔴 Red", callback_data=f"a:cms:bs:{bkey}:danger", style="danger"),
            ],
            [
                make_inline_button("🗑 Clear Icon", callback_data=f"a:cms:bc:{bkey}", style="danger"),
                make_inline_button("♻️ Reset", callback_data=f"a:cms:br:{bkey}", style="danger"),
            ],
            [APP.db.ui_btn(bot_id, "back", callback_data="a:cms:btns:0")],
        ]
    )
    if replace_msg is not None:
        return await safe_edit(replace_msg, body, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, body, reply_markup=kb)


@admin_router.callback_query(F.data == "a:noop")
async def cb_noop(callback: CallbackQuery) -> None:
    await callback.answer("👁 Live button preview")


@admin_router.callback_query(F.data.startswith("a:cms:bv:"))
async def cb_cms_bv(callback: CallbackQuery, state: FSMContext, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    bkey = callback.data.split(":")[3]  # type: ignore[union-attr]
    if callback.message:
        await _render_cms_btn_inspector(bot, callback.message.chat.id, callback.message.message_id, bot_id, bkey, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:cms:bs:"))
async def cb_cms_bs(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    parts = callback.data.split(":")  # type: ignore[union-attr]
    bkey, st_raw = parts[3], parts[4]
    st = None if st_raw == "none" else st_raw
    await APP.db.update_ui_button(bot_id, bkey, style=st)
    await callback.answer("🎨 Color updated!")
    if callback.message:
        await _render_cms_btn_inspector(bot, callback.message.chat.id, callback.message.message_id, bot_id, bkey, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:cms:bc:"))
async def cb_cms_bc(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    bkey = callback.data.split(":")[3]  # type: ignore[union-attr]
    await APP.db.update_ui_button(bot_id, bkey, icon_custom_emoji_id=None)
    await callback.answer("🗑 Icon cleared.")
    if callback.message:
        await _render_cms_btn_inspector(bot, callback.message.chat.id, callback.message.message_id, bot_id, bkey, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:cms:br:"))
async def cb_cms_br(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    bkey = callback.data.split(":")[3]  # type: ignore[union-attr]
    await APP.db.reset_ui_button(bot_id, bkey)
    await callback.answer("♻️ Button reset!")
    if callback.message:
        await _render_cms_btn_inspector(bot, callback.message.chat.id, callback.message.message_id, bot_id, bkey, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:cms:bl:"))
async def cb_cms_bl(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await callback.answer()
    bkey = callback.data.split(":")[3]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.cms_edit_btn_label)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:cms:bv:{bkey}")]])
    if callback.message:
        sent = await safe_edit(callback.message, "✏️ Send the new button label text (max 64 chars).", reply_markup=kb)
        await state.update_data(cms_bkey=bkey, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.cms_edit_btn_label), F.chat.type == ChatType.PRIVATE)
async def fsm_cms_bl(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    txt = (message.text or "").strip()[:64]
    await safe_delete_message(message)
    data = await state.get_data()
    bkey = data["cms_bkey"]
    prompt_msg_id = data.get("prompt_msg_id")
    if not txt:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:cms:bv:{bkey}")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Send non-empty text for the button label.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await APP.db.update_ui_button(bot_id, bkey, text=txt)
    await state.clear()
    await _render_cms_btn_inspector(bot, message.chat.id, prompt_msg_id, bot_id, bkey)


@admin_router.callback_query(F.data.startswith("a:cms:bi:"))
async def cb_cms_bi(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await callback.answer()
    bkey = callback.data.split(":")[3]  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.cms_edit_btn_icon)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:cms:bv:{bkey}")]])
    if callback.message:
        sent = await safe_edit(callback.message, "✨ Send any Telegram Premium Emoji OR paste its numeric <code>custom_emoji_id</code>.", reply_markup=kb)
        await state.update_data(cms_bkey=bkey, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.cms_edit_btn_icon), F.chat.type == ChatType.PRIVATE)
async def fsm_cms_bi(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    cid = extract_custom_emoji_id(message)
    if not cid and message.text and message.text.strip().isdigit():
        cid = message.text.strip()
    await safe_delete_message(message)
    data = await state.get_data()
    bkey = data["cms_bkey"]
    prompt_msg_id = data.get("prompt_msg_id")
    if not cid:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"a:cms:bv:{bkey}")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ No Premium Custom Emoji detected. Send a Premium Emoji or numeric ID.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await APP.db.update_ui_button(bot_id, bkey, icon_custom_emoji_id=cid)
    await state.clear()
    await _render_cms_btn_inspector(bot, message.chat.id, prompt_msg_id, bot_id, bkey)


@admin_router.callback_query(F.data == "a:cms:theme")
async def cb_cms_theme(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("📤 Export Theme JSON", callback_data="a:cms:theme_exp", style="primary"),
                make_inline_button("📥 Import Theme JSON", callback_data="a:cms:theme_imp", style="success"),
            ],
            [APP.db.ui_btn(bot_id, "back", callback_data="a:cms:home")],
        ]
    )
    if callback.message:
        await safe_edit(callback.message, "🎨 <b>Button Theme Export / Import</b>\n\nCopy your Premium Emoji &amp; Color theme across any bot in one tap!", reply_markup=kb)


@admin_router.callback_query(F.data == "a:cms:theme_exp")
async def cb_cms_theme_exp(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await callback.answer("📤 Exporting theme...")
    raw = APP.db.export_button_theme_json(bot_id)
    if callback.message:
        tmp = os.path.join(tempfile.gettempdir(), f"theme_{bot_id}.json")
        try:
            with open(tmp, "w", encoding="utf-8") as fh:
                fh.write(raw)
            await bot.send_document(callback.message.chat.id, FSInputFile(tmp, filename=f"button_theme_{bot_id}.json"), caption="🎨 Button Theme JSON")
        finally:
            if os.path.exists(tmp):
                try:
                    os.remove(tmp)
                except OSError:
                    pass


@admin_router.callback_query(F.data == "a:cms:theme_imp")
async def cb_cms_theme_imp(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_cms_owner_cb(callback):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.cms_theme_import)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:cms:theme")]])
    if callback.message:
        sent = await safe_edit(callback.message, "📥 Paste the exported Button Theme JSON text (or upload the `.json` file).", reply_markup=kb)
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.cms_theme_import), F.chat.type == ChatType.PRIVATE)
async def fsm_cms_theme_imp(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    raw = (message.text or "").strip()
    if not raw and message.document:
        tmp = os.path.join(tempfile.gettempdir(), f"imp_theme_{bot_id}.json")
        try:
            fi = await bot.get_file(message.document.file_id)
            if fi.file_path:
                await bot.download_file(fi.file_path, destination=tmp)
                with open(tmp, "r", encoding="utf-8") as fh:
                    raw = fh.read()
        finally:
            if os.path.exists(tmp):
                try:
                    os.remove(tmp)
                except OSError:
                    pass
    await safe_delete_message(message)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:cms:theme")]])
    try:
        cnt = await APP.db.import_button_theme_json(bot_id, raw)
        await state.clear()
        await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Imported theme! Updated <b>{cnt}</b> buttons.", reply_markup=kb)
    except Exception as exc:
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"❌ Invalid JSON: <code>{html_lib.escape(str(exc)[:100])}</code>", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)


# -------------------- FORCE SUBSCRIBE MANAGER --------------------


async def _render_fsub_menu(bot_id: int, msg: Message) -> None:
    rec = APP.db.get_bot_cached(bot_id) or {}
    enabled = bool(int(rec.get("fsub_enabled", 0)))
    try:
        chs = json.loads(rec.get("fsub_channels_json") or "[]")
    except Exception:
        chs = []
    rows: List[List[InlineKeyboardButton]] = [
        [
            make_inline_button(f"Force Sub: {'ON 🟢' if enabled else 'OFF 🔴'}", callback_data="a:fsub:tog", style="success" if enabled else "danger"),
            make_inline_button("➕ Add Channel", callback_data="a:fsub:add", style="primary"),
        ]
    ]
    for idx, ch in enumerate(chs):
        rows.append([make_inline_button(f"🗑 Remove {str(ch.get('title', ch.get('chat_id')))[:26]}", callback_data=f"a:fsub:del:{idx}", style="danger")])
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:home")])
    txt = f"🔒 <b>Force Subscribe Manager</b>\n\nStatus: <b>{'ON 🟢' if enabled else 'OFF 🔴'}</b> | Channels: <b>{len(chs)}</b>"
    await safe_edit(msg, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@admin_router.callback_query(F.data == "a:fsub:menu")
async def cb_fsub_menu(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    if callback.message:
        await _render_fsub_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:fsub:tog")
async def cb_fsub_tog(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    rec = APP.db.get_bot_cached(bot_id) or {}
    nv = 0 if int(rec.get("fsub_enabled", 0)) else 1
    await APP.db.update_bot_fields(bot_id, fsub_enabled=nv)
    await callback.answer(f"Force Subscribe {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_fsub_menu(bot_id, callback.message)


@admin_router.callback_query(F.data.startswith("a:fsub:del:"))
async def cb_fsub_del(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    idx = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    rec = APP.db.get_bot_cached(bot_id) or {}
    chs = json.loads(rec.get("fsub_channels_json") or "[]")
    if 0 <= idx < len(chs):
        chs.pop(idx)
        await APP.db.update_bot_fields(bot_id, fsub_channels_json=json.dumps(chs, ensure_ascii=False))
    await callback.answer("🗑 Removed.")
    if callback.message:
        await _render_fsub_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:fsub:add")
async def cb_fsub_add(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.fsub_add_channel)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:fsub:menu")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "➕ <b>Add Force Subscribe Channel</b>\n\nForward a post from the channel OR send its <code>@username</code> / <code>-100...</code> ID.\n<i>Bot must be an Admin in that channel.</i>",
            reply_markup=kb,
        )
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.fsub_add_channel), F.chat.type == ChatType.PRIVATE)
async def fsm_fsub_add(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    target, err = extract_channel_target_from_message(message)
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    cancel_kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:fsub:menu")]])
    if err or target is None:
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"❌ {html_lib.escape(err or 'Invalid input')}", reply_markup=cancel_kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    try:
        chat = await bot.get_chat(target)
        inv_link = f"https://t.me/{chat.username}" if chat.username else (chat.invite_link or (await bot.export_chat_invite_link(chat.id)))
    except Exception:
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Cannot access channel. Make sure the bot is Admin with Invite permission.", reply_markup=cancel_kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    rec = APP.db.get_bot_cached(bot_id) or {}
    chs = json.loads(rec.get("fsub_channels_json") or "[]")
    if not any(int(c.get("chat_id", 0)) == chat.id for c in chs):
        chs.append({"chat_id": chat.id, "title": chat.title or str(chat.id), "invite_link": inv_link})
        await APP.db.update_bot_fields(bot_id, fsub_channels_json=json.dumps(chs, ensure_ascii=False))
    await state.clear()
    sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Added <b>{html_lib.escape(chat.title or str(chat.id))}</b> to Force Subscribe!", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:fsub:menu")]]))
    if sent:
        pass


# -------------------- USERS, BAN & 2-WAY SUPPORT REPLY --------------------


@admin_router.callback_query(F.data == "a:users:menu")
async def cb_users_menu(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.set_state(BotAdminFlow.user_search)
    await callback.answer()
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:home")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "👥 <b>User Inspector &amp; Ban Manager</b>\n\nSend a numeric <b>User ID</b> or <code>@username</code> to inspect, reply, or ban/unban.",
            reply_markup=kb,
        )
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


async def _render_user_inspector(bot: Bot, chat_id: int, msg_id: Optional[int], bot_id: int, urec: Dict[str, Any], replace_msg: Optional[Message] = None) -> Optional[Message]:
    uid = int(urec["user_id"])
    banned = bool(int(urec.get("is_banned", 0)))
    reach = bool(int(urec.get("is_reachable", 1)))
    txt = (
        f"👤 <b>User Inspector</b>\n\n"
        f"<blockquote>"
        f"Name: <b>{html_lib.escape(urec.get('first_name', 'User'))}</b>\n"
        f"Username: <b>{html_lib.escape('@' + urec['username'] if urec.get('username') else 'None')}</b>\n"
        f"User ID: <code>{uid}</code>\n"
        f"Source: <b>{html_lib.escape(urec.get('source', 'start'))}</b>\n"
        f"Status: <b>{'🚫 Banned' if banned else '✅ Active'}</b> | Reachable: <b>{'🟢 Yes' if reach else '🔴 Blocked'}</b>\n"
        f"Joined: <code>{urec.get('joined_at', '')}</code>\n"
        f"Last Seen: <code>{urec.get('last_seen', '')}</code>"
        f"</blockquote>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("↩️ Reply / DM User", callback_data=f"a:sup:reply:{uid}", style="primary"),
                make_inline_button("✅ Unban User" if banned else "🚫 Ban User", callback_data=f"a:u:{'unban' if banned else 'ban'}:{uid}", style="success" if banned else "danger"),
            ],
            [APP.db.ui_btn(bot_id, "back", callback_data="a:home")],
        ]
    )
    if replace_msg is not None:
        return await safe_edit(replace_msg, txt, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, txt, reply_markup=kb)


@admin_router.message(StateFilter(BotAdminFlow.user_search), F.chat.type == ChatType.PRIVATE)
async def fsm_user_search(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    q = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    urec = await APP.db.search_user(bot_id, q)
    if not urec:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:home")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"❌ No user found for <code>{html_lib.escape(q)}</code>. Try another ID or @username.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await state.clear()
    await _render_user_inspector(bot, message.chat.id, prompt_msg_id, bot_id, urec)


@admin_router.callback_query(F.data.startswith("a:u:"))
async def cb_user_ban_toggle(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    parts = callback.data.split(":")  # type: ignore[union-attr]
    action, uid = parts[2], int(parts[3])
    await APP.db.set_user_banned(bot_id, uid, banned=(action == "ban"))
    await callback.answer("🚫 User banned." if action == "ban" else "✅ User unbanned.")
    urec = await APP.db.get_user(bot_id, uid)
    if urec and callback.message:
        await _render_user_inspector(bot, callback.message.chat.id, callback.message.message_id, bot_id, urec, replace_msg=callback.message)


@admin_router.callback_query(F.data.startswith("a:sup:reply:"))
async def cb_support_reply(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    uid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    await state.set_state(BotAdminFlow.support_reply)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:home")]])
    if callback.message:
        sent = await callback.message.answer(f"↩️ <b>Reply to User <code>{uid}</code></b>\n\nSend any text or media message to deliver.", reply_markup=kb)
        await state.update_data(reply_uid=uid, prompt_msg_id=sent.message_id)


@admin_router.message(StateFilter(BotAdminFlow.support_reply), F.chat.type == ChatType.PRIVATE)
async def fsm_support_reply(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    data = await state.get_data()
    uid = int(data["reply_uid"])
    prompt_msg_id = data.get("prompt_msg_id")
    await state.clear()
    try:
        await bot.copy_message(chat_id=uid, from_chat_id=message.chat.id, message_id=message.message_id)
        res = f"✅ Reply delivered to <code>{uid}</code>!"
    except Exception:
        res = f"❌ Could not deliver reply to <code>{uid}</code> (user may have blocked the bot)."
    await safe_delete_message(message)
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, res, reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:home")]]))


# -------------------- ANTI-SPAM, SUPPORT RELAY, LEAVE-LOOP GUARD & CO-ADMINS --------------------


async def _render_security_menu(bot_id: int, msg: Message) -> None:
    rec = APP.db.get_bot_cached(bot_id) or {}
    as_on = bool(int(rec.get("anti_spam_enabled", 0)))
    as_cd = int(rec.get("anti_spam_cooldown_sec", 2))
    sup_on = bool(int(rec.get("support_relay_enabled", 0)))
    ll_cd = int(rec.get("leave_cooldown_sec", 21600))
    coadmins = sorted(APP.db.get_coadmins_cached(bot_id))

    txt = (
        "🛡 <b>Anti-Spam, Support Relay &amp; Co-Admins</b>\n\n"
        "<blockquote>"
        f"• Anti-Spam Shield: <b>{'ON 🟢' if as_on else 'OFF 🔴'}</b> ({as_cd}s cooldown)\n"
        f"• 2-Way Support Relay: <b>{'ON 🟢' if sup_on else 'OFF 🔴'}</b>\n"
        f"• Leave-Loop Guard Cooldown: <b>{ll_cd // 3600}h ({ll_cd}s)</b>\n"
        f"• Co-Admins ({len(coadmins)}): <code>{', '.join(str(x) for x in coadmins) if coadmins else 'None'}</code>"
        "</blockquote>"
    )
    rows: List[List[InlineKeyboardButton]] = [
        [
            make_inline_button(f"🛡 Anti-Spam: {'ON 🟢' if as_on else 'OFF 🔴'}", callback_data="a:sec:as_tog", style="success" if as_on else "danger"),
            make_inline_button(f"⏱ Cooldown ({as_cd}s)", callback_data="a:sec:as_cd"),
        ],
        [
            make_inline_button(f"💬 Support Relay: {'ON 🟢' if sup_on else 'OFF 🔴'}", callback_data="a:sec:sup_tog", style="success" if sup_on else "danger"),
            make_inline_button(f"🛡 Leave-Loop ({ll_cd // 3600}h)", callback_data="a:sec:ll_cd"),
        ],
        [make_inline_button("➕ Add Co-Admin", callback_data="a:sec:ca_add", style="primary")],
    ]
    for ca in coadmins[:8]:
        rows.append([make_inline_button(f"🗑 Remove Co-Admin {ca}", callback_data=f"a:sec:ca_del:{ca}", style="danger")])
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:home")])
    await safe_edit(msg, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@admin_router.callback_query(F.data == "a:sec:menu")
async def cb_sec_menu(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    if callback.message:
        await _render_security_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:sec:as_tog")
async def cb_sec_as_tog(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    rec = APP.db.get_bot_cached(bot_id) or {}
    nv = 0 if int(rec.get("anti_spam_enabled", 0)) else 1
    await APP.db.update_bot_fields(bot_id, anti_spam_enabled=nv)
    await callback.answer(f"Anti-Spam {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_security_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:sec:sup_tog")
async def cb_sec_sup_tog(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    rec = APP.db.get_bot_cached(bot_id) or {}
    nv = 0 if int(rec.get("support_relay_enabled", 0)) else 1
    await APP.db.update_bot_fields(bot_id, support_relay_enabled=nv)
    await callback.answer(f"2-Way Support Relay {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_security_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:sec:as_cd")
async def cb_sec_as_cd(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.antispam_cooldown)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sec:menu")]])
    if callback.message:
        sent = await safe_edit(callback.message, "⏱ Send Anti-Spam cooldown in seconds (<code>1</code> to <code>60</code>).", reply_markup=kb)
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.antispam_cooldown), F.chat.type == ChatType.PRIVATE)
async def fsm_sec_as_cd(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if not raw.isdigit() or not (1 <= int(raw) <= 60):
        return
    await APP.db.update_bot_fields(bot_id, anti_spam_cooldown_sec=int(raw))
    await state.clear()
    sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Anti-Spam cooldown set to <b>{raw}s</b>.", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:sec:menu")]]))
    if sent:
        pass


@admin_router.callback_query(F.data == "a:sec:ll_cd")
async def cb_sec_ll_cd(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.leave_cooldown)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sec:menu")]])
    if callback.message:
        sent = await safe_edit(callback.message, "🛡 Send Leave-Loop Guard cooldown in <b>hours</b> (<code>0</code> to <code>168</code>, default <code>6</code>).", reply_markup=kb)
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.leave_cooldown), F.chat.type == ChatType.PRIVATE)
async def fsm_sec_ll_cd(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if not raw.isdigit() or not (0 <= int(raw) <= 168):
        return
    await APP.db.update_bot_fields(bot_id, leave_cooldown_sec=int(raw) * 3600)
    await state.clear()
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Leave-Loop Guard set to <b>{raw} hours</b>.", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:sec:menu")]]))


@admin_router.callback_query(F.data == "a:sec:ca_add")
async def cb_sec_ca_add(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.coadmin_add)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sec:menu")]])
    if callback.message:
        sent = await safe_edit(callback.message, "➕ Send the numeric <b>Telegram User ID</b> to add as Co-Admin.", reply_markup=kb)
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.coadmin_add), F.chat.type == ChatType.PRIVATE)
async def fsm_sec_ca_add(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if not raw.isdigit() or int(raw) <= 0:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sec:menu")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Send a valid positive numeric User ID.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await APP.db.add_coadmin(bot_id, int(raw), added_by=message.from_user.id if message.from_user else 0)
    await state.clear()
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Added Co-Admin <code>{raw}</code>!", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:sec:menu")]]))


@admin_router.callback_query(F.data.startswith("a:sec:ca_del:"))
async def cb_sec_ca_del(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    uid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    await APP.db.remove_coadmin(bot_id, uid)
    await callback.answer("🗑 Co-Admin removed.")
    if callback.message:
        await _render_security_menu(bot_id, callback.message)


# -------------------- DEAD CLEANER --------------------


@admin_router.callback_query(F.data == "a:cleaner")
async def cb_cleaner_menu(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button("🧹 Clean Dead Channels", callback_data="a:cln:ch", style="primary")],
            [make_inline_button("🧹 Prune Blocked / Dead Users", callback_data="a:cln:usr", style="danger")],
            [APP.db.ui_btn(bot_id, "back", callback_data="a:home")],
        ]
    )
    if callback.message:
        await safe_edit(callback.message, "🧹 <b>Dead Users &amp; Dead Channels Cleaner</b>\n\nKeep broadcasts lightning fast by removing dead channels and blocked users.", reply_markup=kb)


@admin_router.callback_query(F.data == "a:cln:ch")
async def cb_clean_channels(callback: CallbackQuery, bot: Bot, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer("🧹 Probing channels...")
    chs = APP.db.list_bot_channels_cached(bot_id)
    removed = 0
    for c in chs:
        try:
            mem = await bot.get_chat_member(int(c["chat_id"]), bot.id)
            if mem.status not in (ChatMemberStatus.ADMINISTRATOR, ChatMemberStatus.CREATOR):
                await APP.db.delete_channel(bot_id, int(c["chat_id"]))
                removed += 1
        except Exception:
            await APP.db.delete_channel(bot_id, int(c["chat_id"]))
            removed += 1
    if callback.message:
        await safe_edit(
            callback.message,
            f"✅ <b>Channel Probe Complete</b>\nRemoved <b>{removed}</b> dead/revoked channels.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:cleaner")]]),
        )


@admin_router.callback_query(F.data == "a:cln:usr")
async def cb_clean_users(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    pruned = await APP.db.prune_unreachable_users(bot_id)
    await callback.answer(f"🧹 Pruned {pruned} unreachable users!")
    if callback.message:
        await safe_edit(
            callback.message,
            f"✅ <b>Dead Users Pruned</b>\nRemoved <b>{pruned:,}</b> unreachable/blocked users from this bot.",
            reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:cleaner")]]),
        )


# -------------------- MAINTENANCE, BRAND & LOG CHANNEL --------------------


async def _render_sys_menu(bot_id: int, msg: Message) -> None:
    rec = APP.db.get_bot_cached(bot_id) or {}
    m_on = bool(int(rec.get("maintenance_mode", 0)))
    log_ch = rec.get("log_channel_id") or "Not Set"
    brand = rec.get("brand_name") or "AutoDM Pro"
    txt = (
        "🛠 <b>Maintenance, Brand &amp; Log Channel</b>\n\n"
        "<blockquote>"
        f"• Maintenance Mode: <b>{'ON 🔴' if m_on else 'OFF 🟢'}</b>\n"
        f"• Brand Name: <b>{html_lib.escape(brand)}</b>\n"
        f"• Live Log Channel: <code>{html_lib.escape(str(log_ch))}</code>"
        "</blockquote>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button(f"🛠 Maintenance: {'ON 🔴' if m_on else 'OFF 🟢'}", callback_data="a:sys:m_tog", style="danger" if m_on else "success"),
                make_inline_button("✏️ Edit Maint. Notice", callback_data="a:sys:m_txt", style="primary"),
            ],
            [
                make_inline_button("📢 Set Log Channel", callback_data="a:sys:log_set", style="primary"),
                make_inline_button("🗑 Clear Log Ch.", callback_data="a:sys:log_clr", style="danger"),
            ],
            [make_inline_button("🏷 Edit Brand Name", callback_data="a:sys:brand", style="primary")],
            [APP.db.ui_btn(bot_id, "back", callback_data="a:home")],
        ]
    )
    await safe_edit(msg, txt, reply_markup=kb)


@admin_router.callback_query(F.data == "a:sys:menu")
async def cb_sys_menu(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await state.clear()
    await callback.answer()
    if callback.message:
        await _render_sys_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:sys:m_tog")
async def cb_sys_mtog(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    rec = APP.db.get_bot_cached(bot_id) or {}
    nv = 0 if int(rec.get("maintenance_mode", 0)) else 1
    await APP.db.update_bot_fields(bot_id, maintenance_mode=nv)
    await callback.answer(f"Maintenance {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_sys_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:sys:log_clr")
async def cb_sys_log_clr(callback: CallbackQuery, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await APP.db.update_bot_fields(bot_id, log_channel_id="")
    await callback.answer("🗑 Log channel cleared.")
    if callback.message:
        await _render_sys_menu(bot_id, callback.message)


@admin_router.callback_query(F.data == "a:sys:m_txt")
async def cb_sys_mtxt(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.maint_text_edit)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sys:menu")]])
    if callback.message:
        sent = await safe_edit(callback.message, "✏️ Send the custom Maintenance Mode notice (HTML &amp; Premium Emojis supported).", reply_markup=kb)
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.maint_text_edit), F.chat.type == ChatType.PRIVATE)
async def fsm_sys_mtxt(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    html_txt = extract_rich_html(message)
    await safe_delete_message(message)
    if not html_txt:
        return
    data = await state.get_data()
    await APP.db.update_bot_fields(bot_id, maintenance_text=html_txt)
    await state.clear()
    await safe_edit_by_id(bot, message.chat.id, data.get("prompt_msg_id"), "✅ Maintenance notice updated!", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:sys:menu")]]))


@admin_router.callback_query(F.data == "a:sys:log_set")
async def cb_sys_log_set(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.log_channel_input)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sys:menu")]])
    if callback.message:
        sent = await safe_edit(callback.message, "📢 Forward a post from your Log Channel OR send its <code>-100...</code> ID / <code>@username</code>.", reply_markup=kb)
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.log_channel_input), F.chat.type == ChatType.PRIVATE)
async def fsm_sys_log_set(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    target, err = extract_channel_target_from_message(message)
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if err or target is None:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sys:menu")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"❌ {html_lib.escape(err or 'Invalid channel')}", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await APP.db.update_bot_fields(bot_id, log_channel_id=str(target))
    await state.clear()
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Log Channel set to <code>{html_lib.escape(str(target))}</code>!", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:sys:menu")]]))


@admin_router.callback_query(F.data == "a:sys:brand")
async def cb_sys_brand(callback: CallbackQuery, state: FSMContext, bot_id: int, is_bot_admin: bool) -> None:
    if not await _require_admin_cb(callback, is_bot_admin):
        return
    await callback.answer()
    await state.set_state(BotAdminFlow.brand_name_edit)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sys:menu")]])
    if callback.message:
        sent = await safe_edit(callback.message, "🏷 Send the new Brand Name for this bot (max 48 chars).", reply_markup=kb)
        await state.update_data(prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@admin_router.message(StateFilter(BotAdminFlow.brand_name_edit), F.chat.type == ChatType.PRIVATE)
async def fsm_sys_brand(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    txt = (message.text or "").strip()[:48]
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    if not txt:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="a:sys:menu")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Brand name cannot be empty.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    await APP.db.update_bot_fields(bot_id, brand_name=txt)
    await state.clear()
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, f"✅ Brand Name updated to <b>{html_lib.escape(txt)}</b>!", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="a:sys:menu")]]))


# ==============================================================================
# SECTION 12: MASTER OWNER ROUTER (APPROVALS, BOT MANAGER, GLOBAL BROADCAST, BACKUP)
# ==============================================================================

owner_router = Router(name="owner_router")


async def _require_owner_cb(callback: CallbackQuery) -> bool:
    if callback.from_user.id != APP.config.owner_id:
        await callback.answer("⛔ Master Owner only.", show_alert=True)
        return False
    return True


# -------------------- PENDING CLONE APPROVALS --------------------


@owner_router.callback_query(F.data.startswith("o:req:list:"))
async def cb_owner_req_list(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    page = max(0, int(callback.data.split(":")[3]))  # type: ignore[union-attr]
    reqs = await APP.db.list_pending_clone_requests()
    per_page = 5
    total_pages = max(1, (len(reqs) + per_page - 1) // per_page)
    page = min(page, total_pages - 1)
    chunk = reqs[page * per_page : (page + 1) * per_page]

    rows: List[List[InlineKeyboardButton]] = []
    if not reqs:
        txt = "🔔 <b>Pending Clone Approvals</b>\n\n<i>No pending requests right now.</i>"
    else:
        lines = [f"🔔 <b>Pending Clone Approvals ({len(reqs)})</b>\n"]
        for r in chunk:
            lines.append(
                f"• <b>#{r['request_id']}</b> — @{html_lib.escape(r['bot_username'])} "
                f"(by {html_lib.escape(r['requester_name'])}, Admin: <code>{r['requested_admin_id']}</code>)"
            )
            rows.append([
                make_inline_button(f"✅ #{r['request_id']} @{r['bot_username'][:16]}", callback_data=f"o:req_approve:{r['request_id']}", style="success"),
                make_inline_button("❌ Decline", callback_data=f"o:req_decline:{r['request_id']}", style="danger"),
                make_inline_button("💬 Msg", callback_data=f"o:req_msg:{r['request_id']}", style="primary"),
            ])
        txt = "\n".join(lines)
    nav: List[InlineKeyboardButton] = []
    if page > 0:
        nav.append(make_inline_button("◀️ Prev", callback_data=f"o:req:list:{page - 1}"))
    if page + 1 < total_pages:
        nav.append(make_inline_button("Next ▶️", callback_data=f"o:req:list:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:home")])
    if callback.message:
        await safe_edit(callback.message, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@owner_router.callback_query(F.data.startswith("o:req_approve:"))
async def cb_owner_req_approve(callback: CallbackQuery, bot: Bot, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    req_id = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    req = await APP.db.get_clone_request(req_id)
    if not req or req["status"] != "pending":
        await callback.answer("⚠️ Request already processed or not found.", show_alert=True)
        return

    clone_bid = int(req["bot_id"])
    await APP.db.resolve_clone_request(req_id, "approved")
    await APP.db.upsert_bot(
        bot_id=clone_bid,
        username=req["bot_username"],
        first_name=req["bot_first_name"],
        encrypted_token=req["encrypted_token"],
        owner_user_id=int(req["requester_id"]),
        admin_id=int(req["requested_admin_id"]),
        is_master=0,
        status="running",
    )
    ok, msg_status = await APP.bot_manager.start_bot(clone_bid)
    await callback.answer("✅ Approved & Launched!" if ok else f"⚠️ Approved, start error: {msg_status}", show_alert=not ok)

    if callback.message:
        kb = InlineKeyboardMarkup(
            inline_keyboard=[
                [make_inline_button("🤖 Open in Bot Manager", callback_data=f"o:bm:view:{clone_bid}", style="primary")],
                [make_inline_button("🔔 Pending Approvals", callback_data="o:req:list:0")],
            ]
        )
        await safe_edit(
            callback.message,
            f"✅ <b>APPROVED &amp; LAUNCHED — Request #{req_id}</b>\n\n"
            f"<blockquote>"
            f"Bot: <b>{html_lib.escape(req['bot_first_name'])}</b> (@{html_lib.escape(req['bot_username'])})\n"
            f"Admin ID: <code>{req['requested_admin_id']}</code>\n"
            f"Runtime: <b>{html_lib.escape(msg_status)}</b>"
            f"</blockquote>",
            reply_markup=kb,
        )

    # Notify Requester & Assigned Admin
    congrats = safe_format_template(
        APP.db.get_screen_cached(bot_id, "clone_approved_user")["html_text"],
        clone_first_name=html_lib.escape(req["bot_first_name"]),
        clone_username=html_lib.escape(req["bot_username"]),
        admin_id=str(req["requested_admin_id"]),
    )
    notify_ids = {int(req["requester_id"]), int(req["requested_admin_id"])}
    for uid in notify_ids:
        try:
            await bot.send_message(uid, congrats, parse_mode=ParseMode.HTML, disable_web_page_preview=True)
        except Exception:
            pass


@owner_router.callback_query(F.data.startswith("o:req_decline:"))
async def cb_owner_req_decline(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    req_id = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    req = await APP.db.get_clone_request(req_id)
    if not req or req["status"] != "pending":
        await callback.answer("⚠️ Request already processed.", show_alert=True)
        return
    await callback.answer()
    await state.set_state(OwnerFlow.decline_reason)
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button("⏭ Skip Reason & Decline", callback_data=f"o:req_dec_now:{req_id}", style="danger")],
            [APP.db.ui_btn(bot_id, "cancel", callback_data="o:req:list:0")],
        ]
    )
    if callback.message:
        sent = await safe_edit(
            callback.message,
            f"❌ <b>Decline Request #{req_id} (@{html_lib.escape(req['bot_username'])})</b>\n\n"
            f"Send an optional 1-line decline reason, or tap <b>Skip Reason &amp; Decline</b>.",
            reply_markup=kb,
        )
        await state.update_data(dec_req_id=req_id, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


async def _finalize_decline(bot: Bot, chat_id: int, prompt_msg_id: Optional[int], req_id: int, reason: str) -> None:
    req = await APP.db.get_clone_request(req_id)
    if not req or req["status"] != "pending":
        return
    await APP.db.resolve_clone_request(req_id, "declined", decline_reason=reason)
    reason_line = f"\nReason: <i>{html_lib.escape(reason)}</i>" if reason else ""
    kb = InlineKeyboardMarkup(inline_keyboard=[[make_inline_button("🔔 Pending Approvals", callback_data="o:req:list:0")]])
    await safe_edit_by_id(
        bot, chat_id, prompt_msg_id,
        f"❌ <b>DECLINED — Request #{req_id}</b> (@{html_lib.escape(req['bot_username'])}){reason_line}",
        reply_markup=kb,
    )
    try:
        dec_txt = safe_format_template(
            APP.db.get_screen_cached(APP.db.master_bot_id or 0, "clone_declined_user")["html_text"],
            request_id=str(req_id),
            clone_username=html_lib.escape(req["bot_username"]),
            reason_line=reason_line,
        )
        await bot.send_message(int(req["requester_id"]), dec_txt, parse_mode=ParseMode.HTML)
    except Exception:
        pass


@owner_router.callback_query(F.data.startswith("o:req_dec_now:"))
async def cb_owner_req_dec_now(callback: CallbackQuery, state: FSMContext, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    req_id = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    await state.clear()
    await callback.answer("❌ Declined.")
    if callback.message:
        await _finalize_decline(bot, callback.message.chat.id, callback.message.message_id, req_id, "")


@owner_router.message(StateFilter(OwnerFlow.decline_reason), F.chat.type == ChatType.PRIVATE)
async def fsm_owner_dec_reason(message: Message, state: FSMContext, bot: Bot) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    reason = (message.text or "").strip()[:300]
    await safe_delete_message(message)
    data = await state.get_data()
    req_id = int(data["dec_req_id"])
    prompt_msg_id = data.get("prompt_msg_id")
    await state.clear()
    await _finalize_decline(bot, message.chat.id, prompt_msg_id, req_id, reason)


@owner_router.callback_query(F.data.startswith("o:req_msg:"))
async def cb_owner_req_msg(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    req_id = int(callback.data.split(":")[2])  # type: ignore[union-attr]
    req = await APP.db.get_clone_request(req_id)
    if not req:
        await callback.answer("❌ Request not found.", show_alert=True)
        return
    await callback.answer()
    await state.set_state(OwnerFlow.message_requester)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="o:req:list:0")]])
    if callback.message:
        # Send separate prompt so the original Approval Card stays intact & actionable!
        sent = await callback.message.answer(
            f"💬 <b>Message Requester</b> (Request #{req_id} — <code>{req['requester_id']}</code>)\n\n"
            f"Send any text or media message to deliver to the user. Your approval card above stays active!",
            reply_markup=kb,
        )
        await state.update_data(msg_req_id=req_id, msg_uid=int(req["requester_id"]), prompt_msg_id=sent.message_id)


@owner_router.message(StateFilter(OwnerFlow.message_requester), F.chat.type == ChatType.PRIVATE)
async def fsm_owner_msg_requester(message: Message, state: FSMContext, bot: Bot) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    data = await state.get_data()
    req_id = int(data["msg_req_id"])
    uid = int(data["msg_uid"])
    prompt_msg_id = data.get("prompt_msg_id")
    await state.clear()
    try:
        await bot.send_message(
            uid,
            f"📩 <b>Message from Platform Owner (Regarding Clone Request #{req_id}):</b>",
            parse_mode=ParseMode.HTML,
        )
        await bot.copy_message(chat_id=uid, from_chat_id=message.chat.id, message_id=message.message_id)
        status_txt = f"✅ Message sent to requester <code>{uid}</code> (Request #{req_id})."
    except Exception:
        status_txt = f"❌ Could not deliver message to <code>{uid}</code>."
    await safe_delete_message(message)
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, status_txt)


# -------------------- BOT MANAGER (FLEET CONTROL) --------------------


async def _render_bm_list(bot_id: int, page: int, msg: Message) -> None:
    summary = await APP.db.get_fleet_summary()
    bots = APP.db.get_all_bots_cached()
    per_page = 6
    total_pages = max(1, (len(bots) + per_page - 1) // per_page)
    page = max(0, min(page, total_pages - 1))
    chunk = bots[page * per_page : (page + 1) * per_page]

    txt = (
        "🤖 <b>Bot Manager — Fleet Control</b>\n\n"
        "<blockquote>"
        f"🤖 Total Bots: <b>{summary['total_bots']}</b> (🟢 Running: <b>{summary['running_bots']}</b> | 🔴 Stopped/Err: <b>{summary['stopped_bots']}</b>)\n"
        f"👥 Total Network Users: <b>{summary['total_network_users']:,}</b>\n"
        f"📨 Network DMs Today: <b>{summary['dms_today']:,}</b>"
        "</blockquote>\n\n"
        "<i>Select any bot below to inspect, start/stop, change Admin ID, or broadcast.</i>"
    )
    rows: List[List[InlineKeyboardButton]] = []
    for b in chunk:
        bid = int(b["bot_id"])
        ucnt = summary["per_bot_users"].get(bid, 0)
        is_run = b.get("status") == "running" and APP.bot_manager.get_bot(bid) is not None
        badge = "🟢" if is_run else "🔴"
        master_tag = " [MASTER]" if int(b.get("is_master", 0)) else ""
        rows.append([
            make_inline_button(
                f"{badge} @{b['username']}{master_tag} • {ucnt:,} users",
                callback_data=f"o:bm:view:{bid}",
                style="success" if is_run else "danger",
            )
        ])
    nav: List[InlineKeyboardButton] = []
    if page > 0:
        nav.append(make_inline_button("◀️ Prev", callback_data=f"o:bm:list:{page - 1}"))
    if page + 1 < total_pages:
        nav.append(make_inline_button("Next ▶️", callback_data=f"o:bm:list:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="a:home")])
    await safe_edit(msg, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


async def _render_bm_inspector(bot: Bot, chat_id: int, msg_id: Optional[int], target_bid: int, replace_msg: Optional[Message] = None) -> Optional[Message]:
    rec = APP.db.get_bot_cached(target_bid)
    if not rec:
        return await safe_edit_by_id(bot, chat_id, msg_id, "❌ Bot not found.", reply_markup=InlineKeyboardMarkup(inline_keyboard=[[make_inline_button("◀️ Back", callback_data="o:bm:list:0")]]))
    s = await APP.db.get_bot_analytics(target_bid)
    is_run = rec.get("status") == "running" and APP.bot_manager.get_bot(target_bid) is not None
    badge = "🟢 RUNNING" if is_run else f"🔴 {str(rec.get('status', 'stopped')).upper()}"
    uptime = APP.bot_manager.get_uptime(target_bid)
    is_master = int(rec.get("is_master", 0)) == 1

    txt = (
        f"🤖 <b>Bot Inspector — {html_lib.escape(rec['first_name'])} (@{html_lib.escape(rec['username'])})</b>\n\n"
        f"<blockquote>"
        f"Bot ID: <code>{target_bid}</code>\n"
        f"Status: <b>{badge}</b> | Uptime: <b>{uptime}</b>\n"
        f"Owner/Creator ID: <code>{rec['owner_user_id']}</code>\n"
        f"Current Admin ID: <code>{rec['admin_id']}</code>\n"
        f"Real Users: <b>{s['total_users']:,}</b> (Reachable: <b>{s['reachable_users']:,}</b> | 24h Active: <b>{s['active_24h']:,}</b>)\n"
        f"Connected Channels: <b>{s['total_channels']:,}</b>\n"
        f"All-Time DMs Sent: <b>{s['all_time_dms']:,}</b> (Join: {s['join_dms_all']:,} | Leave: {s['leave_dms_all']:,} | Start: {s['start_dms_all']:,})\n"
        f"♾️ Repeat Join DM: <b>{'ON 🟢 (Unlimited)' if int(rec.get('unlimited_join_dm', 0)) else 'OFF 🔴 (Cooldown)'}</b>\n"
        f"💬 Any-Msg → Join Post: <b>{'ON 🟢' if int(rec.get('auto_reply_join_post', 0)) else 'OFF 🔴'}</b>\n"
        f"📣 Unlimited Broadcast: <b>{'ON 🟢' if int(rec.get('unlimited_broadcast', 0)) else 'OFF 🔴 (2/mo)'}</b>\n"
        f"Last Error: <code>{html_lib.escape(rec.get('last_error') or 'None')}</code>"
        f"</blockquote>"
    )
    rows: List[List[InlineKeyboardButton]] = []
    if not is_master:
        rows.append([
            make_inline_button("▶️ Run / Start Bot", callback_data=f"o:bm:start:{target_bid}", style="success"),
            make_inline_button("⏹ Stop / Turn Off Bot", callback_data=f"o:bm:stop:{target_bid}", style="danger"),
        ])
        rows.append([
            make_inline_button("🔄 Restart Bot", callback_data=f"o:bm:restart:{target_bid}", style="primary"),
            make_inline_button("👑 Change Admin ID", callback_data=f"o:bm:chg_admin:{target_bid}", style="primary"),
        ])
    unlim_j = bool(int(rec.get("unlimited_join_dm", 0)))
    auto_rep = bool(int(rec.get("auto_reply_join_post", 0)))
    unlim_bc = bool(int(rec.get("unlimited_broadcast", 0)))
    rows.append([
        make_inline_button(
            f"♾️ Repeat Join DM: {'ON 🟢' if unlim_j else 'OFF 🔴'}",
            callback_data=f"o:bm:tuj:{target_bid}",
            style="success" if unlim_j else "danger",
        ),
        make_inline_button(
            f"💬 Any-Msg→Post: {'ON 🟢' if auto_rep else 'OFF 🔴'}",
            callback_data=f"o:bm:tar:{target_bid}",
            style="success" if auto_rep else "danger",
        ),
    ])
    if not is_master:
        rows.append([
            make_inline_button(
                f"📣 Unlimited Broadcast: {'ON 🟢' if unlim_bc else 'OFF 🔴 (2/mo)'}",
                callback_data=f"o:bm:tub:{target_bid}",
                style="success" if unlim_bc else None,
            )
        ])
    rows.append([
        make_inline_button("📣 Broadcast on This Bot", callback_data=f"o:bm:bc:{target_bid}", style="success"),
        make_inline_button("📥 Export Users CSV", callback_data=f"o:bm:csv:{target_bid}"),
    ])
    rows.append([
        make_inline_button(f"📢 View Channels ({s['total_channels']})", callback_data=f"o:bm:chans:{target_bid}:0"),
        make_inline_button("💬 Message Bot Admin", callback_data=f"o:bm:msg_admin:{target_bid}"),
    ])
    last_row: List[InlineKeyboardButton] = []
    if not is_master:
        last_row.append(make_inline_button("🗑 Delete Bot", callback_data=f"o:bm:del_confirm:{target_bid}", style="danger"))
    last_row.append(make_inline_button("◀️ Back to Bot List", callback_data="o:bm:list:0"))
    rows.append(last_row)

    kb = InlineKeyboardMarkup(inline_keyboard=rows)
    if replace_msg is not None:
        return await safe_edit(replace_msg, txt, reply_markup=kb)
    return await safe_edit_by_id(bot, chat_id, msg_id, txt, reply_markup=kb)


@owner_router.callback_query(F.data.startswith("o:bm:list:"))
async def cb_bm_list(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    page = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if callback.message:
        await _render_bm_list(bot_id, page, callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:view:"))
async def cb_bm_view(callback: CallbackQuery, state: FSMContext, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    await state.clear()
    await callback.answer()
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if callback.message:
        await _render_bm_inspector(bot, callback.message.chat.id, callback.message.message_id, tbid, replace_msg=callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:start:"))
async def cb_bm_start(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    ok, msg = await APP.bot_manager.start_bot(tbid)
    await callback.answer(f"{'▶️ ' if ok else '❌ '}{msg}", show_alert=not ok)
    if callback.message:
        await _render_bm_inspector(bot, callback.message.chat.id, callback.message.message_id, tbid, replace_msg=callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:stop:"))
async def cb_bm_stop(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if tbid == APP.bot_manager.master_bot_id:
        await callback.answer("⚠️ Cannot stop the Master Bot.", show_alert=True)
        return
    await APP.bot_manager.stop_bot(tbid, new_status="stopped")
    await callback.answer("⏹ Bot stopped.")
    if callback.message:
        await _render_bm_inspector(bot, callback.message.chat.id, callback.message.message_id, tbid, replace_msg=callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:restart:"))
async def cb_bm_restart(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    ok, msg = await APP.bot_manager.restart_bot(tbid)
    await callback.answer(f"{'🔄 ' if ok else '❌ '}{msg}", show_alert=not ok)
    if callback.message:
        await _render_bm_inspector(bot, callback.message.chat.id, callback.message.message_id, tbid, replace_msg=callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:tuj:"))
async def cb_bm_tog_unlim_join(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    rec = APP.db.get_bot_cached(tbid)
    if rec:
        nv = 0 if int(rec.get("unlimited_join_dm", 0)) else 1
        await APP.db.update_bot_fields(tbid, unlimited_join_dm=nv)
        await callback.answer(f"♾️ Repeat Join DM {'ON (Unlimited)' if nv else 'OFF (Cooldown)'}")
    if callback.message:
        await _render_bm_inspector(bot, callback.message.chat.id, callback.message.message_id, tbid, replace_msg=callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:tar:"))
async def cb_bm_tog_auto_reply(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    rec = APP.db.get_bot_cached(tbid)
    if rec:
        nv = 0 if int(rec.get("auto_reply_join_post", 0)) else 1
        await APP.db.update_bot_fields(tbid, auto_reply_join_post=nv)
        await callback.answer(f"💬 Any-Msg → Join Post {'ON' if nv else 'OFF'}")
    if callback.message:
        await _render_bm_inspector(bot, callback.message.chat.id, callback.message.message_id, tbid, replace_msg=callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:tub:"))
async def cb_bm_tog_unlim_bc(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    rec = APP.db.get_bot_cached(tbid)
    if rec:
        nv = 0 if int(rec.get("unlimited_broadcast", 0)) else 1
        await APP.db.update_bot_fields(tbid, unlimited_broadcast=nv)
        await callback.answer(f"📣 Unlimited Broadcast {'ON' if nv else 'OFF (2/mo limit)'}")
    if callback.message:
        await _render_bm_inspector(bot, callback.message.chat.id, callback.message.message_id, tbid, replace_msg=callback.message)


@owner_router.callback_query(F.data.startswith("o:bm:chg_admin:"))
async def cb_bm_chg_admin(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    await state.set_state(OwnerFlow.bm_change_admin)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"o:bm:view:{tbid}")]])
    if callback.message:
        sent = await safe_edit(callback.message, f"👑 <b>Change Admin ID for Bot <code>{tbid}</code></b>\n\nSend the new numeric Telegram User ID.", reply_markup=kb)
        await state.update_data(bm_tbid=tbid, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@owner_router.message(StateFilter(OwnerFlow.bm_change_admin), F.chat.type == ChatType.PRIVATE)
async def fsm_bm_chg_admin(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    tbid = int(data["bm_tbid"])
    prompt_msg_id = data.get("prompt_msg_id")
    if not raw.isdigit() or int(raw) <= 0:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"o:bm:view:{tbid}")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Send a valid positive numeric User ID.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return
    new_admin = int(raw)
    await APP.db.update_bot_fields(tbid, admin_id=new_admin)
    rec = APP.db.get_bot_cached(tbid)
    await state.clear()
    # Notify new admin via clone bot or master bot
    notify_bot = APP.bot_manager.get_bot(tbid) or bot
    try:
        uname = rec["username"] if rec else str(tbid)
        await notify_bot.send_message(new_admin, f"👑 You have been assigned as the Admin of <b>@{html_lib.escape(uname)}</b>! Send <code>/admin</code> to manage it.", parse_mode=ParseMode.HTML)
    except Exception:
        pass
    await _render_bm_inspector(bot, message.chat.id, prompt_msg_id, tbid)


@owner_router.callback_query(F.data.startswith("o:bm:bc:"))
async def cb_bm_single_bc(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    await state.set_state(OwnerFlow.bm_single_bc_content)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"o:bm:view:{tbid}")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            f"📣 <b>Broadcast on Bot <code>{tbid}</code></b>\n\nSend the Text, Photo, Video, GIF, or Document you want to broadcast to this bot's reachable users.",
            reply_markup=kb,
        )
        await state.update_data(bm_tbid=tbid, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@owner_router.message(StateFilter(OwnerFlow.bm_single_bc_content), F.chat.type == ChatType.PRIVATE)
async def fsm_bm_single_bc(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    data = await state.get_data()
    tbid = int(data["bm_tbid"])
    prompt_msg_id = data.get("prompt_msg_id")
    fid, mtype = extract_media_info(message)
    html_txt = extract_rich_html(message)
    await safe_delete_message(message)
    if not html_txt and not fid:
        return
    await state.clear()
    APP.bc_manager.launch_bot_broadcast(
        target_bot_id=tbid,
        report_bot=bot,
        report_chat_id=message.chat.id,
        report_msg_id=prompt_msg_id,
        mode="copy",
        target="all",
        content={"html_text": html_txt, "media_file_id": fid, "media_type": mtype, "source_bot_id": bot_id},
        buttons_json="[]",
    )


@owner_router.callback_query(F.data.startswith("o:bm:csv:"))
async def cb_bm_csv(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    await callback.answer("📥 Exporting CSV...")
    if callback.message is None:
        return
    rec = APP.db.get_bot_cached(tbid)
    uname = rec["username"] if rec else str(tbid)
    tmp = os.path.join(tempfile.gettempdir(), f"bm_users_{tbid}_{int(time.time())}.csv")
    try:
        cnt = await APP.db.export_bot_users_csv(tbid, tmp)
        await bot.send_document(
            callback.message.chat.id,
            FSInputFile(tmp, filename=f"{uname}_users.csv"),
            caption=f"📥 Users CSV for <b>@{html_lib.escape(uname)}</b> — <b>{cnt:,}</b> rows.",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass


@owner_router.callback_query(F.data.startswith("o:bm:chans:"))
async def cb_bm_chans(callback: CallbackQuery) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    parts = callback.data.split(":")  # type: ignore[union-attr]
    tbid, page = int(parts[3]), int(parts[4])
    chs = APP.db.list_bot_channels_cached(tbid)
    per_page = 8
    total_pages = max(1, (len(chs) + per_page - 1) // per_page)
    page = max(0, min(page, total_pages - 1))
    chunk = chs[page * per_page : (page + 1) * per_page]

    lines = [f"📢 <b>Connected Channels for Bot <code>{tbid}</code> ({len(chs)})</b>\n"]
    if not chunk:
        lines.append("<i>No channels connected.</i>")
    else:
        for c in chunk:
            lines.append(f"• <b>{html_lib.escape(c['title'])}</b> (<code>{c['chat_id']}</code>) — Join: {c.get('join_dms_sent', 0)} | Leave: {c.get('leave_dms_sent', 0)}")
    rows: List[List[InlineKeyboardButton]] = []
    nav: List[InlineKeyboardButton] = []
    if page > 0:
        nav.append(make_inline_button("◀️ Prev", callback_data=f"o:bm:chans:{tbid}:{page - 1}"))
    if page + 1 < total_pages:
        nav.append(make_inline_button("Next ▶️", callback_data=f"o:bm:chans:{tbid}:{page + 1}"))
    if nav:
        rows.append(nav)
    rows.append([make_inline_button("◀️ Back to Inspector", callback_data=f"o:bm:view:{tbid}")])
    if callback.message:
        await safe_edit(callback.message, "\n".join(lines), reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@owner_router.callback_query(F.data.startswith("o:bm:msg_admin:"))
async def cb_bm_msg_admin(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    rec = APP.db.get_bot_cached(tbid)
    if not rec:
        return
    await state.set_state(OwnerFlow.bm_message_admin)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data=f"o:bm:view:{tbid}")]])
    if callback.message:
        sent = await safe_edit(callback.message, f"💬 Send message to Admin <code>{rec['admin_id']}</code> of @{html_lib.escape(rec['username'])}.", reply_markup=kb)
        await state.update_data(bm_tbid=tbid, bm_aid=int(rec["admin_id"]), prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@owner_router.message(StateFilter(OwnerFlow.bm_message_admin), F.chat.type == ChatType.PRIVATE)
async def fsm_bm_msg_admin(message: Message, state: FSMContext, bot: Bot) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    data = await state.get_data()
    tbid, aid = int(data["bm_tbid"]), int(data["bm_aid"])
    prompt_msg_id = data.get("prompt_msg_id")
    await state.clear()
    try:
        await bot.send_message(aid, "📩 <b>Message from Platform Owner:</b>", parse_mode=ParseMode.HTML)
        await bot.copy_message(chat_id=aid, from_chat_id=message.chat.id, message_id=message.message_id)
        res = f"✅ Message delivered to Admin <code>{aid}</code>."
    except Exception:
        res = f"❌ Could not deliver message to Admin <code>{aid}</code>."
    await safe_delete_message(message)
    await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, res, reply_markup=InlineKeyboardMarkup(inline_keyboard=[[make_inline_button("◀️ Back", callback_data=f"o:bm:view:{tbid}")]]))


@owner_router.callback_query(F.data.startswith("o:bm:del_confirm:"))
async def cb_bm_del_confirm(callback: CallbackQuery) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if tbid == APP.bot_manager.master_bot_id:
        await callback.answer("⚠️ Cannot delete the Master Bot.", show_alert=True)
        return
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("🗑 YES, Permanently Delete", callback_data=f"o:bm:del_exec:{tbid}", style="danger"),
                make_inline_button("❌ Cancel", callback_data=f"o:bm:view:{tbid}"),
            ]
        ]
    )
    if callback.message:
        await safe_edit(callback.message, f"⚠️ <b>Confirm Permanent Deletion of Bot <code>{tbid}</code>?</b>\nAll its users, channels &amp; templates will be removed.", reply_markup=kb)


@owner_router.callback_query(F.data.startswith("o:bm:del_exec:"))
async def cb_bm_del_exec(callback: CallbackQuery, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    tbid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    if tbid == APP.bot_manager.master_bot_id:
        return
    await APP.bot_manager.stop_bot(tbid, new_status="disabled")
    await APP.db.delete_bot(tbid)
    await callback.answer("🗑 Bot permanently deleted.")
    if callback.message:
        await _render_bm_list(bot_id, 0, callback.message)


# -------------------- OWNER GLOBAL ALL-BOTS BROADCAST --------------------


async def _render_gbc_menu(bot_id: int, state: FSMContext, msg: Message) -> None:
    data = await state.get_data()
    mode = data.get("gbc_mode", "copy")
    btns_json = data.get("gbc_buttons_json", "[]")
    selected_ids: Optional[List[int]] = data.get("gbc_selected_ids")
    try:
        btn_cnt = sum(len(r) for r in json.loads(btns_json) if isinstance(r, list))
    except Exception:
        btn_cnt = 0

    running_bots = [b for b in APP.db.get_all_bots_cached() if b.get("status") == "running" and APP.bot_manager.get_bot(int(b["bot_id"])) is not None]
    scope_desc = f"🌐 All Running Bots ({len(running_bots)})" if selected_ids is None else f"🎯 Selected Bots ({len(selected_ids)})"

    txt = (
        "🌐 <b>Owner Global All-Bots Broadcast</b>\n\n"
        "<blockquote>"
        f"• Delivery Mode: <b>{'📋 Copy Mode' if mode == 'copy' else '↪️ Forward Mode'}</b>\n"
        f"• Target Scope: <b>{scope_desc}</b>\n"
        f"• Attached Buttons: <b>{btn_cnt}</b>\n"
        f"• Cross-Bot Media: <b>Auto Re-Upload Enabled ✅</b>"
        "</blockquote>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [
                make_inline_button("📋 Copy Mode", callback_data="o:gbc:mode:copy", style="primary" if mode == "copy" else None),
                make_inline_button("↪️ Forward Mode", callback_data="o:gbc:mode:forward", style="primary" if mode == "forward" else None),
            ],
            [
                make_inline_button("🌐 All Running Bots", callback_data="o:gbc:scope:all", style="primary" if selected_ids is None else None),
                make_inline_button("🎯 Select Bots", callback_data="o:gbc:pick", style="primary" if selected_ids is not None else None),
            ],
            [make_inline_button(f"🔘 Attach Custom Buttons ({btn_cnt})", callback_data="a:btn:open:gbc", style="primary")],
            [
                make_inline_button("🚀 Broadcast ALL Now", callback_data="o:gbc:prompt:now", style="success"),
                make_inline_button("🕒 Schedule Later", callback_data="o:gbc:prompt:sched", style="primary"),
            ],
            [
                make_inline_button("📅 Scheduled Global Queue", callback_data="o:gbc:sched_list"),
                APP.db.ui_btn(bot_id, "back", callback_data="a:home"),
            ],
        ]
    )
    await safe_edit(msg, txt, reply_markup=kb)


@owner_router.callback_query(F.data == "o:gbc:menu")
async def cb_gbc_menu(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await state.set_state(None)
    await callback.answer()
    if callback.message:
        await _render_gbc_menu(bot_id, state, callback.message)


@owner_router.callback_query(F.data.startswith("o:gbc:mode:"))
async def cb_gbc_mode(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await state.update_data(gbc_mode=callback.data.split(":")[3])  # type: ignore[union-attr]
    await callback.answer("Mode updated.")
    if callback.message:
        await _render_gbc_menu(bot_id, state, callback.message)


@owner_router.callback_query(F.data == "o:gbc:scope:all")
async def cb_gbc_scope_all(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await state.update_data(gbc_selected_ids=None)
    await callback.answer("Scope: All Running Bots")
    if callback.message:
        await _render_gbc_menu(bot_id, state, callback.message)


@owner_router.callback_query(F.data == "o:gbc:pick")
async def cb_gbc_pick(callback: CallbackQuery, state: FSMContext) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    data = await state.get_data()
    running = [b for b in APP.db.get_all_bots_cached() if APP.bot_manager.get_bot(int(b["bot_id"])) is not None]
    sel = set(data.get("gbc_selected_ids") or [int(b["bot_id"]) for b in running])
    await state.update_data(gbc_selected_ids=list(sel))
    rows = [
        [
            make_inline_button(
                f"{'✅' if int(b['bot_id']) in sel else '⬜'} @{b['username']}",
                callback_data=f"o:gbc:togb:{b['bot_id']}",
                style="success" if int(b["bot_id"]) in sel else None,
            )
        ]
        for b in running[:12]
    ]
    rows.append([make_inline_button("✅ Done", callback_data="o:gbc:menu", style="primary")])
    if callback.message:
        await safe_edit(callback.message, "🎯 <b>Toggle Bots for Global Broadcast</b>", reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@owner_router.callback_query(F.data.startswith("o:gbc:togb:"))
async def cb_gbc_togb(callback: CallbackQuery, state: FSMContext) -> None:
    if not await _require_owner_cb(callback):
        return
    bid = int(callback.data.split(":")[3])  # type: ignore[union-attr]
    data = await state.get_data()
    sel = set(data.get("gbc_selected_ids") or [])
    if bid in sel:
        sel.discard(bid)
    else:
        sel.add(bid)
    await state.update_data(gbc_selected_ids=list(sel))
    await cb_gbc_pick(callback, state)


@owner_router.callback_query(F.data.startswith("o:gbc:prompt:"))
async def cb_gbc_prompt(callback: CallbackQuery, state: FSMContext, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    when = callback.data.split(":")[3]  # type: ignore[union-attr]
    await state.set_state(OwnerFlow.gbc_content)
    kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="o:gbc:menu")]])
    if callback.message:
        sent = await safe_edit(
            callback.message,
            "🌐 <b>Send Global Broadcast Content</b>\n\nSend Text, Photo, Video, GIF, or Document. Media will be re-uploaded cleanly to every Clone Bot!",
            reply_markup=kb,
        )
        await state.update_data(gbc_when=when, prompt_msg_id=sent.message_id if sent else callback.message.message_id)


@owner_router.message(StateFilter(OwnerFlow.gbc_content), F.chat.type == ChatType.PRIVATE)
async def fsm_gbc_content(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    data = await state.get_data()
    mode = data.get("gbc_mode", "copy")
    btns_json = data.get("gbc_buttons_json", "[]")
    when = data.get("gbc_when", "now")
    prompt_msg_id = data.get("prompt_msg_id")
    selected_ids = data.get("gbc_selected_ids")

    fid, mtype = extract_media_info(message)
    html_txt = extract_rich_html(message)
    if mode != "forward":
        await safe_delete_message(message)
    if not html_txt and not fid:
        return

    bot_ids = (
        [int(x) for x in selected_ids]
        if selected_ids is not None
        else [int(b["bot_id"]) for b in APP.db.get_all_bots_cached() if b.get("status") == "running"]
    )
    content = {
        "html_text": html_txt,
        "media_file_id": fid,
        "media_type": mtype,
        "from_chat_id": message.chat.id,
        "message_id": message.message_id,
        "selected_bot_ids": bot_ids,
    }

    if when == "sched":
        await state.update_data(gbc_pending_content=content)
        await state.set_state(OwnerFlow.gbc_schedule_time)
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="o:gbc:menu")]])
        sent = await safe_edit_by_id(
            bot, message.chat.id, prompt_msg_id,
            "🕒 Send delay (<code>30m</code>, <code>2h</code>) or exact IST time (<code>2026-12-03 20:00 IST</code>).",
            reply_markup=kb,
        )
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    await state.clear()
    APP.bc_manager.launch_global_broadcast(
        bot_ids=bot_ids,
        master_bot=bot,
        report_chat_id=message.chat.id,
        report_msg_id=prompt_msg_id,
        mode=mode,
        content=content,
        buttons_json=btns_json,
    )


@owner_router.message(StateFilter(OwnerFlow.gbc_schedule_time), F.chat.type == ChatType.PRIVATE)
async def fsm_gbc_sched_time(message: Message, state: FSMContext, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    raw = (message.text or "").strip()
    await safe_delete_message(message)
    data = await state.get_data()
    prompt_msg_id = data.get("prompt_msg_id")
    run_at = parse_schedule_time_utc(raw)
    if not run_at:
        kb = InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "cancel", callback_data="o:gbc:menu")]])
        sent = await safe_edit_by_id(bot, message.chat.id, prompt_msg_id, "❌ Invalid future time. Try <code>30m</code>, <code>2h</code>, or <code>YYYY-MM-DD HH:MM IST</code>.", reply_markup=kb)
        if sent:
            await state.update_data(prompt_msg_id=sent.message_id)
        return

    jid = await APP.db.create_scheduled_broadcast(
        bot_id=bot_id,
        is_global=1,
        mode=data.get("gbc_mode", "copy"),
        target="all",
        content=data["gbc_pending_content"],
        buttons_json=data.get("gbc_buttons_json", "[]"),
        run_at_utc=run_at,
        created_by=APP.config.owner_id,
    )
    await state.clear()
    await safe_edit_by_id(
        bot, message.chat.id, prompt_msg_id,
        f"✅ <b>Global Broadcast Scheduled (#{jid})</b>\nUTC Time: <code>{run_at}</code>",
        reply_markup=InlineKeyboardMarkup(inline_keyboard=[[APP.db.ui_btn(bot_id, "back", callback_data="o:gbc:menu")]]),
    )


@owner_router.callback_query(F.data == "o:gbc:sched_list")
async def cb_gbc_sched_list(callback: CallbackQuery, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    jobs = await APP.db.list_scheduled_broadcasts(is_global=1)
    rows: List[List[InlineKeyboardButton]] = []
    if not jobs:
        txt = "📅 <b>Scheduled Global Broadcasts</b>\n\n<i>No pending jobs.</i>"
    else:
        lines = ["📅 <b>Scheduled Global Broadcasts</b>\n"]
        for j in jobs[:10]:
            lines.append(f"• <b>#{j['job_id']}</b> — <code>{j['run_at_utc']} UTC</code> ({j['mode']})")
            rows.append([make_inline_button(f"🗑 Cancel #{j['job_id']}", callback_data=f"o:gbc:sched_del:{j['job_id']}", style="danger")])
        txt = "\n".join(lines)
    rows.append([APP.db.ui_btn(bot_id, "back", callback_data="o:gbc:menu")])
    if callback.message:
        await safe_edit(callback.message, txt, reply_markup=InlineKeyboardMarkup(inline_keyboard=rows))


@owner_router.callback_query(F.data.startswith("o:gbc:sched_del:"))
async def cb_gbc_sched_del(callback: CallbackQuery, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await APP.db.cancel_scheduled_broadcast(int(callback.data.split(":")[3]))  # type: ignore[union-attr]
    await callback.answer("🗑 Cancelled.")
    await cb_gbc_sched_list(callback, bot_id)


@owner_router.callback_query(F.data.startswith("o:gbc:stop:"))
async def cb_gbc_stop(callback: CallbackQuery) -> None:
    if not await _require_owner_cb(callback):
        return
    APP.bc_manager.cancel_job(callback.data.split(":")[3])  # type: ignore[union-attr]
    await callback.answer("⏹ Stopping global broadcast...")


# -------------------- BACKUP, /restore, ENCRYPTED LOGS & 24H AUTO-BACKUP --------------------


async def _render_backup_menu(bot_id: int, msg: Message) -> None:
    auto_on = (await APP.db.get_global_setting("auto_backup_enabled", "1")) == "1"
    txt = (
        "💾 <b>Backup, Restore &amp; Encrypted Logs</b>\n\n"
        "<blockquote>"
        f"• 24h Auto-Backup: <b>{'ON 🟢' if auto_on else 'OFF 🔴'}</b>\n"
        f"• Restore: Reply to any <code>.db</code> backup file with <code>/restore</code>"
        "</blockquote>"
    )
    kb = InlineKeyboardMarkup(
        inline_keyboard=[
            [make_inline_button("💾 One-Click Full DB Backup", callback_data="o:backup:db", style="success")],
            [make_inline_button("📄 Export Decrypted Error Log", callback_data="o:backup:logs", style="primary")],
            [make_inline_button(f"⏰ Auto-Backup 24h: {'ON 🟢' if auto_on else 'OFF 🔴'}", callback_data="o:backup:auto_tog", style="success" if auto_on else "danger")],
            [APP.db.ui_btn(bot_id, "back", callback_data="a:home")],
        ]
    )
    await safe_edit(msg, txt, reply_markup=kb)


@owner_router.callback_query(F.data == "o:backup:menu")
async def cb_backup_menu(callback: CallbackQuery, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer()
    if callback.message:
        await _render_backup_menu(bot_id, callback.message)


@owner_router.callback_query(F.data == "o:backup:auto_tog")
async def cb_backup_auto_tog(callback: CallbackQuery, bot_id: int) -> None:
    if not await _require_owner_cb(callback):
        return
    cur = (await APP.db.get_global_setting("auto_backup_enabled", "1")) == "1"
    await APP.db.set_global_setting("auto_backup_enabled", "0" if cur else "1")
    await callback.answer(f"Auto-Backup {'OFF' if cur else 'ON'}")
    if callback.message:
        await _render_backup_menu(bot_id, callback.message)


@owner_router.callback_query(F.data == "o:backup:db")
async def cb_backup_db(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer("💾 Creating backup...")
    ts = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
    fname = f"autodm_backup_{ts}.db"
    tmp = os.path.join(tempfile.gettempdir(), fname)
    try:
        await APP.db.create_backup_copy(tmp)
        await bot.send_document(
            APP.config.owner_id,
            FSInputFile(tmp, filename=fname),
            caption=f"💾 <b>Full SQLite Backup</b>\n<code>{utc_now_iso()} UTC</code>",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass


@owner_router.callback_query(F.data == "o:backup:logs")
async def cb_backup_logs(callback: CallbackQuery, bot: Bot) -> None:
    if not await _require_owner_cb(callback):
        return
    await callback.answer("📄 Decrypting logs...")
    content = decrypt_log_file(APP.config.log_file, APP.crypto)
    tmp = os.path.join(tempfile.gettempdir(), f"decrypted_errors_{int(time.time())}.txt")
    try:
        with open(tmp, "w", encoding="utf-8") as fh:
            fh.write(content)
        await bot.send_document(
            APP.config.owner_id,
            FSInputFile(tmp, filename="platform_errors_decrypted.txt"),
            caption="📄 <b>Decrypted &amp; Scrubbed Error Log</b>",
            parse_mode=ParseMode.HTML,
        )
    finally:
        if os.path.exists(tmp):
            try:
                os.remove(tmp)
            except OSError:
                pass


@owner_router.message(StateFilter("*"), Command("restore"), F.chat.type == ChatType.PRIVATE)
async def cmd_restore_db(message: Message, bot: Bot, bot_id: int) -> None:
    if message.from_user is None or message.from_user.id != APP.config.owner_id:
        return
    if bot_id != APP.bot_manager.master_bot_id:
        return
    rep = message.reply_to_message
    if rep is None or rep.document is None or not (rep.document.file_name or "").endswith(".db"):
        await message.answer("⚠️ Reply to a <code>.db</code> backup file with <code>/restore</code>.")
        return

    status_msg = await message.answer("⏳ Downloading &amp; validating SQLite backup...")
    ts = int(time.time())
    tmp = os.path.join(tempfile.gettempdir(), f"restore_{ts}.db")
    rollback_copy = os.path.join(tempfile.gettempdir(), f"rollback_{ts}.db")
    db_closed = False
    try:
        fi = await bot.get_file(rep.document.file_id)
        if not fi.file_path:
            raise ValueError("Empty file path")
        await bot.download_file(fi.file_path, destination=tmp)
        with open(tmp, "rb") as fh:
            header = fh.read(16)
        if header != b"SQLite format 3\x00":
            await safe_edit(status_msg, "❌ Invalid file: missing SQLite 3 header.")
            return

        # Keep a live rollback snapshot of the current DB before swapping
        await APP.db.create_backup_copy(rollback_copy)

        await safe_edit(status_msg, "🔄 Stopping clone bots &amp; migrating database...")
        await APP.bot_manager.stop_all_clones()
        await APP.db.close()
        db_closed = True

        for ext in ("-wal", "-shm"):
            p = APP.config.db_path + ext
            if os.path.exists(p):
                try:
                    os.remove(p)
                except OSError:
                    pass
        shutil.copy2(tmp, APP.config.db_path)
        await APP.db.connect()
        db_closed = False

        # Rebind restored Master Bot data safely to THIS running Master Bot (fixes cross-bot restore crash!)
        me = await bot.get_me()
        enc_master_tok = APP.crypto.encrypt(APP.config.master_bot_token)
        migrated_from = await APP.db.rebind_master_after_restore(
            current_master_id=me.id,
            username=me.username or "MasterBot",
            first_name=me.first_name or "Master Bot",
            encrypted_token=enc_master_tok,
            owner_id=APP.config.owner_id,
        )

        # Restart all non-master clones marked running (never start old master or crash on bad token)
        restarted = 0
        failed_clones = 0
        for rec in APP.db.get_all_bots_cached():
            bid = int(rec["bot_id"])
            if bid == me.id or int(rec.get("is_master", 0)) == 1:
                continue
            if rec.get("status") == "running":
                try:
                    ok, _ = await APP.bot_manager.start_bot(bid)
                    if ok:
                        restarted += 1
                    else:
                        failed_clones += 1
                except Exception:
                    failed_clones += 1

        mig_note = (
            f"\n🔄 Migrated Master Bot settings &amp; Premium Emojis from <code>{migrated_from}</code> → <code>{me.id}</code>."
            if migrated_from
            else ""
        )
        fail_note = f"\n⚠️ {failed_clones} clone(s) could not start (check token or ENCRYPTION_KEY)." if failed_clones else ""
        await safe_edit(
            status_msg,
            f"✅ <b>Database Restored Successfully!</b>{mig_note}\n"
            f"🤖 Auto-restarted <b>{restarted}</b> running clone bot(s).{fail_note}",
        )
    except Exception as exc:
        APP.logger.error("Restore failed: %s", type(exc).__name__)
        # Automatic rollback so Master Bot NEVER stays offline
        try:
            if not db_closed and APP.db.conn is not None:
                await APP.db.close()
            if os.path.exists(rollback_copy):
                for ext in ("-wal", "-shm"):
                    p = APP.config.db_path + ext
                    if os.path.exists(p):
                        os.remove(p)
                shutil.copy2(rollback_copy, APP.config.db_path)
            await APP.db.connect()
        except Exception as rb_exc:
            APP.logger.error("Rollback failed: %s", type(rb_exc).__name__)
        await safe_edit(status_msg, f"❌ Restore failed (rolled back safely): <code>{html_lib.escape(type(exc).__name__)}</code>")
    finally:
        for fp in (tmp, rollback_copy):
            if os.path.exists(fp):
                try:
                    os.remove(fp)
                except OSError:
                    pass


# ==============================================================================
# SECTION 13: GLOBAL ERROR HANDLER, BACKGROUND LOOPS, HEALTH SERVER & MAIN
# ==============================================================================

IGNORABLE_TG_ERRORS = (
    "query is too old",
    "query id is invalid",
    "message is not modified",
    "bot was blocked by the user",
    "user is deactivated",
    "message to delete not found",
)


async def on_dispatcher_error(event: ErrorEvent) -> bool:
    exc = event.exception
    low = str(exc).lower()
    if any(p in low for p in IGNORABLE_TG_ERRORS):
        return True
    APP.logger.error("Dispatcher error: %s: %s", type(exc).__name__, scrub_secrets(str(exc))[:240])
    return True


async def counter_flush_loop(stop_event: asyncio.Event) -> None:
    while not stop_event.is_set():
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=4.0)
        except asyncio.TimeoutError:
            pass
        try:
            await APP.db.flush_stats()
        except Exception as exc:
            APP.logger.error("Stat flush error: %s", type(exc).__name__)


async def ram_watchdog_loop(stop_event: asyncio.Event) -> None:
    while not stop_event.is_set():
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=float(APP.config.ram_gc_interval_sec))
        except asyncio.TimeoutError:
            pass
        now = time.monotonic()
        APP.fsub_cache = {k: v for k, v in APP.fsub_cache.items() if v > now}
        APP.anti_spam.cleanup(max_age=300.0)
        APP.leave_guard.cleanup(max_age=21600.0)
        gc.collect()


async def auto_backup_loop(stop_event: asyncio.Event) -> None:
    """Feature 7: Automated 24h cloud backup to Master Log Channel or Owner DM."""
    while not stop_event.is_set():
        try:
            await asyncio.wait_for(stop_event.wait(), timeout=86400.0)
            break
        except asyncio.TimeoutError:
            pass
        try:
            enabled = (await APP.db.get_global_setting("auto_backup_enabled", "1")) == "1"
            master = APP.bot_manager.master_bot
            if not enabled or master is None or APP.bot_manager.master_bot_id is None:
                continue
            mrec = APP.db.get_bot_cached(APP.bot_manager.master_bot_id) or {}
            dest_chat: Any = APP.config.owner_id
            log_ch = str(mrec.get("log_channel_id") or "").strip()
            if log_ch:
                dest_chat = int(log_ch) if log_ch.lstrip("-").isdigit() else log_ch

            ts = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M%S")
            fname = f"autodm_autobackup_{ts}.db"
            tmp = os.path.join(tempfile.gettempdir(), fname)
            try:
                await APP.db.create_backup_copy(tmp)
                await master.send_document(
                    dest_chat,
                    FSInputFile(tmp, filename=fname),
                    caption=f"⏰ <b>Automated 24h DB Backup</b>\n<code>{utc_now_iso()} UTC</code>",
                    parse_mode=ParseMode.HTML,
                )
            finally:
                if os.path.exists(tmp):
                    try:
                        os.remove(tmp)
                    except OSError:
                        pass
        except Exception as exc:
            APP.logger.error("Auto-backup loop error: %s", type(exc).__name__)


async def start_health_server(port: int, logger: logging.Logger) -> Optional[web.AppRunner]:
    async def handle_health(_request: web.Request) -> web.Response:
        return web.json_response(
            {
                "status": "ok",
                "bots_running": APP.bot_manager.running_count(),
                "dm_queue": APP.dm_engine.queue.qsize(),
                "ram_mb": get_ram_mb(),
            }
        )

    web_app = web.Application()
    web_app.router.add_get("/", handle_health)
    web_app.router.add_get("/health", handle_health)
    runner = web.AppRunner(web_app, access_log=None)
    await runner.setup()
    try:
        site = web.TCPSite(runner, "0.0.0.0", port)
        await site.start()
        logger.info("Health server listening on 0.0.0.0:%s", port)
        return runner
    except OSError as exc:
        logger.warning("Port %s unavailable (%s); continuing without health server.", port, exc)
        await runner.cleanup()
        return None


async def main() -> None:
    global APP

    config = load_config()
    crypto = TokenCrypto(config.encryption_key_raw)
    logger = setup_logging(config.log_file, crypto)
    db = Database(config.db_path)
    await db.connect()

    dp = Dispatcher(storage=MemoryStorage())
    dp.update.outer_middleware(BotContextMiddleware())
    dp.message.middleware(UserGateMiddleware())
    dp.callback_query.middleware(UserGateMiddleware())
    dp.errors.register(on_dispatcher_error)

    dp.include_router(owner_router)
    dp.include_router(admin_router)
    dp.include_router(user_router)

    dm_engine = DMEngine(config, db, logger)
    bc_manager = BroadcastManager(config, db, dm_engine, logger)
    bot_manager = MultiBotManager(config, db, crypto, dp, logger)

    dm_engine.bot_manager = bot_manager
    bc_manager.bot_manager = bot_manager

    APP = AppContext(
        config=config,
        crypto=crypto,
        db=db,
        dm_engine=dm_engine,
        bc_manager=bc_manager,
        bot_manager=bot_manager,
        logger=logger,
    )

    stop_event = asyncio.Event()
    loop = asyncio.get_running_loop()
    for sig in (signal.SIGINT, signal.SIGTERM):
        try:
            loop.add_signal_handler(sig, stop_event.set)
        except NotImplementedError:
            pass

    health_runner = await start_health_server(config.port, logger)
    await dm_engine.start()
    await bc_manager.start()
    await bot_manager.start_master_and_clones()

    bg_tasks = [
        asyncio.create_task(counter_flush_loop(stop_event)),
        asyncio.create_task(ram_watchdog_loop(stop_event)),
        asyncio.create_task(auto_backup_loop(stop_event)),
    ]

    logger.info("Platform running (%s bot(s) active). Waiting for shutdown signal...", bot_manager.running_count())
    await stop_event.wait()

    logger.info("Graceful shutdown initiated...")
    for t in bg_tasks:
        t.cancel()
    await asyncio.gather(*bg_tasks, return_exceptions=True)
    await bc_manager.stop()
    await dm_engine.stop()
    await bot_manager.stop_all()
    await db.close()
    if health_runner is not None:
        await health_runner.cleanup()
    logger.info("Shutdown complete.")


if __name__ == "__main__":
    try:
        asyncio.run(main())
    except KeyboardInterrupt:
        pass
