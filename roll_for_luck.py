#!/usr/bin/env python3
"""Roll for Luck -- a dice clicker game with animated rolls, upgrades and an index.

Single-file tkinter app, standard library only. Progress is saved in
roll_for_luck_save.json next to this script.
"""

import array
import colorsys
import hmac
import json
import math
import os
import queue
import random
import re
import secrets
import shutil
import string
import subprocess
import sys
import threading
import time
import tkinter as tk
import wave
import tkinter.font as tkfont
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
from concurrent.futures import ThreadPoolExecutor
from collections import deque
from datetime import datetime, timezone
from decimal import Decimal, InvalidOperation, ROUND_FLOOR, getcontext, localcontext
from tkinter import messagebox, simpledialog, ttk

try:
    import winsound
except Exception:  # pragma: no cover - non-Windows
    winsound = None

SAVE_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)), "roll_for_luck_save.json")
# Everyone with the admin key can open the admin tab. Owner tools, cloud
# management and global resets stay behind the local owner password file.
ADMIN_PASSWORD = "notmypassword123"
OWNER_PASSWORD_PATH = os.path.join(
    os.path.dirname(os.path.abspath(__file__)),
    "roll_for_luck_owner_password.txt",
)
AUDIO_DIR = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                         "roll_for_luck_audio")
AUDIO_RATE = 44100
DEFAULT_MUSIC_VOLUME = 35
DEFAULT_SFX_VOLUME = 65
GAME_VERSION = "0.2.8"

# --- updates -----------------------------------------------------------------
# The game checks this small manifest on GitHub. When a newer version exists,
# world-leaderboard uploads are paused until the player updates, so old clients
# cannot post scores with stale rules. The save file and settings are untouched.
UPDATE_CHECK_ENABLED = True
UPDATE_CHECK_SECONDS = 6 * 60 * 60
UPDATE_CHECK_URL = (
    "https://raw.githubusercontent.com/lewischabannais/rollsrng/main/version.json"
)
UPDATE_SCRIPT_URL = (
    "https://raw.githubusercontent.com/lewischabannais/rollsrng/main/roll_for_luck.py"
)
UPDATE_URL_PREFIX = (
    "https://raw.githubusercontent.com/lewischabannais/rollsrng/"
)


def version_tuple(text):
    """Turn 0.1.1 into a comparable tuple; missing parts count as zero."""
    parts = [int(p) for p in re.findall(r"\d+", str(text or ""))[:4]]
    while len(parts) < 4:
        parts.append(0)
    return tuple(parts)


def version_is_newer(remote, local):
    return version_tuple(remote) > version_tuple(local)


def parse_update_manifest(payload):
    """Validate a version.json payload and return a clean manifest."""
    if not isinstance(payload, dict):
        return None
    version = str(payload.get("version", "") or "").strip()
    if not re.fullmatch(r"\d+(?:\.\d+){0,3}", version):
        return None
    url = str(payload.get("script_url") or UPDATE_SCRIPT_URL).strip()
    if not url.startswith(UPDATE_URL_PREFIX):
        return None
    notes = " ".join(str(payload.get("notes", "") or "").split())[:240]
    return {"version": version, "script_url": url, "notes": notes}


def validate_update_source(source, expected_version):
    """Reject truncated or mismatched downloads before they can replace the game."""
    if not isinstance(source, str) or len(source) < 50_000:
        raise ValueError("the downloaded game file is too small")
    if "\x00" in source:
        raise ValueError("the downloaded game file is not text")
    match = re.search(r'^GAME_VERSION\s*=\s*"([^"]+)"', source, re.MULTILINE)
    if not match:
        raise ValueError("the downloaded game file has no version marker")
    if version_tuple(match.group(1)) != version_tuple(expected_version):
        raise ValueError("the downloaded version does not match the manifest")
    if "class RollForLuck" not in source or "if __name__" not in source:
        raise ValueError("the downloaded game file looks incomplete")
    compile(source, "<roll-for-luck-update>", "exec")
    return True


def install_update_source(source, target_path):
    """Write an update next to the game, keep a backup, then swap it in."""
    target_path = os.path.abspath(target_path)
    folder = os.path.dirname(target_path)
    temp_path = target_path + ".update"
    backup_path = target_path + ".bak"
    with open(temp_path, "w", encoding="utf-8", newline="\n") as handle:
        handle.write(source)
    try:
        if os.path.exists(target_path):
            shutil.copy2(target_path, backup_path)
    except OSError:
        pass
    os.replace(temp_path, target_path)
    if os.path.getsize(target_path) < 50_000:
        raise OSError("the installed game file is too small")
    return target_path

REBIRTH_COST = 15_000_000

# Hard-mode progression tuning (v0.2.7). The luck curve is the log10
# multiplier applied to every roll. Upgrade levels add a little each time,
# while rebirths use a logarithmic bonus so a giant bulk rebirth can never turn
# one click into a thousand-digit number. Everything still grows forever, just
# slower and with a much steeper price curve.
LUCK_BASE = 1.25
LUCK_PER_LEVEL = 0.05
REBIRTH_LUCK_STEP = 0.60
CRIT_PER_LEVEL = 0.012
CRIT_CHANCE_CAP = 0.60
FORTUNE_PER_LEVEL = 0.08

# v0.2.0 progression layer. The new upgrades are deliberately expensive: they
# are long-term goals that turn a lucky run into a build, not instant wins.
CRIT_POWER_STEP = 4.0          # +4x crit multiplier per level
CRIT_POWER_BASE = 8.0          # crits start at x8
AUTO_LUCK_PER_LEVEL = 0.035    # extra luck curve on auto rolls
MULTI_BONUS_PER_LEVEL = 0.06   # +6% LP per extra die per level
MULTI_LP_STEP = 0.10           # +10% LP per Multi Roll level (starts at 1.10x)
TIER_FLOOR_CHANCE = 0.0018     # 0.18% per level to floor a roll at Mythic
TIER_FLOOR_VALUE = 50_001
GOLD_CRIT_PER_LEVEL = 0.22     # +22% LP from crits per level
COMBO_PER_LEVEL = 0.004        # +0.4% LP per chain step per level (log scale)
COMBO_CAP = 0.75               # combo can add at most +75% LP
COMBO_WINDOW = 4.0             # seconds before the combo chain resets
OVERCLOCK_STEP = 0.87          # auto interval multiplier per level
AUTO_INTERVAL_FLOOR = 0.18
REBIRTH_MASTERY_PER_LEVEL = 0.10
JACKPOT_CHANCE_PER_LEVEL = 0.0015
JACKPOT_MULT = 100
STAR_FORTUNE_PER_LEVEL = 0.08

# World leaderboard seasons. Every player derives the same dates from this
# fixed anchor, so no server-side clock is needed. 5 weeks = 35 days.
SEASON_DAYS = 35
SEASON_SECONDS = SEASON_DAYS * 24 * 60 * 60
SEASON_ANCHOR = int(datetime(2026, 12, 2, tzinfo=timezone.utc).timestamp())

# --- palette -----------------------------------------------------------------
BG = "#0b0e1a"
PANEL = "#141a2e"
PANEL2 = "#1b2340"
CARD = "#1d2542"
TEXT = "#e9edff"
MUTED = "#8f9ac2"
DIM = "#525c80"
ACCENT = "#ffd166"

# --- tiers -------------------------------------------------------------------
# kind: solid | gradient | rainbow
TIERS = [
    {"name": "Lucky",      "lo": 1,             "hi": 50,             "kind": "solid",    "color": "#3ddc84", "name_color": "#3ddc84", "reward": 1,          "fx": 0},
    {"name": "Blessed",    "lo": 51,            "hi": 500,            "kind": "solid",    "color": "#5aa9ff", "name_color": "#5aa9ff", "reward": 4,          "fx": 0},
    {"name": "Chosen",     "lo": 501,           "hi": 5_000,          "kind": "solid",    "color": "#c17bff", "name_color": "#c17bff", "reward": 15,         "fx": 1},
    {"name": "Divine",     "lo": 5_001,         "hi": 50_000,         "kind": "solid",    "color": "#ffd166", "name_color": "#ffd166", "reward": 75,         "fx": 1},
    {"name": "Mythic",     "lo": 50_001,        "hi": 500_000,        "kind": "solid",    "color": "#ff6b6b", "name_color": "#ff6b6b", "reward": 400,        "fx": 2},
    {"name": "Frostbound", "lo": 500_001,       "hi": 5_000_000,      "kind": "gradient", "c1": "#ffffff", "c2": "#54d7ff", "name_color": "#bfefff", "reward": 3_000,      "fx": 2},
    {"name": "Rainbow",    "lo": 5_000_001,     "hi": 50_000_000,     "kind": "rainbow",  "name_color": "#ffb3d1", "reward": 20_000,     "fx": 2},
    {"name": "Prismatic",  "lo": 50_000_001,    "hi": 500_000_000,    "kind": "rainbow",  "name_color": "#ffd1f0", "reward": 100_000,    "fx": 3},
    {"name": "Ethereal",   "lo": 500_000_001,   "hi": 5_000_000_000,  "kind": "rainbow",  "name_color": "#e0c3ff", "reward": 400_000,    "fx": 3},
    {"name": "Infinity",   "lo": 5_000_000_001, "hi": math.inf,       "kind": "rainbow",  "name_color": "#ffffff", "reward": 1_500_000,  "fx": 3},
]

# Random 3-stop gradients for the result number and star. Rainbow tiers keep
# their animated rainbow, but still use these as accents for the name/star.
TIER_PALETTES = {
    "Lucky": [
        ("#eaffd6", "#a8ff8f", "#3ddc84"),
        ("#d6fff2", "#7dffd0", "#1fb98b"),
        ("#f0ffb3", "#baff6b", "#55c21f"),
        ("#e6fff8", "#8fffdc", "#4fd1a0"),
        ("#f6ffe0", "#d4ff7a", "#8fdc1f"),
        ("#e0fff6", "#7affd4", "#19bf9a"),
        ("#fffde0", "#fff28a", "#d4c21f"),
        ("#e6ffe6", "#9fffa8", "#3ddc5c"),
        ("#e6fff2", "#9fffd4", "#2fb88f"),
        ("#f4ffe6", "#c9ff8f", "#6fcc1f"),
        ("#e0fff0", "#8fffc4", "#19a86b"),
        ("#fffce0", "#f2ffa8", "#b3cc1f"),
    ],
    "Blessed": [
        ("#e6f6ff", "#8fd4ff", "#3d7bff"),
        ("#d9fbff", "#7de8ff", "#2fa8ff"),
        ("#eef0ff", "#9fb3ff", "#4f6bff"),
        ("#f0ffff", "#9ff0ff", "#5a7dff"),
        ("#e0f0ff", "#9fc9ff", "#4f8fff"),
        ("#e0ffff", "#8ff0ff", "#2fb8d4"),
        ("#f0f0ff", "#c3c9ff", "#6f7dff"),
        ("#e6f9ff", "#a8e6ff", "#5aa9ff"),
        ("#e6f0ff", "#a8c4ff", "#5a6bff"),
        ("#e0fbff", "#8fe6ff", "#2f8fd4"),
        ("#eef6ff", "#b3d4ff", "#6f8fff"),
        ("#e6ffff", "#a8ffff", "#2fb8c4"),
    ],
    "Chosen": [
        ("#ffe6ff", "#d99bff", "#8a3dff"),
        ("#f3e6ff", "#c17bff", "#ff6bd6"),
        ("#e6e0ff", "#a88bff", "#6f3dff"),
        ("#ffe0f5", "#d48bff", "#7a5cff"),
        ("#f6e6ff", "#d4b3ff", "#9b5cff"),
        ("#ffe6f6", "#e69bff", "#c13dff"),
        ("#e6e6ff", "#b3b3ff", "#6f6fff"),
        ("#ffe6f0", "#ffb3d9", "#d44fa8"),
        ("#f0e6ff", "#c9a8ff", "#8a4fff"),
        ("#ffe6ff", "#e6a8ff", "#b34fd4"),
        ("#e6e0ff", "#b3a8ff", "#6f4fd4"),
        ("#ffe6f0", "#ffb3e6", "#d44fb3"),
    ],
    "Divine": [
        ("#fffbe0", "#ffe08a", "#ffb300"),
        ("#fff3c4", "#ffd166", "#ff8a00"),
        ("#fff9f0", "#ffe6a8", "#e0a800"),
        ("#fffde6", "#ffdf6b", "#ff9f1c"),
        ("#fffdf0", "#fff0b3", "#ffd166"),
        ("#fff8e0", "#ffdc8a", "#ffb84f"),
        ("#fffaf0", "#ffe6c3", "#ffc46b"),
        ("#ffffff", "#fff3b3", "#ffd700"),
        ("#fffdf0", "#ffe6a8", "#ffc44f"),
        ("#fff8e6", "#ffd9a8", "#ffb36b"),
        ("#fffff0", "#fff2c4", "#e6c41f"),
        ("#fffbe6", "#ffe6b3", "#ffcc4f"),
    ],
    "Mythic": [
        ("#ffe6e6", "#ff8f8f", "#d61f2b"),
        ("#ffe0d6", "#ff7a5c", "#ff9f1c"),
        ("#ffd9e6", "#ff6b9d", "#c81d5a"),
        ("#fff0d6", "#ff9f5c", "#e03616"),
        ("#ffe6d6", "#ffb38a", "#ff6b3d"),
        ("#ffe0e0", "#ff9f9f", "#e0364f"),
        ("#fff0d6", "#ffc98a", "#ff8f1f"),
        ("#ffd6e0", "#ff8fb3", "#d61f5a"),
        ("#ffe6e6", "#ffa8a8", "#d44f4f"),
        ("#ffe0d6", "#ffb38f", "#e65c2f"),
        ("#ffd9e6", "#ff8fb3", "#c41f6b"),
        ("#fff0e6", "#ffc4a8", "#e67a4f"),
    ],
    "Frostbound": [
        ("#ffffff", "#bff3ff", "#54d7ff"),
        ("#f0fdff", "#8fe6ff", "#4a7dff"),
        ("#ffffff", "#b3f0ff", "#7a5cff"),
        ("#e6fff9", "#8fffe0", "#3dc2ff"),
        ("#e6f6ff", "#a8d4ff", "#5a7dff"),
        ("#ffffff", "#d4f0ff", "#8fb3ff"),
        ("#f0ffff", "#b3f0ff", "#4fd4e6"),
        ("#e6f0ff", "#a8c9ff", "#6f8fff"),
        ("#f6f0ff", "#d4c4ff", "#8f7aff"),
        ("#ffffff", "#c4f0ff", "#5aa9ff"),
    ],
    "Rainbow": [
        ("#ffb3d1", "#ffe08a", "#8fe6ff"),
        ("#b3ffd6", "#8fe6ff", "#ffb3f0"),
    ],
    "Prismatic": [
        ("#fff0ff", "#ffb3f0", "#a06bff"),
        ("#ffd1f0", "#ff8fd8", "#5aa9ff"),
        ("#e6f0ff", "#9fd4ff", "#ff6bd6"),
        ("#fff6e6", "#ffd9a8", "#ff6bd6"),
    ],
    "Ethereal": [
        ("#f6f0ff", "#e0c3ff", "#9b7bff"),
        ("#ffffff", "#c3d4ff", "#8f6bff"),
        ("#f0e6ff", "#d4b3ff", "#ff8fd8"),
        ("#e6ffff", "#b3f0ff", "#9b7bff"),
    ],
    "Infinity": [
        ("#ffffff", "#8fe6ff", "#ff8fd8"),
        ("#ffffff", "#ffd166", "#ff6bff"),
        ("#e9edff", "#8fe6ff", "#a06bff"),
        ("#ffffff", "#a8ffcf", "#5aa9ff"),
        ("#fff6e6", "#ffb3d1", "#8fe6ff"),
    ],
}

# Extra tier-specific palettes. Keeping each tier in its own color family means
# the result text still communicates rarity, even with a much wider palette.
TIER_PALETTES["Lucky"].extend([
    ("#f0ffe0", "#c9ff7a", "#6fcc1f"),
    ("#e0fff0", "#9fffc4", "#2fb87a"),
    ("#f6ffe6", "#dcffb3", "#8fbf3d"),
    ("#e6fff8", "#8fffdc", "#3dbf9a"),
    ("#eaffd6", "#baff6b", "#55c21f"),
    ("#d9ffe6", "#7dffb3", "#1fa86b"),
    ("#f0fff0", "#c4ffa8", "#5ca82f"),
    ("#e6ffe6", "#9fffa8", "#3dbf5c"),
])
TIER_PALETTES["Blessed"].extend([
    ("#eef6ff", "#b3d4ff", "#6f8fff"),
    ("#e6f6ff", "#8fd4ff", "#3d7bff"),
    ("#e0f0ff", "#9fc9ff", "#4f8fff"),
    ("#f0f8ff", "#c3e0ff", "#7a9fff"),
    ("#e6ffff", "#a8ffff", "#2fb8c4"),
    ("#e0fbff", "#8fe6ff", "#2f8fd4"),
    ("#f0f4ff", "#b3c4ff", "#5a6bff"),
    ("#e6f9ff", "#a8e6ff", "#5aa9ff"),
])
TIER_PALETTES["Chosen"].extend([
    ("#f0e6ff", "#c9a8ff", "#8a4fff"),
    ("#ffe6ff", "#e6a8ff", "#b34fd4"),
    ("#e6e0ff", "#b3a8ff", "#6f4fd4"),
    ("#ffe6f0", "#ffb3e6", "#d44fb3"),
    ("#f6e6ff", "#d4b3ff", "#9b5cff"),
    ("#ffe6f5", "#ff9fd6", "#a83dbf"),
    ("#e6e6ff", "#b3b3ff", "#5c5cda"),
    ("#f0e0ff", "#c48fff", "#7a2fbf"),
])
TIER_PALETTES["Divine"].extend([
    ("#fff8e6", "#ffd9a8", "#ffb36b"),
    ("#fffff0", "#fff2c4", "#e6c41f"),
    ("#fffbe6", "#ffe6b3", "#ffcc4f"),
    ("#fff6d6", "#ffdf8a", "#e0a800"),
    ("#fffaf0", "#ffe9c4", "#ffb84f"),
    ("#fffde0", "#ffeaa8", "#d4a81f"),
    ("#fff4e6", "#ffd4a8", "#ff9f3d"),
    ("#fffdf6", "#fff0c4", "#e6b83d"),
])
TIER_PALETTES["Mythic"].extend([
    ("#ffe6e6", "#ffa8a8", "#d44f4f"),
    ("#ffe0d6", "#ffb38f", "#e65c2f"),
    ("#ffd9e6", "#ff8fb3", "#c41f6b"),
    ("#fff0e6", "#ffc4a8", "#e67a4f"),
    ("#ffd6d6", "#ff7a7a", "#c41f3d"),
    ("#ffe6d6", "#ff9f6b", "#d43d1f"),
    ("#ffd9d9", "#ff8f7a", "#bf2f2f"),
    ("#fff0d6", "#ffc46b", "#e05a1f"),
])
TIER_PALETTES["Frostbound"].extend([
    ("#ffffff", "#c4f0ff", "#5aa9ff"),
    ("#f0ffff", "#a8f0ff", "#3d9fd4"),
    ("#e6f0ff", "#a8c9ff", "#6f8fff"),
    ("#f6f0ff", "#d4c4ff", "#8f7aff"),
    ("#e0ffff", "#8ff0ff", "#2fb8c4"),
    ("#f0f8ff", "#b3d4ff", "#4f7dda"),
    ("#e6fff9", "#8fffe0", "#3dc2ff"),
    ("#f0f0ff", "#c3c9ff", "#6f7dff"),
])
TIER_PALETTES["Rainbow"].extend([
    ("#ffc4e6", "#ffe6a8", "#a8ffd4"),
    ("#a8f0ff", "#ffb3f0", "#fff0a8"),
    ("#ffd6a8", "#a8ffd6", "#b3c4ff"),
    ("#e6ffa8", "#a8d4ff", "#ffb3d6"),
    ("#ffa8c4", "#a8ffe6", "#e6c4ff"),
    ("#c4fff0", "#ffc4a8", "#a8b3ff"),
    ("#fff0a8", "#ffa8f0", "#a8fff0"),
    ("#b3ffc4", "#c4a8ff", "#ffd6a8"),
])
TIER_PALETTES["Prismatic"].extend([
    ("#ffffff", "#b3f0ff", "#ff8fd8"),
    ("#fff0ff", "#a8c4ff", "#ffb3a8"),
    ("#e6fff0", "#ffb3f0", "#8f8fff"),
    ("#f0f0ff", "#ffd1a8", "#a8ffd4"),
    ("#ffe6ff", "#8fe6ff", "#ffd166"),
    ("#f0ffff", "#d4a8ff", "#ff8fa8"),
    ("#ffffff", "#ffb3d1", "#8fffcf"),
    ("#e6f0ff", "#ffc4a8", "#c4a8ff"),
])
TIER_PALETTES["Ethereal"].extend([
    ("#ffffff", "#d4c4ff", "#8f6bff"),
    ("#f0f0ff", "#c3d4ff", "#ff9fd6"),
    ("#e6f6ff", "#b3e0ff", "#c4a8ff"),
    ("#f6e6ff", "#d4b3ff", "#7a5cff"),
    ("#e6fff6", "#a8ffd4", "#8f8fff"),
    ("#ffe6f6", "#ffb3e0", "#a88fff"),
    ("#f0e6ff", "#c4a8ff", "#5c3dbf"),
    ("#e6f0ff", "#a8c4ff", "#d48fff"),
])
TIER_PALETTES["Infinity"].extend([
    ("#ffffff", "#b3ffd6", "#5aa9ff"),
    ("#fff6e6", "#ffd1a8", "#a06bff"),
    ("#e6ffff", "#a8f0ff", "#ff8fd8"),
    ("#fff0ff", "#d4a8ff", "#8fe6ff"),
    ("#f0fff0", "#c4ffa8", "#ffd166"),
    ("#fff0e6", "#ffb3a8", "#8f8fff"),
    ("#e6f0ff", "#a8c4ff", "#ffb3f0"),
    ("#f6fff6", "#c4ffd4", "#7a9fff"),
])

# Extra palettes shared by every tier, so two rolls of the same rarity can look
# completely different instead of always cycling the same rainbow.
COLOR_THEMES = [
    ("#7dffd0", "#54d7ff", "#a06bff"),   # aurora
    ("#ffe08a", "#ff9f1c", "#d61f2b"),   # ember
    ("#b3f0ff", "#4fd1ff", "#2b5cff"),   # ocean
    ("#eaff6b", "#8fff3d", "#1fbf5a"),   # toxic
    ("#ffb3f0", "#c17bff", "#6f3dff"),   # royal
    ("#fffbe0", "#ffd166", "#ff8a00"),   # solar
    ("#e0c3ff", "#9b7bff", "#4a1f8f"),   # void
    ("#ffe6f0", "#ff8fb3", "#d61f5a"),   # rose
    ("#d6ffe6", "#5cffb3", "#0e9f5a"),   # emerald
    ("#ffd166", "#ff8f5c", "#ff4f8b"),   # sunset
    ("#c3d4ff", "#8f6bff", "#ff6bd6"),   # galaxy
    ("#ffffff", "#bff3ff", "#4a7dff"),   # ice
    ("#fffde6", "#ffdf6b", "#e0a800"),   # gold
    ("#ffd6a8", "#ff6b3d", "#a80e2b"),   # magma
    ("#d6fff8", "#3dffd6", "#3d7bff"),   # cyber
    ("#ffe6f5", "#ff9fd6", "#ff5ca8"),   # bubblegum
    ("#ffd6f5", "#ff8fd8", "#7d5cff"),   # orchid
    ("#d6fff0", "#54ffc4", "#0e8f6b"),   # seafoam
    ("#fff0d6", "#ffc46b", "#e05a1f"),   # peach
    ("#e6ecff", "#8fa8ff", "#3d4dff"),   # cobalt
    ("#f0e6ff", "#b38fff", "#5c1fbf"),   # amethyst
    ("#e6fff0", "#8fffc4", "#2fb88f"),   # mint
    ("#fff6d6", "#ffe066", "#d4a800"),   # honey
    ("#d6e6ff", "#5c8fff", "#1f3fbf"),   # sapphire
    ("#ffd6d6", "#ff7a7a", "#c41f3d"),   # crimson
    ("#d6ffe6", "#3dff8f", "#0b9f4f"),   # lime
    ("#ffd6e6", "#ff6b9d", "#a81f5a"),   # flamingo
    ("#e6f0ff", "#9fc4ff", "#5a6bff"),   # periwinkle
    ("#fff2d6", "#ffd98a", "#d48f1f"),   # amber
    ("#e0fff6", "#7affd4", "#19a89a"),   # aqua
    ("#f6e6ff", "#d9a8ff", "#8f3dff"),   # lavender
    ("#e6ffe6", "#b3ff8f", "#4fbf1f"),   # grass
    ("#ffd9e6", "#ff8fb3", "#d61f6b"),   # raspberry
    ("#d9f0ff", "#8fd4ff", "#2f6bff"),   # azure
    ("#fff0e6", "#ffc4a8", "#e06b3d"),   # coral
    ("#e6ffff", "#8ffff0", "#2fd4d4"),   # turquoise
    ("#ffe6ff", "#ff9fff", "#bf3dff"),   # magenta
    ("#e6f6ff", "#a8d4ff", "#5a8fff"),   # sky
    ("#f0fff0", "#c4ffa8", "#7abf2f"),   # pear
    ("#ffd6d6", "#ff9f5c", "#c44f1f"),   # rust
    ("#f0e6ff", "#b38fff", "#6b2fbf"),   # grape
]

# Extra palettes keep each tier's identity while making repeats feel fresh.
_TIER_PALETTE_EXTRAS = {
    "Lucky": [
        ("#f0fff0", "#c4ff8f", "#4fbf1f"),
        ("#e6ffd6", "#a8ff6b", "#2f9f3d"),
        ("#f6ffe6", "#d4ff9f", "#7ac41f"),
        ("#e0fff0", "#8fffc4", "#19a86b"),
        ("#f0ffe0", "#c9ff7a", "#6f9f1f"),
        ("#e6fff6", "#9fffd4", "#2fb88f"),
        ("#fafff0", "#dcffb3", "#8fbf3d"),
        ("#e0fff8", "#7fffe0", "#1fa89a"),
    ],
    "Blessed": [
        ("#f0f8ff", "#b3e0ff", "#4f8fff"),
        ("#e6f3ff", "#8fc4ff", "#2f6bff"),
        ("#f0f0ff", "#b3bfff", "#5a6bff"),
        ("#e0f6ff", "#9fd9ff", "#2f8fb8"),
        ("#f6f8ff", "#c3d4ff", "#6f7dff"),
        ("#e0f0ff", "#8fbfff", "#3d5cff"),
        ("#e6ffff", "#a8f0ff", "#2fb8d4"),
        ("#eef4ff", "#b3c9ff", "#4f6bda"),
    ],
    "Chosen": [
        ("#f6e6ff", "#c9a8ff", "#8a4fff"),
        ("#ffe6ff", "#e6a8ff", "#b34fd4"),
        ("#e6e0ff", "#b3a8ff", "#6f4fd4"),
        ("#ffe6f0", "#ffb3e6", "#d44fb3"),
        ("#f0e6ff", "#d4b3ff", "#9b5cff"),
        ("#ffe6f5", "#ff9fd6", "#a83dbf"),
        ("#e6e6ff", "#b3b3ff", "#5c5cda"),
        ("#f0e0ff", "#c48fff", "#7a2fbf"),
    ],
    "Divine": [
        ("#fff8e6", "#ffd9a8", "#ffb36b"),
        ("#fffff0", "#fff2c4", "#e6c41f"),
        ("#fffbe6", "#ffe6b3", "#ffcc4f"),
        ("#fff6d6", "#ffdf8a", "#e0a800"),
        ("#fffaf0", "#ffe9c4", "#ffb84f"),
        ("#fffde0", "#ffeaa8", "#d4a81f"),
        ("#fff4e6", "#ffd4a8", "#ff9f3d"),
        ("#fffdf6", "#fff0c4", "#e6b83d"),
    ],
    "Mythic": [
        ("#ffe6e6", "#ffa8a8", "#d44f4f"),
        ("#ffe0d6", "#ffb38f", "#e65c2f"),
        ("#ffd9e6", "#ff8fb3", "#c41f6b"),
        ("#fff0e6", "#ffc4a8", "#e67a4f"),
        ("#ffd6d6", "#ff7a7a", "#c41f3d"),
        ("#ffe6d6", "#ff9f6b", "#d43d1f"),
        ("#ffd9d9", "#ff8f7a", "#bf2f2f"),
        ("#fff0d6", "#ffc46b", "#e05a1f"),
    ],
    "Frostbound": [
        ("#ffffff", "#c4f0ff", "#5aa9ff"),
        ("#f0ffff", "#a8f0ff", "#3d9fd4"),
        ("#e6f0ff", "#a8c9ff", "#6f8fff"),
        ("#f6f0ff", "#d4c4ff", "#8f7aff"),
        ("#e0ffff", "#8ff0ff", "#2fb8c4"),
        ("#f0f8ff", "#b3d4ff", "#4f7dda"),
        ("#e6fff9", "#8fffe0", "#3dc2ff"),
        ("#f0f0ff", "#c3c9ff", "#6f7dff"),
    ],
    "Rainbow": [
        ("#ffc4e6", "#ffe6a8", "#a8ffd4"),
        ("#a8f0ff", "#ffb3f0", "#fff0a8"),
        ("#ffd6a8", "#a8ffd6", "#b3c4ff"),
        ("#e6ffa8", "#a8d4ff", "#ffb3d6"),
        ("#ffa8c4", "#a8ffe6", "#e6c4ff"),
        ("#c4fff0", "#ffc4a8", "#a8b3ff"),
        ("#fff0a8", "#ffa8f0", "#a8fff0"),
        ("#b3ffc4", "#c4a8ff", "#ffd6a8"),
        ("#ffb3a8", "#a8ff8f", "#a8d4ff"),
        ("#e6a8ff", "#a8fff0", "#ffe08a"),
    ],
    "Prismatic": [
        ("#ffffff", "#b3f0ff", "#ff8fd8"),
        ("#fff0ff", "#a8c4ff", "#ffb3a8"),
        ("#e6fff0", "#ffb3f0", "#8f8fff"),
        ("#f0f0ff", "#ffd1a8", "#a8ffd4"),
        ("#ffe6ff", "#8fe6ff", "#ffd166"),
        ("#f0ffff", "#d4a8ff", "#ff8fa8"),
        ("#ffffff", "#ffb3d1", "#8fffcf"),
        ("#e6f0ff", "#ffc4a8", "#c4a8ff"),
        ("#fff6e6", "#8ffff0", "#ff9fd6"),
        ("#f6e6ff", "#a8e6ff", "#ffe6a8"),
    ],
    "Ethereal": [
        ("#ffffff", "#d4c4ff", "#8f6bff"),
        ("#f0f0ff", "#c3d4ff", "#ff9fd6"),
        ("#e6f6ff", "#b3e0ff", "#c4a8ff"),
        ("#f6e6ff", "#d4b3ff", "#7a5cff"),
        ("#e6fff6", "#a8ffd4", "#8f8fff"),
        ("#ffe6f6", "#ffb3e0", "#a88fff"),
        ("#f0e6ff", "#c4a8ff", "#5c3dbf"),
        ("#e6f0ff", "#a8c4ff", "#d48fff"),
        ("#f6ffff", "#c4f0ff", "#9b7bff"),
        ("#fff0f6", "#e6c4ff", "#8f7aff"),
    ],
    "Infinity": [
        ("#ffffff", "#b3ffd6", "#5aa9ff"),
        ("#fff6e6", "#ffd1a8", "#a06bff"),
        ("#e6ffff", "#a8f0ff", "#ff8fd8"),
        ("#fff0ff", "#d4a8ff", "#8fe6ff"),
        ("#f0fff0", "#c4ffa8", "#ffd166"),
        ("#fff0e6", "#ffb3a8", "#8f8fff"),
        ("#e6f0ff", "#a8c4ff", "#ffb3f0"),
        ("#f6fff6", "#c4ffd4", "#7a9fff"),
        ("#fffde6", "#ffe6a8", "#ff9fd6"),
        ("#f0e6ff", "#c4b3ff", "#a8fff0"),
    ],
}
for _tier_name, _extra_palettes in _TIER_PALETTE_EXTRAS.items():
    TIER_PALETTES[_tier_name].extend(_extra_palettes)
del _TIER_PALETTE_EXTRAS, _tier_name, _extra_palettes

# Rainbow is a rare bonus for the top tiers, not the default look.
RAINBOW_CHANCE = {"Rainbow": 1.0, "Prismatic": 0.30, "Ethereal": 0.20, "Infinity": 0.12}

# --- upgrades ----------------------------------------------------------------
UPGRADES = {
    "luck":          {"name": "🍀 Luck Charm", "desc": "Bigger, luckier rolls (+0.05 luck curve).", "base": 45, "growth": 1.78, "max": None},
    "autoroll":      {"name": "⚡ Auto Roller", "desc": "Buy once to unlock automatic rolls every 5s.", "base": 1_200, "growth": 2.0, "max": 1},
    "autospeed":     {"name": "🏃 Auto Speed", "desc": "Auto Roller is 15% faster per level.", "base": 220, "growth": 1.78, "max": 12},
    "fastroll":      {"name": "⚡ Fast Roll", "desc": "Buy once to unlock the FAST toggle — skips the whole dice scene.", "base": 2_500, "growth": 2.0, "max": 1},
    "multi":         {"name": "✖️ Multi Roll", "desc": "+1 result per ROLL click per level. Each level also adds +10% LP.", "base": 2_000, "growth": 2.40, "max": None},
    "fortune":       {"name": "💎 Fortune", "desc": "+8% Luck Points earned per level.", "base": 180, "growth": 1.94, "max": None},
    "crit":          {"name": "🎯 Crit Luck", "desc": "+1.2% chance per level that a roll is a critical hit (max 60%).", "base": 400, "growth": 2.04, "max": 40},
    "critpower":     {"name": "💥 Crit Power", "desc": "Critical hits multiply rolls by +4× per level (starts at ×8).", "base": 5_000, "growth": 2.22, "max": 20},
    "multibonus":    {"name": "🎲 Multi Bonus", "desc": "+6% LP per extra die per level. Multi Roll gets much richer.", "base": 3_000, "growth": 2.08, "max": 25},
    "autoluck":      {"name": "🌙 Auto Luck", "desc": "Auto rolls gain +0.035 luck curve per level. Requires Auto Roller.", "base": 7_000, "growth": 2.12, "max": 20},
    "tierfloor":     {"name": "🎖 Tier Floor", "desc": "0.18% chance per level to turn any roll into at least a Mythic (50K).", "base": 45_000, "growth": 2.18, "max": 40},
    "goldcrit":      {"name": "✨ Golden Crit", "desc": "+22% LP from critical hits per level.", "base": 4_500, "growth": 2.12, "max": 20},
    "combo":         {"name": "🔥 Combo", "desc": "Consecutive rolls add a diminishing LP bonus (+0.4% per level per chain step, max +75%).", "base": 3_500, "growth": 2.02, "max": 30},
    "overclock":     {"name": "🚀 Overclock", "desc": "Auto interval ×0.87 per level (down to 0.18s). Requires Auto Roller.", "base": 14_000, "growth": 2.22, "max": 25},
    "rebirthmastery":{"name": "🌟 Rebirth Mastery", "desc": "+10% permanent rebirth luck per level.", "base": 55_000, "growth": 2.36, "max": 20},
    "jackpot":       {"name": "🎰 Jackpot", "desc": "0.15% chance per level for a ×100 jackpot roll.", "base": 90_000, "growth": 2.32, "max": 25},
    "starfortune":   {"name": "🌠 Star Fortune", "desc": "Rolls of 20K+ earn +8% LP per level.", "base": 10_000, "growth": 2.08, "max": 20},
}
UPGRADE_GROUPS = (
    ("CORE LUCK", ("luck", "fortune", "crit", "critpower", "fastroll")),
    ("AUTOMATION", ("autoroll", "autospeed", "overclock", "autoluck")),
    ("MULTI & COMBO", ("multi", "multibonus", "combo", "starfortune")),
    ("PRESTIGE", ("tierfloor", "goldcrit", "jackpot", "rebirthmastery")),
)
UPGRADE_ORDER = [key for _group, _keys in UPGRADE_GROUPS for key in _keys]

STAR_MIN = 20_000          # spinning star appears at 20k+
NAME_TWO = 50_000          # 50k+: name builds 2 letters at a time
NAME_ONE = 500_000         # 500k+: name builds 1 letter at a time
MAX_EXACT_DIGITS = 10_000  # keep normal numbers as ints; bigger values use Decimal
LEADERBOARD_SIZE = 10      # rows shown on the personal and world boards
USERNAME_MAX = 20

# --- public leaderboard ------------------------------------------------------
# dreamlo is a free, no-signup leaderboard service. This board is already
# created for Roll for Luck; the public id is safe to share and the write id
# only lets the game publish, replace and delete scores.
PUBLIC_BOARD_ENABLED = True
PUBLIC_BOARD_PUBLIC = "6b1079418f40bba050841649"
PUBLIC_BOARD_PRIVATE = "VX0eTqz_8Eeqdhifgip8QAOzduQok-ak6saFiQv8mhCw"
PUBLIC_BOARD_PAGE = f"http://dreamlo.com/lb/{PUBLIC_BOARD_PUBLIC}"
PUBLIC_BOARD_READ = f"http://dreamlo.com/lb/{PUBLIC_BOARD_PUBLIC}/json"
PUBLIC_BOARD_WRITE = f"http://dreamlo.com/lb/{PUBLIC_BOARD_PRIVATE}"
PUBLIC_BOARD_CLEAR = f"{PUBLIC_BOARD_WRITE}/clear"
PUBLIC_TAG = "RFL2"
PUBLIC_LEGACY_TAG = "RFL1"
PUBLIC_RESET_TAG = "RFLRESET"
PUBLIC_RESET_NAME = "__rfl_reset__"
PUBLIC_SCORE_SCALE = 1_000_000
PUBLIC_SCORE_CAP = 9_000_000_000_000_000_000
# A season offset keeps the newest season's entries above older seasons on the
# score-sorted service. Within one season the log score still decides ranking.
PUBLIC_SEASON_STEP = 1_000_000_000_000_000
PUBLIC_REFRESH_SECONDS = 45
PUBLIC_PUBLISH_SECONDS = 20
PUBLIC_META_SECONDS = 90

# --- private cloud saves -----------------------------------------------------
# Full save files are much larger than dreamlo's text field can hold, so they
# live in a claimed MantleDB namespace. The namespace is unguessable, reads and
# writes require the key below, and the public leaderboard never sees these
# records. The admin panel can list, edit, delete and globally reset them.
CLOUD_SAVES_ENABLED = True
CLOUD_BASE = "https://mantledb.sh/v2"
CLOUD_NAMESPACE = "rfl-2f351db9187a4d68d132"
CLOUD_KEY = "58c3723a41df23687376d3f8a13e6605a563e62f11e0439d3f417ed6ac8b17bf"
CLOUD_PLAYER_ROOT = "players"
CLOUD_META_PATH = "meta/state"
CLOUD_SCHEMA = 1
CLOUD_SYNC_SECONDS = 25
CLOUD_REFRESH_SECONDS = 90
CLOUD_REQUEST_TIMEOUT = 12

# Decimal exponents are cheap, so give the game room for numbers far past
# anything a player can realistically reach. The headroom below the limit is
# used for crit multiplication and other small arithmetic.
DECIMAL_EXP_LIMIT = 999_999_999_999_999
_getctx = getcontext()
_getctx.Emax = DECIMAL_EXP_LIMIT
_getctx.Emin = -DECIMAL_EXP_LIMIT

LUCK_NAMES = {
    "Lucky": ["Pocket Pebble", "Lucky Sneeze", "Clover Tickle", "Penny Find",
              "Rabbit's Foot", "Lucky Puddle", "Four-Leaf Fumble", "Copper Wink",
              "Horseshoe Hop", "Dice Goblin", "Wishbone Snap", "Lucky Sock",
              "Bright Side", "Small Fortune", "Coin Flip", "Charm Bracelet"],
    "Blessed": ["Blue Moon", "Wishing Coin", "Shooting Spark", "Blessed Breeze",
                "Angel's Wink", "Silver Lining", "Halo Hum", "Chapel Bell",
                "Sky Feather", "Star Blessing", "Gentle Tide", "Lucky Prayer",
                "Cloud Nine", "Seraph Song", "Dawn Chorus", "Holy Roll"],
    "Chosen": ["Chosen One", "Violet Omen", "Fate's Wink", "Star Marked",
               "Purple Comet", "Destiny's Nudge", "Oracle's Glance", "Thread of Fate",
               "Amethyst Sign", "Prophecy Piece", "Cosmic Nod", "Chosen Path",
               "Rune of Luck", "Twilight Pact", "Seer's Smile", "Fate String"],
    "Divine": ["Halo Glow", "Divine Choir", "Golden Hymn", "Sunforged Luck",
               "Heaven's Coin", "Seraph's Smile", "Radiant Vow", "Celestial Crown",
               "Golden Halo", "Sanctum Light", "Miracle Bloom", "Angelic Chime",
               "Sunlit Prayer", "Sacred Spark", "Glory Beam", "Eden's Echo"],
    "Mythic": ["Crimson Comet", "Dragon's Breath", "Blood Moon", "Phoenix Drop",
               "Titan's Gift", "Scarlet Storm", "Ember Crown", "Wyrm's Hoard",
               "Inferno Kiss", "Hydra's Luck", "Ruby Roar", "Fireborn Fate",
               "Molten Star", "Dragonheart", "Blazing Omen", "Cinder Throne"],
    "Frostbound": ["Frozen Crown", "Aurora Shard", "Glacier Heart", "Winter's Kiss",
                   "Cryo Halo", "Permafrost Gem", "Snowfall Wish", "Icebloom",
                   "Frostlight", "Frozen Star", "Boreal Hush", "Diamond Snow",
                   "Glacier Song", "Winter Crown", "Polar Spark", "Frozen Fate"],
    "Rainbow": ["Chromatic Wish", "Prism Rain", "Rainbow Road", "Sevenfold Luck",
                "Spectrum Song", "Kaleido Star", "Colorstorm", "Prism Break",
                "Rainbow Serpent", "Spectrum Bloom", "Paint the Sky",
                "Iridescent Dream", "Vivid Fortune", "Chroma Cascade",
                "Rainbow Vein", "Hue Shift"],
    "Prismatic": ["Prismatic Storm", "Diamond Aurora", "Spectrum Tsunami",
                  "Facet of Fate", "Luminous Fracture", "Chrome Mirage",
                  "Crystal Prism", "Refraction", "Opal Skies", "Diamond Rain",
                  "Kaleidoscope", "Light Split", "Faceted Star", "Rainbow Glass",
                  "Prism Crown", "Spectral Gem"],
    "Ethereal": ["Ethereal Bloom", "Ghostlight", "Void Petal", "Phantom Halo",
                 "Soul Spark", "Astral Whisper", "Spirit Veil", "Dreamlight",
                 "Spectral Tide", "Wraith's Wish", "Nebula Breath", "Soulfire",
                 "Astral Bloom", "Ghost Star", "Phantom Luck", "Dreamweave"],
    "Infinity": ["The Endless Roll", "One in Everything", "Beyond Chance",
                 "Infinity ∞", "The Final Star", "Everything, Everywhere",
                 "Ouroboros", "Limitless", "The Last Number", "Alpha and Omega",
                 "Forever Falling", "Infinite Jest", "The Great Maybe",
                 "All Possibility", "End of Luck", "The Unbounded"],
}


# --- seasons, owner key and player identity ----------------------------------
def season_index(now=None):
    current = time.time() if now is None else float(now)
    return max(0, int((current - SEASON_ANCHOR) // SEASON_SECONDS))


def season_bounds(now=None):
    current = time.time() if now is None else float(now)
    index = season_index(current)
    start = SEASON_ANCHOR + index * SEASON_SECONDS
    return index, start, start + SEASON_SECONDS


def season_banner(now=None):
    current = time.time() if now is None else float(now)
    index, _, end = season_bounds(current)
    days = max(0, int(math.ceil((end - current) / 86400.0)))
    date = time.strftime("%b %d, %Y", time.localtime(end)).upper()
    return f"SEASON {index + 1}  ·  NEXT RESET {date}  ·  {days} DAYS"


def season_date_text(ts):
    return time.strftime("%b %d, %Y", time.localtime(ts))


def generate_owner_password(length=36):
    """Create a strong, mixed-class password for the local owner file."""
    alphabet = (string.ascii_letters + string.digits
                + "!@#$%^&*()-_=+[]{};:,.?")
    required = [
        secrets.choice(string.ascii_lowercase),
        secrets.choice(string.ascii_uppercase),
        secrets.choice(string.digits),
        secrets.choice("!@#$%^&*()-_=+[]{};:,.?"),
    ]
    rest = [secrets.choice(alphabet) for _ in range(max(8, length - len(required)))]
    chars = required + rest
    secrets.SystemRandom().shuffle(chars)
    return "".join(chars)


def read_owner_password(path=None):
    path = path or OWNER_PASSWORD_PATH
    try:
        with open(path, "r", encoding="utf-8") as f:
            for line in f:
                line = line.strip()
                if line and not line.startswith("#"):
                    return line
    except OSError:
        return ""
    return ""


def ensure_owner_password(path=None):
    """Return the owner password, creating the local file if needed."""
    path = path or OWNER_PASSWORD_PATH
    existing = read_owner_password(path)
    if existing:
        return existing
    password = generate_owner_password()
    try:
        parent = os.path.dirname(path)
        if parent:
            os.makedirs(parent, exist_ok=True)
        with open(path, "w", encoding="utf-8") as f:
            f.write("# Roll for Luck - owner password\n")
            f.write("# Keep this file private. Only this password unlocks the\n")
            f.write("# OWNER tab, cloud manager and global reset.\n")
            f.write(password + "\n")
        try:
            os.chmod(path, 0o600)
        except OSError:
            pass
    except OSError:
        return ""
    return password


def owner_password_matches(candidate, path=None):
    expected = read_owner_password(path)
    if not expected:
        return False
    return hmac.compare_digest(str(candidate or "").strip().encode("utf-8"),
                               expected.encode("utf-8"))


def new_public_owner():
    return secrets.token_hex(6)


def default_state():
    return {
        "lp": 0,
        "total_lp": 0,
        "rolls": 0,
        "best": 0,
        "upgrades": {k: 0 for k in UPGRADES},
        "index": {t["name"]: {"count": 0, "best": 0} for t in TIERS},
        "rebirths": 0,
        "username": "Player",
        "leaderboard": [],
        "admin_used": False,
        "public_on": True,
        "public_best": 0,
        "public_name": "",
        "public_key": "",
        "public_owner": "",
        "public_season": season_index(),
        "last_reset_epoch": 0,
        "cloud_synced_epoch": 0,
        "cloud_local_epoch": 0,
        "fast": False,
        "auto_on": False,
        "star_spin": True,
        "sound": True,
        "music_volume": DEFAULT_MUSIC_VOLUME,
        "sfx_volume": DEFAULT_SFX_VOLUME,
        "music_track": 0,
        "color_mode": "random",
        "star_style": "auto",
        "bg_style": "galaxy",
    }


# --- small helpers -----------------------------------------------------------
_UNITS = [
    "K", "M", "B", "T", "Qa", "Qi", "Sx", "Sp", "Oc", "No", "Dc",
    # short-scale -illion names beyond decillion
    "Ud", "Dd", "Td", "Qad", "Qid", "Sxd", "Spd", "Od", "Nd", "Vg",
    "Uvg", "Dvg", "Tvg", "Qavg", "Qivg", "Sxvg", "Spvg", "Ocvg", "Novg",
    "Tg", "Utg", "Dtg",
]
_UNIT_POWERS = {unit.upper(): 3 * (i + 1) for i, unit in enumerate(_UNITS)}


def state_from_mapping(data):
    """Validate a save mapping from disk or the cloud into a full state."""
    st = default_state()
    if not isinstance(data, dict):
        return st
    for key in ("lp", "total_lp", "best"):
        if key in data:
            st[key] = _coerce_number(data[key])
    for key in ("rolls", "rebirths"):
        if key in data:
            st[key] = _coerce_int(data[key])
    if isinstance(data.get("fast"), bool):
        st["fast"] = data["fast"]
    for key in ("star_spin", "sound", "auto_on"):
        if isinstance(data.get(key), bool):
            st[key] = data[key]
    for key, default in (("music_volume", DEFAULT_MUSIC_VOLUME),
                         ("sfx_volume", DEFAULT_SFX_VOLUME)):
        if key in data:
            st[key] = max(0, min(100, _coerce_int(data[key], default)))
    if "music_track" in data:
        st["music_track"] = max(
            0, min(len(MUSIC_TRACKS) - 1,
                   _coerce_int(data["music_track"], 0)))
    if data.get("color_mode") in ("random", "tier", "rainbow"):
        st["color_mode"] = data["color_mode"]
    if data.get("star_style") in ("auto",) + STAR_STYLES:
        st["star_style"] = data["star_style"]
    if data.get("bg_style") in BACKGROUNDS:
        st["bg_style"] = data["bg_style"]
    if isinstance(data.get("admin_used"), bool):
        st["admin_used"] = data["admin_used"]
    if isinstance(data.get("public_on"), bool):
        st["public_on"] = data["public_on"]
    if "public_best" in data:
        st["public_best"] = _coerce_number(data["public_best"])
    if isinstance(data.get("public_name"), str):
        st["public_name"] = " ".join(data["public_name"].split())[:USERNAME_MAX + 16]
    if isinstance(data.get("public_key"), str):
        st["public_key"] = public_safe_key(data["public_key"])
    if isinstance(data.get("public_owner"), str):
        st["public_owner"] = "".join(
            ch for ch in data["public_owner"] if ch.isalnum())[:12]
    if "public_season" in data:
        st["public_season"] = max(0, _coerce_int(data["public_season"]))
    if "last_reset_epoch" in data:
        st["last_reset_epoch"] = max(0, _coerce_int(data["last_reset_epoch"]))
    for key in ("cloud_synced_epoch", "cloud_local_epoch"):
        if key in data:
            st[key] = max(0, _coerce_int(data[key]))
    name = data.get("username")
    if isinstance(name, str):
        name = public_safe_name(name)
        if name:
            st["username"] = name
    if isinstance(data.get("upgrades"), dict):
        for key in UPGRADES:
            val = data["upgrades"].get(key)
            if isinstance(val, (int, float, str)):
                st["upgrades"][key] = _coerce_int(val)
        # migrate the old save format if needed
        if not st["upgrades"]["autoroll"] and data["upgrades"].get("auto"):
            st["upgrades"]["autoroll"] = 1
        # a stale fast flag must not skip animations before Fast Roll is bought
        if st["fast"] and st["upgrades"]["fastroll"] <= 0:
            st["fast"] = False
    if isinstance(data.get("index"), dict):
        for tier in TIERS:
            cell = data["index"].get(tier["name"])
            if isinstance(cell, dict):
                st["index"][tier["name"]]["count"] = _coerce_int(cell.get("count", 0))
                st["index"][tier["name"]]["best"] = _coerce_number(cell.get("best", 0))
    raw_board = data.get("leaderboard")
    if isinstance(raw_board, list):
        entries = []
        for item in raw_board[:LEADERBOARD_SIZE * 3]:
            if not isinstance(item, dict):
                continue
            value = _coerce_number(item.get("val"))
            if value <= 0:
                continue
            tier = _coerce_int(item.get("tier"))
            tier = max(0, min(tier, len(TIERS) - 1))
            try:
                when = float(item.get("when", 0) or 0)
            except (TypeError, ValueError, OverflowError):
                when = 0.0
            entries.append({"val": value, "tier": tier,
                            "crit": bool(item.get("crit")),
                            "jackpot": bool(item.get("jackpot")),
                            "when": when})
        entries.sort(key=lambda e: (e["val"], e["crit"]), reverse=True)
        st["leaderboard"] = entries[:LEADERBOARD_SIZE]
    return st


def _sci_number(n):
    """Format a huge number as scientific notation without float overflow."""
    d = n if isinstance(n, Decimal) else Decimal(n)
    if d == 0:
        return "0"
    sign = "-" if d < 0 else ""
    d = abs(d)
    exponent = d.adjusted()
    with localcontext() as ctx:
        ctx.prec = 18
        ctx.Emax = DECIMAL_EXP_LIMIT
        ctx.Emin = -DECIMAL_EXP_LIMIT
        mantissa = d.scaleb(-exponent)
        s = f"{mantissa:.2f}"
    if s.startswith("10"):
        exponent += 1
        s = "1"
    s = s.rstrip("0").rstrip(".")
    return f"{sign}{s}e+{exponent}"


def number_from_log10(log10_value):
    """Build a value from its base-10 logarithm.

    Normal rolls stay ordinary ints. Very large rolls become Decimals so the
    game can keep going without allocating millions of digits.
    """
    if log10_value <= 0:
        return 1
    # Keep a little headroom so formatting and the x10 crit can never push the
    # Decimal exponent past the global context limit.
    log10_value = min(log10_value, DECIMAL_EXP_LIMIT - 100)
    exponent = int(math.floor(log10_value))
    mantissa = 10.0 ** (log10_value - exponent)
    if exponent < 300:
        return int(mantissa * (10 ** exponent))
    with localcontext() as ctx:
        ctx.prec = 18
        ctx.Emax = DECIMAL_EXP_LIMIT
        ctx.Emin = -DECIMAL_EXP_LIMIT
        return Decimal(mantissa) * (Decimal(10) ** exponent)


def fmt_number(n):
    """Compact-ish number formatting: 1234 -> 1.2K, 1e33 -> 1Dc."""
    try:
        d = n if isinstance(n, Decimal) else Decimal(n)
    except (ValueError, OverflowError, TypeError):
        return str(n)
    if not d.is_finite():
        return str(n)
    if d < 0:
        return "-" + fmt_number(-d)
    if d < 1000:
        return f"{int(d):,}"
    # Pick the unit from the decimal magnitude. This also handles values
    # beyond the named units by falling back to scientific notation.
    adjusted = d.adjusted()
    exp = (adjusted // 3) * 3
    idx = exp // 3 - 1
    if idx >= len(_UNITS):
        return _sci_number(d)
    with localcontext() as ctx:
        ctx.prec = 18
        ctx.Emax = DECIMAL_EXP_LIMIT
        ctx.Emin = -DECIMAL_EXP_LIMIT
        scaled = d.scaleb(-exp)
    if scaled >= 100:
        s = f"{scaled:.0f}"
        if s == "1000":
            idx += 1
            if idx >= len(_UNITS):
                return _sci_number(d)
            return "1" + _UNITS[idx]
    elif scaled >= 10:
        s = f"{scaled:.1f}"
    else:
        s = f"{scaled:.2f}"
    s = s.rstrip("0").rstrip(".")
    return s + _UNITS[idx]


def _number_result(value):
    """Keep manageable values as ints; leave giant ones as compact Decimals."""
    if not value.is_finite() or value != value.to_integral_value():
        raise ValueError("must be a whole number")
    value = value.to_integral_value()
    if value.adjusted() >= MAX_EXACT_DIGITS:
        return value
    return int(value)


def parse_number(text):
    """Parse a raw or compact number: '1234', '1,234', '22Qi', '1.5Qa', '1e300'."""
    s = str(text).strip().lower().replace(",", "").replace("_", "").replace(" ", "")
    if not s:
        raise ValueError("empty number")
    if "e" in s:
        try:
            value = Decimal(s)
        except (InvalidOperation, ValueError):
            raise ValueError("invalid number") from None
        return _number_result(value)
    i = len(s)
    while i > 0 and s[i - 1].isalpha():
        i -= 1
    number, suffix = s[:i], s[i:].upper()
    if not number or (suffix and suffix not in _UNIT_POWERS):
        raise ValueError("invalid number")
    try:
        value = Decimal(number) * (Decimal(10) ** _UNIT_POWERS.get(suffix, 0))
    except (InvalidOperation, ValueError):
        raise ValueError("invalid number") from None
    return _number_result(value)


def _coerce_number(value, default=0):
    """Load a saved number, including values serialized as Decimal strings."""
    if isinstance(value, bool):
        return default
    if isinstance(value, (int, Decimal)):
        try:
            return max(0, value)
        except (InvalidOperation, TypeError):
            return default
    if isinstance(value, float):
        if not math.isfinite(value):
            return default
        if abs(value) < 1e18:
            return max(0, int(value))
        return Decimal(str(value))
    if isinstance(value, str):
        try:
            return parse_number(value)
        except ValueError:
            return default
    return default


def _coerce_int(value, default=0):
    """Load an integer stat, preserving admin-sized Decimals exactly."""
    n = _coerce_number(value, default)
    if isinstance(n, Decimal):
        if n > 10 ** 18:
            return n.to_integral_value(rounding=ROUND_FLOOR)
        return int(n)
    try:
        return int(n)
    except (OverflowError, ValueError, TypeError):
        return default


def _json_default(value):
    if isinstance(value, Decimal):
        return str(value)
    raise TypeError(f"Object of type {type(value).__name__} is not JSON serializable")


def _cloud_safe_value(value):
    """Copy a save for the cloud, storing giant integers as strings.

    MantleDB parses JSON numbers with ordinary 64-bit limits, so a 500-digit
    best roll becomes null if it is uploaded as a raw number. Strings survive
    intact and state_from_mapping already knows how to read them back.
    """
    if isinstance(value, bool):
        return value
    if isinstance(value, Decimal):
        return str(value)
    if isinstance(value, int):
        return value if abs(value) <= 2 ** 53 else str(value)
    if isinstance(value, dict):
        return {str(key): _cloud_safe_value(item)
                for key, item in value.items()}
    if isinstance(value, (list, tuple)):
        return [_cloud_safe_value(item) for item in value]
    return value


# --- public leaderboard helpers ---------------------------------------------
def public_safe_name(name):
    """Make a name safe for the leaderboard URL without changing its look."""
    text = " ".join(str(name or "").split())[:USERNAME_MAX]
    for ch in "*/?#|\\~":
        text = text.replace(ch, "")
    text = text.strip()
    if text.casefold() == PUBLIC_RESET_NAME:
        text = "Player"
    return text or "Player"


def public_entry_key(name, owner):
    """Unique hosted entry key; the display name stays clean."""
    token = "".join(ch for ch in str(owner or "") if ch.isalnum())[:8]
    base = public_safe_name(name)
    if not token:
        return base
    return f"{base}~{token}"


def public_base_name(entry_name):
    """Recover the visible player name from a unique board key."""
    raw = " ".join(str(entry_name or "").split())
    if "~" in raw:
        base, token = raw.rsplit("~", 1)
        if 6 <= len(token) <= 16 and all(c in "0123456789abcdef" for c in token.lower()):
            return base or "Player"
    return raw or "Player"


def public_safe_key(key):
    """Sanitise a hosted entry key while preserving its ~owner token."""
    text = " ".join(str(key or "").split())[:USERNAME_MAX + 16]
    for ch in "*/?#|\\":
        text = text.replace(ch, "")
    return text.strip() or "Player"


def public_rank_score(value):
    """Turn any roll into a sortable integer for the hosted board.

    The service only accepts whole-number scores and stores large values as
    text. A logarithmic score keeps ordering exact without ever overflowing,
    while the original formatted roll travels in the text field.
    """
    number = _coerce_number(value)
    try:
        if number <= 0:
            return 0
        d = number if isinstance(number, Decimal) else Decimal(number)
        if not d.is_finite():
            return 0
        with localcontext() as ctx:
            ctx.prec = 16
            ctx.Emax = DECIMAL_EXP_LIMIT
            ctx.Emin = -DECIMAL_EXP_LIMIT
            log10_value = d.log10()
        score = int(log10_value * PUBLIC_SCORE_SCALE)
    except (ArithmeticError, InvalidOperation, TypeError, ValueError):
        return 0
    return max(0, min(score, PUBLIC_SCORE_CAP))


def public_board_score(value, season=None):
    """Season-prefixed score so old seasons cannot crowd out the new one."""
    season = season_index() if season is None else max(0, int(season))
    rank = min(public_rank_score(value), PUBLIC_SEASON_STEP - 1)
    return max(0, min(season * PUBLIC_SEASON_STEP + rank, PUBLIC_SCORE_CAP))


def encode_public_score(value, tier, crit=False, owner="", season=None):
    """Encode the visible roll, tier, season and unique owner token."""
    tier = max(0, min(int(tier), len(TIERS) - 1))
    season = season_index() if season is None else max(0, int(season))
    owner = "".join(ch for ch in str(owner or "") if ch.isalnum())[:12]
    display = "1 in " + fmt_number(value)
    return (f"{PUBLIC_TAG}|{season}|{tier}|{1 if crit else 0}"
            f"|{owner}|{display[:64]}")


def decode_public_score(text):
    """Decode one hosted text field; return None for unrelated junk."""
    raw = str(text or "").strip()
    if raw.startswith(PUBLIC_TAG + "|"):
        parts = raw.split("|", 5)
        if len(parts) != 6:
            return None
        try:
            season = int(parts[1])
            tier = int(parts[2])
        except (TypeError, ValueError):
            return None
        if season < 0 or not 0 <= tier < len(TIERS):
            return None
        crit = parts[3].strip().lower() in ("1", "true", "yes")
        owner = "".join(ch for ch in parts[4].strip() if ch.isalnum())[:12]
        display = " ".join(parts[5].split())[:64]
        if not display:
            return None
        return {"season": season, "tier": tier, "crit": crit,
                "owner": owner, "display": display}
    if raw.startswith(PUBLIC_LEGACY_TAG + "|"):
        parts = raw.split("|", 3)
        if len(parts) != 4:
            return None
        try:
            tier = int(parts[1])
        except (TypeError, ValueError):
            return None
        if not 0 <= tier < len(TIERS):
            return None
        crit = parts[2].strip().lower() in ("1", "true", "yes")
        display = " ".join(parts[3].split())[:64]
        if not display:
            return None
        return {"season": None, "tier": tier, "crit": crit,
                "owner": "", "display": display}
    # Old-style plain text is accepted only if it is actually a number.
    if raw and len(raw) <= 64:
        try:
            parse_number(raw)
        except (ValueError, TypeError):
            return None
        return {"season": None, "tier": 0, "crit": False,
                "owner": "", "display": raw}
    return None


def _public_raw_entries(payload):
    if not isinstance(payload, dict):
        return []
    node = payload.get("dreamlo")
    if not isinstance(node, dict):
        return []
    board = node.get("leaderboard")
    if not isinstance(board, dict):
        return []
    raw_entries = board.get("entry")
    if isinstance(raw_entries, dict):
        raw_entries = [raw_entries]
    if not isinstance(raw_entries, list):
        return []
    return raw_entries[:100]


def _public_entry_time(item):
    raw = str(item.get("date", "") or "").strip()
    for fmt in ("%m/%d/%Y %I:%M:%S %p", "%m/%d/%Y %H:%M:%S"):
        try:
            return datetime.strptime(raw, fmt).timestamp()
        except (TypeError, ValueError, OverflowError, OSError):
            continue
    return 0.0


def parse_public_board(payload):
    """Read dreamlo's JSON defensively and return every valid known roll."""
    entries = []
    for item in _public_raw_entries(payload):
        if not isinstance(item, dict):
            continue
        raw_name = " ".join(str(item.get("name", "")).split())[:40]
        if raw_name.casefold() == PUBLIC_RESET_NAME:
            continue
        name = public_base_name(raw_name)
        try:
            score = int(str(item.get("score", "0")).strip()[:30] or "0")
        except (TypeError, ValueError):
            score = 0
        decoded = decode_public_score(item.get("text"))
        if decoded is None:
            continue
        entries.append({
            "key": raw_name or "Player",
            "name": name,
            "score": score,
            "season": decoded["season"],
            "owner": decoded["owner"],
            "tier": decoded["tier"],
            "crit": decoded["crit"],
            "display": decoded["display"],
            "when": _public_entry_time(item),
        })
    entries.sort(key=lambda e: (e["score"], e["crit"]), reverse=True)
    return entries


def encode_reset_marker(epoch, nonce):
    return f"{PUBLIC_RESET_TAG}|{int(epoch)}|{str(nonce)[:64]}"


def find_reset_marker(payload):
    """Return the newest owner reset marker from a dreamlo payload."""
    best = None
    for item in _public_raw_entries(payload):
        if not isinstance(item, dict):
            continue
        raw_name = str(item.get("name", "") or "")
        raw_text = str(item.get("text", "") or "").strip()
        if raw_name.casefold() != PUBLIC_RESET_NAME and not raw_text.startswith(
                PUBLIC_RESET_TAG + "|"):
            continue
        parts = raw_text.split("|", 2)
        if len(parts) != 3 or parts[0] != PUBLIC_RESET_TAG:
            continue
        try:
            epoch = int(float(parts[1]))
        except (TypeError, ValueError, OverflowError):
            continue
        marker = {"epoch": epoch, "nonce": " ".join(parts[2].split())[:64]}
        if best is None or marker["epoch"] > best["epoch"]:
            best = marker
    return best


def hsv_hex(h, s=0.85, v=1.0):
    r, g, b = colorsys.hsv_to_rgb(h % 1.0, s, v)
    return f"#{int(r * 255):02x}{int(g * 255):02x}{int(b * 255):02x}"


def _generated_color_themes():
    """Build a huge, evenly-spaced family of vivid three-colour themes."""
    themes = []
    steps = 78
    for step in range(steps):
        hue = step / steps
        themes.extend([
            # Bright complementary / triadic pairs.
            (hsv_hex(hue, 0.82, 1.0), hsv_hex(hue + 0.08, 0.65, 1.0),
             hsv_hex(hue + 0.50, 0.88, 0.95)),
            (hsv_hex(hue, 0.55, 1.0), hsv_hex(hue + 1 / 3, 0.72, 1.0),
             hsv_hex(hue + 2 / 3, 0.90, 0.95)),
            (hsv_hex(hue, 0.90, 0.85), hsv_hex(hue + 0.12, 0.85, 1.0),
             hsv_hex(hue + 0.24, 0.70, 1.0)),
            # Pastel, neon, sunset and ice families.
            (hsv_hex(hue, 0.24, 1.0), hsv_hex(hue + 0.16, 0.38, 1.0),
             hsv_hex(hue + 0.50, 0.55, 1.0)),
            (hsv_hex(hue, 1.0, 1.0), hsv_hex(hue + 0.04, 1.0, 0.92),
             hsv_hex(hue + 0.50, 1.0, 0.82)),
            (hsv_hex(hue, 0.78, 1.0), hsv_hex(hue + 0.09, 0.95, 0.95),
             hsv_hex(hue + 0.18, 0.70, 1.0)),
            (hsv_hex(hue, 0.30, 1.0), hsv_hex(hue - 0.12, 0.55, 1.0),
             hsv_hex(hue - 0.30, 0.80, 0.95)),
            (hsv_hex(hue, 0.88, 0.72), hsv_hex(hue + 0.10, 0.70, 1.0),
             hsv_hex(hue + 0.50, 0.65, 1.0)),
            # Split-complement and same-hue value ramps.
            (hsv_hex(hue, 0.70, 1.0), hsv_hex(hue + 0.42, 0.78, 1.0),
             hsv_hex(hue + 0.58, 0.62, 1.0)),
            (hsv_hex(hue, 0.62, 0.72), hsv_hex(hue, 0.55, 0.90),
             hsv_hex(hue, 0.45, 1.0)),
        ])
    return themes


# 40 hand-picked themes + 780 generated ones = 820 shared palettes.
COLOR_THEMES.extend(_generated_color_themes())


def lerp_color(c1, c2, t):
    c1 = c1.lstrip("#")
    c2 = c2.lstrip("#")
    r1, g1, b1 = (int(c1[i:i + 2], 16) for i in (0, 2, 4))
    r2, g2, b2 = (int(c2[i:i + 2], 16) for i in (0, 2, 4))
    return f"#{int(r1 + (r2 - r1) * t):02x}{int(g1 + (g2 - g1) * t):02x}{int(b1 + (b2 - b1) * t):02x}"


def gradient_color(stops, f):
    """Sample a multi-stop gradient at 0.0..1.0."""
    if not stops:
        return "#ffffff"
    if len(stops) == 1:
        return stops[0]
    f = max(0.0, min(1.0, f))
    pos = f * (len(stops) - 1)
    i = min(int(pos), len(stops) - 2)
    return lerp_color(stops[i], stops[i + 1], pos - i)


def ease_out_cubic(t):
    return 1.0 - (1.0 - t) ** 3


def ease_in_cubic(t):
    return t ** 3


def ease_in_out_cubic(t):
    if t < 0.5:
        return 4.0 * t ** 3
    return 1.0 - ((-2.0 * t + 2.0) ** 3) / 2.0


def ease_out_back(t, overshoot=1.70158):
    """Ease out with a small overshoot, for springy landings."""
    t = max(0.0, min(1.0, t)) - 1.0
    return 1.0 + (overshoot + 1.0) * t ** 3 + overshoot * t ** 2


def clamp01(value):
    return max(0.0, min(1.0, value))


def star_points(cx, cy, outer, inner, rotation=0.0, points=5):
    pts = []
    for i in range(points * 2):
        radius = outer if i % 2 == 0 else inner
        angle = rotation + i * math.pi / points - math.pi / 2
        pts.append((cx + math.cos(angle) * radius, cy + math.sin(angle) * radius))
    return pts


# The result star is not one fixed drawing any more. Each style has its own
# silhouette, so a Divine roll can feel different from an Infinity roll even
# when they share a palette.
STAR_STYLES = (
    "classic", "sparkle", "sunburst", "flower",
    "gear", "crystal", "ring", "comet",
)
STAR_STYLE_LABELS = {
    "auto": "AUTO",
    "classic": "CLASSIC",
    "sparkle": "SPARKLE",
    "sunburst": "SUNBURST",
    "flower": "FLOWER",
    "gear": "GEAR",
    "crystal": "CRYSTAL",
    "ring": "RINGED",
    "comet": "COMET",
}

# Full-canvas backdrops, selectable from Settings. They are painted once per
# size/style and kept underneath every die, result and particle.
BACKGROUNDS = ("galaxy", "nebula", "aurora", "starfield", "grid", "void")
BACKGROUND_LABELS = {
    "galaxy": "GALAXY",
    "nebula": "NEBULA",
    "aurora": "AURORA",
    "starfield": "STARFIELD",
    "grid": "RETRO GRID",
    "void": "DEEP VOID",
}


def star_shape_points(style, cx, cy, outer, inner, rotation=0.0):
    """Return the main polygon for one of the v0.2 star silhouettes."""
    if style == "sparkle":
        return star_points(cx, cy, outer, inner * 0.42, rotation, points=4)
    if style == "sunburst":
        return star_points(cx, cy, outer, inner * 1.22, rotation, points=12)
    if style == "flower":
        return star_points(cx, cy, outer, inner * 0.86, rotation, points=8)
    if style == "gear":
        return star_points(cx, cy, outer, inner * 1.42, rotation, points=10)
    if style == "crystal":
        return star_points(cx, cy, outer, inner * 0.55, rotation, points=6)
    return star_points(cx, cy, outer, inner, rotation, points=5)


def heart_points(cx, cy, size, rotation=0.0):
    """A small filled heart for the confetti particle family."""
    pts = []
    for step in range(28):
        t = step / 28.0 * math.tau
        x = 16.0 * math.sin(t) ** 3
        y = -(13.0 * math.cos(t) - 5.0 * math.cos(2 * t)
              - 2.0 * math.cos(3 * t) - math.cos(4 * t))
        ca, sa = math.cos(rotation), math.sin(rotation)
        pts.append((cx + (x * ca - y * sa) * size / 16.0,
                    cy + (x * sa + y * ca) * size / 16.0))
    return pts


class _CanvasTransform:
    """Forward canvas drawing through a scale/offset and shared tags.

    The star art is authored around an 85,85 centre in a 170px box. This
    adapter lets the same vector art render directly on the scene canvas at
    any centre, without giving it an opaque backing widget.
    """

    def __init__(self, canvas, offset_x, offset_y, scale=1.0, tags=()):
        self.canvas = canvas
        self.offset_x = float(offset_x)
        self.offset_y = float(offset_y)
        self.scale = float(scale)
        self.tags = tuple(tags)

    def _point(self, x, y):
        return (self.offset_x + float(x) * self.scale,
                self.offset_y + float(y) * self.scale)

    def _coords(self, values):
        flat = []
        for value in values:
            if isinstance(value, (list, tuple)):
                flat.extend(value)
            else:
                flat.append(value)
        out = []
        for index in range(0, len(flat) - 1, 2):
            out.extend(self._point(flat[index], flat[index + 1]))
        return out

    def _tags(self, kwargs):
        existing = kwargs.pop("tags", ())
        if isinstance(existing, str):
            existing = (existing,)
        return tuple(existing) + self.tags

    def create_oval(self, x0, y0, x1, y1, **kwargs):
        kwargs["tags"] = self._tags(kwargs)
        return self.canvas.create_oval(
            *self._coords((x0, y0, x1, y1)), **kwargs)

    def create_rectangle(self, x0, y0, x1, y1, **kwargs):
        kwargs["tags"] = self._tags(kwargs)
        return self.canvas.create_rectangle(
            *self._coords((x0, y0, x1, y1)), **kwargs)

    def create_polygon(self, *args, **kwargs):
        kwargs["tags"] = self._tags(kwargs)
        return self.canvas.create_polygon(*self._coords(args), **kwargs)

    def create_line(self, *args, **kwargs):
        kwargs["tags"] = self._tags(kwargs)
        return self.canvas.create_line(*self._coords(args), **kwargs)

    def create_text(self, x, y, **kwargs):
        kwargs["tags"] = self._tags(kwargs)
        px, py = self._point(x, y)
        return self.canvas.create_text(px, py, **kwargs)

    def delete(self, *tags):
        if tags == ("all",):
            tags = self.tags
        self.canvas.delete(*tags)

    def scale(self, *args, **kwargs):
        # The transform already applies the 170 -> 220 scale.
        return None


# --- audio -------------------------------------------------------------------
# The game is single-file and standard-library-only, so the soundtrack and
# effects are synthesised into small WAV files on first launch. Windows' MCI
# (winmm.dll) plays the music on a loop and lets music and effects keep
# independent volume levels; other platforms simply run silently.
def _audio_env(t, dur, attack=0.012, release=0.09):
    if t < 0 or t > dur:
        return 0.0
    if attack > 0 and t < attack:
        return t / attack
    if release > 0 and t > dur - release:
        return max(0.0, (dur - t) / release)
    return 1.0


def _normalized(samples):
    peak = max(1e-9, max(abs(value) for value in samples))
    scale = 0.80 / peak
    return [value * scale for value in samples]


def _write_pcm(path, samples, channels=1):
    data = array.array(
        "h",
        (max(-32767, min(32767, int(round(value * 32767))))
         for value in samples),
    )
    tmp = path + ".tmp"
    with wave.open(tmp, "wb") as out:
        out.setnchannels(max(1, int(channels)))
        out.setsampwidth(2)
        out.setframerate(AUDIO_RATE)
        out.writeframes(data.tobytes())
    os.replace(tmp, path)


def _read_pcm(path):
    with wave.open(path, "rb") as source:
        channels = max(1, source.getnchannels())
        frames = source.readframes(source.getnframes())
    data = array.array("h")
    data.frombytes(frames)
    return data, channels


def _write_scaled_pcm(path, pcm, gain):
    samples, channels = pcm
    factor = max(0.0, min(1.0, float(gain)))
    data = array.array("h", (int(value * factor) for value in samples))
    _write_pcm(path, data, channels)


def _write_audio(path, samples, channels=1):
    _write_pcm(path, _normalized(samples), channels)



WAVE_SIZE = 4096
WAVE_MASK = WAVE_SIZE - 1


def _make_wave(partials):
    """Build a normalized, band-limited wavetable from sine partials."""
    table = [0.0] * WAVE_SIZE
    for index in range(WAVE_SIZE):
        phase = 2.0 * math.pi * index / WAVE_SIZE
        value = 0.0
        for harmonic, weight in partials:
            value += weight * math.sin(phase * harmonic)
        table[index] = value
    peak = max(1e-9, max(abs(value) for value in table))
    return tuple(value / peak for value in table)


AUDIO_WAVES = {
    "warm": _make_wave(((1.0, 1.0), (2.0, 0.40), (3.0, 0.20),
                        (4.0, 0.09), (5.0, 0.045), (6.0, 0.02))),
    "bright": _make_wave(tuple((float(h), 1.0 / h) for h in range(1, 14))),
    "pluck": _make_wave(((1.0, 1.0), (2.0, 0.48), (3.0, 0.28),
                         (4.0, 0.14), (5.0, 0.07), (6.0, 0.035),
                         (8.0, 0.015))),
    "bass": _make_wave(((1.0, 1.0), (2.0, 0.28), (3.0, 0.11),
                        (4.0, 0.04))),
    "glass": _make_wave(((1.0, 1.0), (3.0, 0.42), (5.0, 0.20),
                         (7.0, 0.09), (9.0, 0.035))),
    "sine": _make_wave(((1.0, 1.0),)),
}

ARP_PATTERNS = (
    (0, 1, 2, 3, 2, 1, 2, 3),
    (0, 2, 1, 3, 2, 0, 3, 1),
    (0, 1, 3, 2, 0, 2, 1, 3),
    (0, 3, 1, 2, 3, 2, 0, 1),
)

LEAD_PHRASES = (
    ((0.0, 1.15, 2), (1.5, 0.55, 1), (2.5, 0.85, 3), (3.25, 0.35, 2)),
    ((0.0, 0.85, 3), (1.0, 0.55, 2), (2.0, 0.75, 1), (3.0, 0.65, 2)),
    ((0.0, 1.40, 2), (1.75, 0.45, 3), (2.5, 0.70, 2), (3.5, 0.40, 1)),
)

BASS_PATTERNS = {
    "lounge": ((0.0, 1.15, 1.00, 1.0), (1.5, 0.50, 0.55, 1.0),
               (2.5, 0.85, 0.80, 1.4983), (3.5, 0.35, 0.42, 2.0)),
    "pulse": ((0.0, 0.40, 1.00, 1.0), (0.5, 0.32, 0.55, 2.0),
              (1.0, 0.40, 0.85, 1.0), (1.5, 0.32, 0.50, 1.4983),
              (2.0, 0.40, 0.95, 1.0), (2.5, 0.32, 0.55, 2.0),
              (3.0, 0.40, 0.85, 1.0), (3.5, 0.32, 0.50, 1.4983)),
    "half": ((0.0, 1.75, 1.00, 1.0), (2.5, 0.90, 0.55, 1.4983)),
    "broken": ((0.0, 0.85, 1.00, 1.0), (1.25, 0.35, 0.50, 2.0),
               (2.0, 0.70, 0.85, 1.0), (3.25, 0.45, 0.55, 1.4983)),
}

MUSIC_TRACKS = [
    {
        "name": "Lucky Lounge",
        "bpm": 92.0,
        "pad": 0.040,
        "bass": 0.150,
        "arp": 0.026,
        "lead": 0.032,
        "shimmer": 0.009,
        "drums": 0.50,
        "swing": 0.10,
        "seed": 11,
        "pad_wave": "warm",
        "lead_wave": "bright",
        "bass_style": "lounge",
        "drum_style": "lounge",
        "clap": False,
        "chords": [
            (110.00, (220.00, 261.63, 329.63, 392.00)),   # Am7
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (130.81, (261.63, 329.63, 392.00, 493.88)),   # Cmaj7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
            (110.00, (220.00, 261.63, 329.63, 392.00)),   # Am7
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
        ],
    },
    {
        "name": "Neon Skyline",
        "bpm": 104.0,
        "pad": 0.036,
        "bass": 0.155,
        "arp": 0.030,
        "lead": 0.030,
        "shimmer": 0.008,
        "drums": 0.70,
        "swing": 0.02,
        "seed": 23,
        "pad_wave": "bright",
        "lead_wave": "bright",
        "bass_style": "pulse",
        "drum_style": "four",
        "clap": True,
        "chords": [
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (116.54, (233.08, 293.66, 349.23, 440.00)),   # Bbmaj7
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (130.81, (196.00, 261.63, 293.66, 329.63)),   # Cadd9
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (116.54, (233.08, 293.66, 349.23, 440.00)),   # Bbmaj7
            (98.00, (196.00, 233.08, 293.66, 349.23)),    # Gm7
            (110.00, (220.00, 277.18, 329.63, 349.23)),   # A7
        ],
    },
    {
        "name": "Starlight Drift",
        "bpm": 78.0,
        "pad": 0.052,
        "bass": 0.120,
        "arp": 0.024,
        "lead": 0.034,
        "shimmer": 0.011,
        "drums": 0.30,
        "swing": 0.0,
        "seed": 37,
        "pad_wave": "warm",
        "lead_wave": "glass",
        "bass_style": "half",
        "drum_style": "half",
        "clap": False,
        "chords": [
            (65.41, (130.81, 155.56, 196.00, 233.08)),    # Cm7
            (103.83, (207.65, 261.63, 311.13, 392.00)),   # Abmaj7
            (77.78, (155.56, 196.00, 233.08, 293.66)),    # Ebmaj7
            (116.54, (233.08, 293.66, 349.23, 440.00)),   # Bb
            (65.41, (130.81, 155.56, 196.00, 233.08)),    # Cm7
            (103.83, (207.65, 261.63, 311.13, 392.00)),   # Abmaj7
            (87.31, (174.61, 207.65, 261.63, 311.13)),    # Fm7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
        ],
    },
    {
        "name": "Midnight Clover",
        "bpm": 112.0,
        "pad": 0.034,
        "bass": 0.150,
        "arp": 0.032,
        "lead": 0.028,
        "shimmer": 0.007,
        "drums": 0.78,
        "swing": 0.0,
        "seed": 41,
        "pad_wave": "bright",
        "lead_wave": "bright",
        "bass_style": "pulse",
        "drum_style": "four",
        "clap": True,
        "chords": [
            (82.41, (164.81, 196.00, 246.94, 293.66)),    # Em7
            (65.41, (130.81, 164.81, 196.00, 246.94)),    # Cmaj7
            (98.00, (196.00, 246.94, 293.66, 392.00)),    # G
            (73.42, (146.83, 185.00, 220.00, 293.66)),    # D
            (82.41, (164.81, 196.00, 246.94, 293.66)),    # Em7
            (65.41, (130.81, 164.81, 196.00, 246.94)),    # Cmaj7
            (110.00, (220.00, 261.63, 329.63, 392.00)),   # Am7
            (123.47, (246.94, 311.13, 369.99, 440.00)),   # B7
        ],
    },
    {
        "name": "Golden Hour",
        "bpm": 86.0,
        "pad": 0.042,
        "bass": 0.135,
        "arp": 0.026,
        "lead": 0.034,
        "shimmer": 0.010,
        "drums": 0.46,
        "swing": 0.07,
        "seed": 53,
        "pad_wave": "warm",
        "lead_wave": "bright",
        "bass_style": "lounge",
        "drum_style": "lounge",
        "clap": False,
        "chords": [
            (98.00, (196.00, 246.94, 293.66, 369.99)),    # Gmaj7
            (82.41, (164.81, 196.00, 246.94, 293.66)),    # Em7
            (130.81, (261.63, 329.63, 392.00, 493.88)),   # Cmaj7
            (73.42, (146.83, 185.00, 220.00, 293.66)),    # D
            (98.00, (196.00, 246.94, 293.66, 369.99)),    # Gmaj7
            (123.47, (246.94, 293.66, 369.99, 440.00)),   # Bm7
            (130.81, (261.63, 329.63, 392.00, 493.88)),   # Cmaj7
            (73.42, (146.83, 185.00, 220.00, 293.66)),    # D
        ],
    },
    {
        "name": "Velvet Orbit",
        "bpm": 96.0,
        "pad": 0.038,
        "bass": 0.140,
        "arp": 0.030,
        "lead": 0.031,
        "shimmer": 0.010,
        "drums": 0.60,
        "swing": 0.04,
        "seed": 67,
        "pad_wave": "warm",
        "lead_wave": "glass",
        "bass_style": "broken",
        "drum_style": "broken",
        "clap": False,
        "chords": [
            (92.50, (185.00, 220.00, 277.18, 329.63)),    # F#m7
            (73.42, (146.83, 185.00, 220.00, 277.18)),    # Dmaj7
            (110.00, (220.00, 277.18, 329.63, 440.00)),   # A
            (82.41, (164.81, 207.65, 246.94, 293.66)),    # E7
            (92.50, (185.00, 220.00, 277.18, 329.63)),    # F#m7
            (73.42, (146.83, 185.00, 220.00, 277.18)),    # Dmaj7
            (123.47, (246.94, 293.66, 369.99, 440.00)),   # Bm7
            (69.30, (138.59, 174.61, 207.65, 246.94)),    # C#7
        ],
    },
    {
        "name": "Solar Tide",
        "bpm": 100.0,
        "pad": 0.038,
        "bass": 0.145,
        "arp": 0.030,
        "lead": 0.032,
        "shimmer": 0.010,
        "drums": 0.68,
        "swing": 0.02,
        "seed": 71,
        "pad_wave": "bright",
        "lead_wave": "bright",
        "bass_style": "pulse",
        "drum_style": "four",
        "clap": True,
        "chords": [
            (73.42, (146.83, 185.00, 220.00, 277.18)),    # Dmaj7
            (123.47, (146.83, 185.00, 220.00, 246.94)),   # Bm7
            (98.00, (196.00, 246.94, 293.66, 369.99)),    # Gmaj7
            (110.00, (220.00, 277.18, 329.63, 440.00)),   # A
            (73.42, (146.83, 185.00, 220.00, 277.18)),    # Dmaj7
            (123.47, (146.83, 185.00, 220.00, 246.94)),   # Bm7
            (98.00, (196.00, 246.94, 293.66, 369.99)),    # Gmaj7
            (110.00, (220.00, 277.18, 329.63, 440.00)),   # A
        ],
    },
    {
        "name": "Cobalt Rain",
        "bpm": 84.0,
        "pad": 0.046,
        "bass": 0.130,
        "arp": 0.022,
        "lead": 0.035,
        "shimmer": 0.012,
        "drums": 0.38,
        "swing": 0.05,
        "seed": 83,
        "pad_wave": "warm",
        "lead_wave": "glass",
        "bass_style": "half",
        "drum_style": "half",
        "clap": False,
        "chords": [
            (87.31, (174.61, 207.65, 261.63, 311.13)),    # Fm7
            (69.30, (138.59, 174.61, 207.65, 261.63)),    # Dbmaj7
            (103.83, (207.65, 261.63, 311.13, 392.00)),   # Abmaj7
            (77.78, (155.56, 196.00, 246.94, 293.66)),    # Eb7
            (87.31, (174.61, 207.65, 261.63, 311.13)),    # Fm7
            (69.30, (138.59, 174.61, 207.65, 261.63)),    # Dbmaj7
            (116.54, (233.08, 277.18, 349.23, 415.30)),   # Bbm7
            (65.41, (130.81, 164.81, 196.00, 246.94)),    # C7
        ],
    },
    {
        "name": "Rainy Window",
        "bpm": 72.0,
        "pad": 0.052,
        "bass": 0.120,
        "arp": 0.022,
        "lead": 0.030,
        "shimmer": 0.012,
        "drums": 0.24,
        "swing": 0.06,
        "seed": 97,
        "pad_wave": "warm",
        "lead_wave": "glass",
        "bass_style": "half",
        "drum_style": "half",
        "clap": False,
        "vinyl": 0.020,
        "rain": 0.012,
        "chords": [
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (116.54, (233.08, 293.66, 349.23, 440.00)),   # Bbmaj7
            (98.00, (196.00, 233.08, 293.66, 349.23)),    # Gm7
            (110.00, (220.00, 277.18, 329.63, 349.23)),   # A7
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (116.54, (233.08, 293.66, 349.23, 440.00)),   # Bbmaj7
            (87.31, (174.61, 207.65, 261.63, 311.13)),    # Fm7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
        ],
    },
    {
        "name": "Tape Dreams",
        "bpm": 80.0,
        "pad": 0.046,
        "bass": 0.128,
        "arp": 0.024,
        "lead": 0.028,
        "shimmer": 0.010,
        "drums": 0.34,
        "swing": 0.08,
        "seed": 101,
        "pad_wave": "warm",
        "lead_wave": "pluck",
        "bass_style": "lounge",
        "drum_style": "lounge",
        "clap": False,
        "vinyl": 0.028,
        "rain": 0.0,
        "chords": [
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (82.41, (164.81, 196.00, 246.94, 293.66)),    # Em7
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (130.81, (261.63, 329.63, 392.00, 493.88)),   # Cmaj7
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (82.41, (164.81, 196.00, 246.94, 293.66)),    # Em7
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
        ],
    },
    {
        "name": "Midnight Study",
        "bpm": 68.0,
        "pad": 0.056,
        "bass": 0.115,
        "arp": 0.020,
        "lead": 0.032,
        "shimmer": 0.013,
        "drums": 0.20,
        "swing": 0.04,
        "seed": 113,
        "pad_wave": "warm",
        "lead_wave": "glass",
        "bass_style": "half",
        "drum_style": "half",
        "clap": False,
        "vinyl": 0.018,
        "rain": 0.008,
        "chords": [
            (110.00, (220.00, 261.63, 329.63, 392.00)),   # Am7
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (130.81, (261.63, 329.63, 392.00, 493.88)),   # Cmaj7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
            (110.00, (220.00, 261.63, 329.63, 392.00)),   # Am7
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
        ],
    },
    {
        "name": "Coffee & Clovers",
        "bpm": 88.0,
        "pad": 0.042,
        "bass": 0.132,
        "arp": 0.027,
        "lead": 0.030,
        "shimmer": 0.010,
        "drums": 0.44,
        "swing": 0.10,
        "seed": 127,
        "pad_wave": "warm",
        "lead_wave": "bright",
        "bass_style": "lounge",
        "drum_style": "lounge",
        "clap": False,
        "vinyl": 0.022,
        "rain": 0.0,
        "chords": [
            (130.81, (261.63, 329.63, 392.00, 493.88)),   # Cmaj7
            (110.00, (220.00, 261.63, 329.63, 392.00)),   # Am7
            (87.31, (174.61, 220.00, 261.63, 329.63)),    # Fmaj7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
            (130.81, (261.63, 329.63, 392.00, 493.88)),   # Cmaj7
            (110.00, (220.00, 261.63, 329.63, 392.00)),   # Am7
            (73.42, (146.83, 174.61, 220.00, 261.63)),    # Dm7
            (98.00, (196.00, 246.94, 293.66, 349.23)),    # G7
        ],
    },
]


def _synth_music(track):
    """Render one eight-bar stereo loop with layered instruments."""
    rate = AUDIO_RATE
    inv_rate = 1.0 / rate
    tau = 2.0 * math.pi
    bpm = float(track.get("bpm", 92.0))
    beat = 60.0 / bpm
    bar = beat * 4.0
    chords = track["chords"]
    count = int(round(bar * len(chords) * rate))
    buf = [0.0] * (count * 2)
    send_l = [0.0] * count
    send_r = [0.0] * count
    pad_amp = float(track.get("pad", 0.04))
    bass_amp = float(track.get("bass", 0.14))
    arp_amp = float(track.get("arp", 0.026))
    lead_amp = float(track.get("lead", 0.032))
    shimmer_amp = float(track.get("shimmer", 0.009))
    drum_amp = float(track.get("drums", 0.5))
    swing = float(track.get("swing", 0.0))
    rng = random.Random(int(track.get("seed", 7)))
    pad_wave = AUDIO_WAVES.get(track.get("pad_wave", "warm"),
                               AUDIO_WAVES["warm"])
    lead_wave = AUDIO_WAVES.get(track.get("lead_wave", "bright"),
                                AUDIO_WAVES["bright"])
    pluck_wave = AUDIO_WAVES["pluck"]
    bass_wave = AUDIO_WAVES["bass"]
    glass_wave = AUDIO_WAVES["glass"]
    sine_wave = AUDIO_WAVES["sine"]
    pan_cache = {}

    def pan_gains(pan):
        key = round(float(pan), 3)
        pair = pan_cache.get(key)
        if pair is None:
            pair = (math.sqrt(max(0.0, (1.0 - pan) * 0.5)),
                    math.sqrt(max(0.0, (1.0 + pan) * 0.5)))
            pan_cache[key] = pair
        return pair

    def voice(start, dur, freq, amp, attack, release, wave,
              pan=0.0, echo=0.0, detune=0.0, detune_mix=0.30,
              vibrato=0.0, vibrato_rate=5.0):
        if dur <= 0.0 or amp <= 0.0 or freq <= 0.0:
            return
        first = max(0, int(math.ceil(start * rate)))
        last = min(count, int((start + dur) * rate))
        if last <= first:
            return
        gl, gr = pan_gains(pan)
        gl *= amp
        gr *= amp
        inc = freq * inv_rate
        inc2 = inc * (1.0 + detune) if detune else 0.0
        phase = rng.random()
        phase2 = rng.random()
        lfo = rng.random() * tau
        lfo_inc = tau * vibrato_rate * inv_rate
        inv_attack = 1.0 / attack if attack > 0.0 else 0.0
        inv_release = 1.0 / release if release > 0.0 else 0.0
        rel_start = dur - release
        t = first * inv_rate - start
        table = wave
        b = buf
        sl = send_l
        sr = send_r
        for index in range(first, last):
            if attack > 0.0 and t < attack:
                env = t * inv_attack
            elif release > 0.0 and t > rel_start:
                env = (dur - t) * inv_release
            else:
                env = 1.0
            if env <= 0.0:
                t += inv_rate
                continue
            step = inc
            if vibrato:
                lfo += lfo_inc
                if lfo > tau:
                    lfo -= tau
                step *= 1.0 + vibrato * math.sin(lfo)
            phase += step
            phase -= int(phase)
            position = phase * WAVE_SIZE
            cell = int(position)
            frac = position - cell
            sample = table[cell & WAVE_MASK]
            sample += (table[(cell + 1) & WAVE_MASK] - sample) * frac
            if detune:
                phase2 += inc2
                phase2 -= int(phase2)
                position2 = phase2 * WAVE_SIZE
                cell2 = int(position2)
                frac2 = position2 - cell2
                other = table[cell2 & WAVE_MASK]
                other += (table[(cell2 + 1) & WAVE_MASK] - other) * frac2
                sample = sample * (1.0 - detune_mix) + other * detune_mix
            left = sample * env * gl
            right = sample * env * gr
            b[index * 2] += left
            b[index * 2 + 1] += right
            if echo:
                sl[index] += left * echo
                sr[index] += right * echo
            t += inv_rate

    def put(index, value, gl=0.70710678, gr=0.70710678, echo=0.0):
        if index < 0 or index >= count:
            return
        left = value * gl
        right = value * gr
        buf[index * 2] += left
        buf[index * 2 + 1] += right
        if echo:
            send_l[index] += left * echo
            send_r[index] += right * echo

    def kick(start, amp):
        first = max(0, int(start * rate))
        last = min(count, int((start + 0.30) * rate))
        phase = 0.0
        for index in range(first, last):
            t = index * inv_rate - start
            if t < 0.0:
                continue
            freq = 46.0 + 110.0 * math.exp(-t * 17.0)
            phase += tau * freq * inv_rate
            env = math.exp(-t * 8.0) * min(1.0, t / 0.002)
            click = math.exp(-t * 95.0) * rng.uniform(-1.0, 1.0) * 0.28
            body = math.sin(phase) + 0.18 * math.sin(phase * 2.0)
            put(index, amp * env * (body + click), echo=0.035)

    def snare(start, amp):
        first = max(0, int(start * rate))
        last = min(count, int((start + 0.22) * rate))
        previous = 0.0
        omega = tau * 185.0
        for index in range(first, last):
            t = index * inv_rate - start
            if t < 0.0:
                continue
            noise = rng.uniform(-1.0, 1.0)
            high = noise - previous
            previous = noise
            env = math.exp(-t * 20.0)
            body = (0.42 * math.sin(omega * t)
                    + 0.18 * math.sin(omega * 1.78 * t))
            put(index, amp * env * (high * 0.60 + body), echo=0.12)

    def clap(start, amp):
        for offset in (0.0, 0.011, 0.022):
            first = max(0, int((start + offset) * rate))
            last = min(count, int((start + offset + 0.12) * rate))
            previous = 0.0
            for index in range(first, last):
                t = index * inv_rate - start - offset
                noise = rng.uniform(-1.0, 1.0)
                high = noise - previous
                previous = noise
                env = math.exp(-t * 38.0)
                put(index, amp * env * high, echo=0.16)

    def hat(start, amp, pan=0.20, open_hat=False):
        first = max(0, int(start * rate))
        last = min(count, int((start + (0.20 if open_hat else 0.055)) * rate))
        gl, gr = pan_gains(pan)
        previous = 0.0
        decay = 17.0 if open_hat else 72.0
        for index in range(first, last):
            t = index * inv_rate - start
            if t < 0.0:
                continue
            noise = rng.uniform(-1.0, 1.0)
            high = noise - previous
            previous = noise
            env = math.exp(-t * decay)
            put(index, amp * env * high, gl, gr, echo=0.10)

    def ride(start, amp):
        first = max(0, int(start * rate))
        last = min(count, int((start + 0.60) * rate))
        gl, gr = pan_gains(-0.12)
        previous = 0.0
        omega = tau * 540.0
        for index in range(first, last):
            t = index * inv_rate - start
            if t < 0.0:
                continue
            noise = rng.uniform(-1.0, 1.0)
            high = noise - previous
            previous = noise
            env = math.exp(-t * 7.0)
            bell = 0.18 * math.sin(omega * t) + 0.10 * math.sin(omega * 1.51 * t)
            put(index, amp * env * (high * 0.35 + bell), gl, gr, echo=0.18)

    def tom(start, amp, freq=120.0):
        first = max(0, int(start * rate))
        last = min(count, int((start + 0.22) * rate))
        phase = 0.0
        for index in range(first, last):
            t = index * inv_rate - start
            if t < 0.0:
                continue
            current = freq + 55.0 * math.exp(-t * 18.0)
            phase += tau * current * inv_rate
            env = math.exp(-t * 14.0)
            put(index, amp * env * math.sin(phase), echo=0.08)

    for bar_index, (root, chord) in enumerate(chords):
        start = bar_index * bar
        pans = (-0.62, -0.21, 0.21, 0.62)
        for note_index, freq in enumerate(chord):
            voice(start, bar * 1.01, freq, pad_amp,
                  0.34, 0.52, pad_wave, pan=pans[note_index],
                  echo=0.11, detune=0.0022, detune_mix=0.30)
        voice(start, bar * 1.01, root * 2.0, pad_amp * 0.22,
              0.42, 0.55, pad_wave, pan=0.0, echo=0.05)

        style = track.get("bass_style", "lounge")
        for offset, length, gain, multiple in BASS_PATTERNS.get(
                style, BASS_PATTERNS["lounge"]):
            voice(start + beat * offset, beat * length,
                  root * multiple, bass_amp * gain,
                  0.008, 0.10, bass_wave, echo=0.04)

        pattern = ARP_PATTERNS[(bar_index + int(track.get("seed", 0))) %
                               len(ARP_PATTERNS)]
        for step, note_index in enumerate(pattern):
            offset = step * beat * 0.5
            if step % 2:
                offset += swing * beat * 0.5
            freq = chord[note_index % len(chord)] * 2.0
            if bar_index % 4 == 3 and step in (3, 7):
                freq *= 2.0
            voice(start + offset, beat * 0.40, freq,
                  arp_amp * (1.0 if step % 2 == 0 else 0.70),
                  0.004, beat * 0.24, pluck_wave,
                  pan=(-0.40 if step % 2 else 0.40),
                  echo=0.40, detune=0.0015, detune_mix=0.18)

        if bar_index % 2 == 0:
            phrase = LEAD_PHRASES[
                (int(track.get("seed", 0)) // 7 + bar_index // 2) %
                len(LEAD_PHRASES)]
            for offset, length, note_index in phrase:
                if note_index >= len(chord):
                    continue
                voice(start + beat * offset, beat * length,
                      chord[note_index] * 2.0, lead_amp,
                      0.045, beat * 0.30, lead_wave,
                      pan=0.08, echo=0.52, detune=0.0012,
                      detune_mix=0.22, vibrato=0.0026, vibrato_rate=5.2)
        elif bar_index in (1, 5):
            voice(start + beat * 2.0, bar * 0.55,
                  chord[1] * 2.0, lead_amp * 0.55,
                  0.10, bar * 0.30, lead_wave,
                  pan=-0.14, echo=0.55, detune=0.0010,
                  detune_mix=0.20, vibrato=0.0020, vibrato_rate=4.6)

        if shimmer_amp > 0.0 and bar_index in (1, 3, 5, 7):
            voice(start + beat * 2.0, bar * 0.75,
                  chord[2] * 2.0, shimmer_amp,
                  0.16, bar * 0.40, glass_wave,
                  pan=(-0.22 if bar_index % 4 == 1 else 0.22),
                  echo=0.58, detune=0.0015, detune_mix=0.25)

        drum_style = track.get("drum_style", "lounge")
        if drum_style == "four":
            kick_offsets = (0.0, 1.0, 2.0, 3.0)
            snare_offsets = (1.0, 3.0)
            hat_offsets = tuple(step * 0.5 for step in range(8))
            open_offsets = (1.5, 3.5)
            kick_gain = 0.44
        elif drum_style == "half":
            kick_offsets = (0.0,)
            snare_offsets = (2.0,)
            hat_offsets = (0.0, 1.0, 2.0, 3.0)
            open_offsets = ()
            kick_gain = 0.52
        elif drum_style == "broken":
            kick_offsets = (0.0, 0.75, 2.5)
            snare_offsets = (1.0, 3.0)
            hat_offsets = tuple(step * 0.5 for step in range(8))
            open_offsets = (1.5,)
            kick_gain = 0.46
        else:
            kick_offsets = (0.0, 2.5)
            snare_offsets = (1.0, 3.0)
            hat_offsets = tuple(step * 0.5 for step in range(8))
            open_offsets = ()
            kick_gain = 0.50

        for offset in kick_offsets:
            kick(start + beat * offset, kick_gain * drum_amp)
        for offset in snare_offsets:
            snare(start + beat * offset, 0.18 * drum_amp)
            if track.get("clap"):
                clap(start + beat * offset, 0.10 * drum_amp)
        for offset in hat_offsets:
            if offset == 0.0 and bar_index % 4 == 0:
                ride(start, 0.10 * drum_amp)
            hat(start + beat * offset,
                0.068 * drum_amp * rng.uniform(0.82, 1.10),
                pan=0.20)
            if drum_amp > 0.60:
                hat(start + beat * (offset + 0.25),
                    0.030 * drum_amp * rng.uniform(0.75, 1.05),
                    pan=-0.24)
        for offset in open_offsets:
            hat(start + beat * offset, 0.055 * drum_amp,
                pan=-0.12, open_hat=True)

        if bar_index % 4 == 3:
            for step in range(4):
                at = start + beat * (3.0 + step * 0.25)
                if step % 2:
                    tom(at, 0.10 * drum_amp, 105.0 + step * 14.0)
                else:
                    snare(at, 0.10 * drum_amp)
                    if track.get("clap"):
                        clap(at, 0.055 * drum_amp)

    def add_pingpong(delay_seconds, feedback, gain):
        delay = int(delay_seconds * rate)
        if delay <= 0:
            return
        for index in range(delay, count):
            left_prev = send_l[index - delay]
            right_prev = send_r[index - delay]
            send_l[index] += right_prev * feedback
            send_r[index] += left_prev * feedback
        for index in range(count):
            buf[index * 2] += send_l[index] * gain
            buf[index * 2 + 1] += send_r[index] * gain

    add_pingpong(0.23, 0.30, 0.42)
    add_pingpong(0.41, 0.18, 0.20)

    # Lofi texture: vinyl hiss, sparse crackle pops and a soft rain bed. These
    # are mixed after the instruments so they glue the loop together instead
    # of sounding like a separate layer.
    vinyl = float(track.get("vinyl", 0.0) or 0.0)
    if vinyl > 0.0:
        crackle = random.Random(int(track.get("seed", 7)) + 991)
        prev_l = prev_r = 0.0
        for index in range(count):
            nl = crackle.uniform(-1.0, 1.0)
            nr = crackle.uniform(-1.0, 1.0)
            if crackle.random() < 0.00055:
                pop = crackle.uniform(-3.2, 3.2)
                nl += pop
                nr += pop * 0.72
            high_l = nl - prev_l
            high_r = nr - prev_r
            prev_l, prev_r = nl, nr
            buf[index * 2] += high_l * vinyl * 0.085
            buf[index * 2 + 1] += high_r * vinyl * 0.085
    rain = float(track.get("rain", 0.0) or 0.0)
    if rain > 0.0:
        drops = random.Random(int(track.get("seed", 7)) + 1777)
        low_l = low_r = 0.0
        for index in range(count):
            nl = drops.uniform(-1.0, 1.0)
            nr = drops.uniform(-1.0, 1.0)
            low_l = low_l * 0.996 + nl * 0.004
            low_r = low_r * 0.996 + nr * 0.004
            swell = 0.66 + 0.34 * math.sin(index * 0.000021 + 1.7)
            buf[index * 2] += (nl - low_l) * rain * 0.11 * swell
            buf[index * 2 + 1] += (nr - low_r) * rain * 0.11 * swell

    fade = max(1, int(rate * 0.018))
    for index in range(fade):
        gain = index / fade
        buf[index * 2] *= gain
        buf[index * 2 + 1] *= gain
        end = count - 1 - index
        buf[end * 2] *= gain
        buf[end * 2 + 1] *= gain
    return buf, 2


def _synth_roll():
    rate = AUDIO_RATE
    dur = 0.42
    count = int(dur * rate)
    buf = [0.0] * (count * 2)
    rng = random.Random(20261202)
    for click_index, offset in enumerate((0.0, 0.052, 0.108, 0.168, 0.235)):
        first = max(0, int(offset * rate))
        last = min(count, int((offset + 0.10) * rate))
        freq = 190.0 + click_index * 39.0
        phase = 0.0
        previous = 0.0
        pan = -0.42 + click_index * 0.21
        gl = math.sqrt(max(0.0, (1.0 - pan) * 0.5))
        gr = math.sqrt(max(0.0, (1.0 + pan) * 0.5))
        for index in range(first, last):
            t = index / rate - offset
            noise = rng.uniform(-1.0, 1.0)
            high = noise - previous
            previous = noise
            env = math.exp(-t * (30.0 + click_index * 4.0)) * min(1.0, t / 0.002)
            phase += 2.0 * math.pi * freq / rate
            ping = math.sin(phase) * 0.52
            value = env * (high * 0.62 + ping) * (0.26 if click_index == 0 else 0.17)
            buf[index * 2] += value * gl
            buf[index * 2 + 1] += value * gr
    return buf, 2


def _synth_chime(notes, step=0.085, tail=0.35):
    rate = AUDIO_RATE
    count = int((len(notes) * step + tail) * rate)
    buf = [0.0] * (count * 2)
    for note_index, freq in enumerate(notes):
        start = note_index * step
        note_dur = tail + 0.22
        first = max(0, int(start * rate))
        last = min(count, int((start + note_dur) * rate))
        omega = 2.0 * math.pi * freq
        pan = (-0.22 + 0.44 * (note_index / max(1, len(notes) - 1)))
        gl = math.sqrt(max(0.0, (1.0 - pan) * 0.5))
        gr = math.sqrt(max(0.0, (1.0 + pan) * 0.5))
        for frame in range(first, last):
            t = frame / rate - start
            env = _audio_env(t, note_dur, 0.004, tail)
            value = (math.sin(omega * t)
                     + 0.38 * math.sin(omega * 2.01 * t)
                     + 0.16 * math.sin(omega * 3.02 * t)
                     + 0.06 * math.sin(omega * 4.17 * t))
            value *= 0.22 * env
            buf[frame * 2] += value * gl
            buf[frame * 2 + 1] += value * gr
    # A short stereo sparkle tail keeps the effects from sounding dry.
    delay = int(0.085 * rate)
    for index in range(delay, count):
        buf[index * 2] += buf[(index - delay) * 2 + 1] * 0.20
        buf[index * 2 + 1] += buf[(index - delay) * 2] * 0.20
    return buf, 2


def _synth_roll_variant(seed=1, clicks=6, base=170.0, dur=0.5, spread=0.07):
    """A second/third dice rattle with a different rhythm and stereo spread."""
    rate = AUDIO_RATE
    count = int(dur * rate)
    buf = [0.0] * (count * 2)
    rng = random.Random(seed)
    for click_index in range(clicks):
        offset = click_index * spread + rng.uniform(-0.006, 0.006)
        first = max(0, int(offset * rate))
        last = min(count, int((offset + 0.11) * rate))
        freq = base + click_index * 41.0 + rng.uniform(-8.0, 8.0)
        phase = 0.0
        previous = 0.0
        pan = -0.52 + (click_index / max(1, clicks - 1)) * 1.04
        gl = math.sqrt(max(0.0, (1.0 - pan) * 0.5))
        gr = math.sqrt(max(0.0, (1.0 + pan) * 0.5))
        for index in range(first, last):
            t = index / rate - offset
            noise = rng.uniform(-1.0, 1.0)
            high = noise - previous
            previous = noise
            env = math.exp(-t * (26.0 + click_index * 3.4)) * min(1.0, t / 0.002)
            phase += 2.0 * math.pi * freq / rate
            ping = math.sin(phase) * 0.46
            value = env * (high * 0.66 + ping) * (0.25 if click_index == 0 else 0.16)
            buf[index * 2] += value * gl
            buf[index * 2 + 1] += value * gr
    return buf, 2


def _synth_land():
    """A soft wooden thud and click when the dice come to rest."""
    rate = AUDIO_RATE
    count = int(0.42 * rate)
    buf = [0.0] * (count * 2)
    rng = random.Random(24680)
    for index in range(count):
        t = index / rate
        env = math.exp(-t * 18.0) * min(1.0, t / 0.002)
        phase = 2.0 * math.pi * (64.0 + 70.0 * math.exp(-t * 30.0)) * t
        thud = math.sin(phase) * 0.82 + 0.18 * math.sin(phase * 2.0)
        click = rng.uniform(-1.0, 1.0) * math.exp(-t * 95.0) * 0.30
        value = env * (thud + click) * 0.30
        buf[index * 2] += value * 0.92
        buf[index * 2 + 1] += value * 0.78
    return buf, 2


def _synth_crit():
    """A bright rising flourish for critical hits."""
    buf, channels = _synth_chime(
        (659.25, 830.61, 987.77, 1318.51, 1661.22),
        step=0.055, tail=0.34)
    rate = AUDIO_RATE
    count = len(buf) // 2
    for index in range(count):
        t = index / rate
        env = math.exp(-t * 3.2) * min(1.0, t / 0.01)
        sweep = math.sin(2.0 * math.pi * (220.0 + 900.0 * t) * t)
        value = sweep * env * 0.10
        buf[index * 2] += value
        buf[index * 2 + 1] += value * 0.82
    return buf, channels


def _synth_jackpot():
    """A coin-cascade jackpot sting."""
    buf, channels = _synth_chime(
        (1046.50, 1318.51, 1567.98, 2093.00, 2637.02, 3135.96, 2093.00),
        step=0.045, tail=0.42)
    rate = AUDIO_RATE
    count = len(buf) // 2
    rng = random.Random(777)
    for index in range(count):
        t = index / rate
        env = math.exp(-t * 5.0)
        sparkle = rng.uniform(-1.0, 1.0) * env * 0.045
        buf[index * 2] += sparkle
        buf[index * 2 + 1] += sparkle * 0.7
    return buf, channels


def _synth_rebirth():
    """A wide ascending sweep plus a major chord for prestige."""
    buf, channels = _synth_chime(
        (261.63, 329.63, 392.00, 523.25, 659.25, 783.99),
        step=0.06, tail=0.85)
    rate = AUDIO_RATE
    count = len(buf) // 2
    phase = 0.0
    for index in range(count):
        t = index / rate
        progress = min(1.0, t / 1.15)
        freq = 90.0 + 520.0 * (progress ** 1.8)
        phase += 2.0 * math.pi * freq / rate
        env = math.sin(math.pi * min(1.0, t / 1.15)) * 0.16
        value = math.sin(phase) * env
        buf[index * 2] += value
        buf[index * 2 + 1] += value
    return buf, channels


def _synth_star():
    """A glassy sparkle used when the full-screen star explodes."""
    return _synth_chime((1046.50, 1318.51, 1567.98, 2093.00, 2637.02),
                        step=0.042, tail=0.55)


def _synth_combo():
    """A tiny ascending tick for combo milestones."""
    return _synth_chime((880.00, 1318.51), step=0.035, tail=0.08)


AUDIO_ASSET_TAG = "v4"

SFX_KEYS = (
    "roll", "roll2", "roll3", "land", "buy", "tier", "big",
    "crit", "jackpot", "rebirth", "star", "combo",
)

AUDIO_FILES = {}
for _index in range(len(MUSIC_TRACKS)):
    AUDIO_FILES[f"music{_index}"] = f"music_{_index}_{AUDIO_ASSET_TAG}.wav"
AUDIO_FILES.update({
    key: f"sfx_{key}_{AUDIO_ASSET_TAG}.wav" for key in SFX_KEYS
})

AUDIO_BUILDERS = {
    f"music{_index}": (lambda track=track: _synth_music(track))
    for _index, track in enumerate(MUSIC_TRACKS)
}
AUDIO_BUILDERS.update({
    "roll": _synth_roll,
    "roll2": lambda: _synth_roll_variant(seed=303, clicks=7, base=155.0,
                                          dur=0.56, spread=0.062),
    "roll3": lambda: _synth_roll_variant(seed=707, clicks=5, base=205.0,
                                          dur=0.46, spread=0.085),
    "land": _synth_land,
    "buy": lambda: _synth_chime((660.00, 990.00), step=0.075, tail=0.18),
    "tier": lambda: _synth_chime((523.25, 659.25, 783.99, 1046.50),
                                 step=0.085, tail=0.35),
    "big": lambda: _synth_chime(
        (523.25, 659.25, 783.99, 1046.50, 1318.51, 1567.98),
        step=0.075, tail=0.55),
    "crit": _synth_crit,
    "jackpot": _synth_jackpot,
    "rebirth": _synth_rebirth,
    "star": _synth_star,
    "combo": _synth_combo,
})


class AudioEngine:
    """Queue-driven MCI player.

    Windows MCI aliases only work on the thread that opened them: calls from
    another thread fail with error 263. Every MCI command therefore runs on one
    dedicated audio worker; the rest of the game only updates state and queues
    work. This also makes track changes and looping reliable.
    """

    def __init__(self, music_volume=DEFAULT_MUSIC_VOLUME,
                 sfx_volume=DEFAULT_SFX_VOLUME, track=0):
        self.music_volume = max(0, min(100, int(music_volume)))
        self.sfx_volume = max(0, min(100, int(sfx_volume)))
        try:
            track = int(track)
        except (TypeError, ValueError):
            track = 0
        self.music_track = max(0, min(len(MUSIC_TRACKS) - 1, track))
        self.available = False
        self.music_playing = False
        self._ctypes = None
        self._winmm = None
        self._music_alias = ""
        self._preopened_alias = ""
        self._preopened_track = -1
        self._sfx_aliases = {}
        self._samples = {}
        self._commands = queue.Queue()
        self._worker = None
        self._closing = False
        self._music_wanted = False
        self._music_deadline = 0.0
        self._music_retry_at = 0.0
        self._alias_seq = 0
        if os.name != "nt" or os.environ.get("RFL_DISABLE_AUDIO") == "1":
            return
        self._worker = threading.Thread(
            target=self._run, name="rfl-audio", daemon=True)
        self._worker.start()

    # -- worker plumbing ---------------------------------------------------
    def _post(self, *command):
        worker = self._worker
        if worker is None or not worker.is_alive():
            return False
        if self._closing and command[0] != "quit":
            return False
        self._commands.put(command)
        return True

    def _mci(self, command):
        if self._winmm is None:
            return 1, ""
        buffer = self._ctypes.create_unicode_buffer(256)
        code = self._winmm.mciSendStringW(command, buffer, 255, None)
        return int(code), buffer.value

    def _next_alias(self, prefix):
        self._alias_seq += 1
        return f"{prefix}{os.getpid()}x{self._alias_seq}"

    def _ensure_assets(self):
        os.makedirs(AUDIO_DIR, exist_ok=True)
        for key in SFX_KEYS:
            path = os.path.join(AUDIO_DIR, AUDIO_FILES[key])
            if not os.path.exists(path) or os.path.getsize(path) < 64:
                samples, channels = AUDIO_BUILDERS[key]()
                _write_audio(path, samples, channels)
            self._samples[key] = _read_pcm(path)

    def _load_music_assets(self, first_track):
        order = [(int(first_track) + step) % len(MUSIC_TRACKS)
                 for step in range(len(MUSIC_TRACKS))]
        for index in order:
            if self._closing:
                return
            key = self._music_key(index)
            path = os.path.join(AUDIO_DIR, AUDIO_FILES[key])
            try:
                if not os.path.exists(path) or os.path.getsize(path) < 64:
                    samples, channels = AUDIO_BUILDERS[key]()
                    _write_audio(path, samples, channels)
                self._samples[key] = _read_pcm(path)
            except Exception:
                continue

    def _volume_path(self, key):
        return os.path.join(
            AUDIO_DIR, f"{key}_{AUDIO_ASSET_TAG}_play.wav")

    def _write_volume_file(self, key, volume):
        path = self._volume_path(key)
        _write_scaled_pcm(path, self._samples[key], volume / 100.0)
        return path

    def _run(self):
        try:
            import ctypes
            from ctypes import wintypes
            winmm = ctypes.WinDLL("winmm")
            winmm.mciSendStringW.argtypes = [
                wintypes.LPCWSTR, wintypes.LPWSTR, wintypes.UINT,
                wintypes.HWND]
            winmm.mciSendStringW.restype = wintypes.UINT
            self._ctypes = ctypes
            self._winmm = winmm
            self._ensure_assets()
            if self._closing:
                return
            self._open_sfx_now(self.sfx_volume)
            self.available = True
            # Music files are much larger than effects. Load/render them on a
            # separate thread so effects and the UI respond immediately; the
            # current track is prepared first.
            threading.Thread(
                target=self._load_music_assets, args=(self.music_track,),
                name="rfl-music-assets", daemon=True).start()
        except Exception:
            self._winmm = None
            self.available = False
            return

        while not self._closing:
            try:
                command = self._commands.get(timeout=0.03)
            except queue.Empty:
                command = None
            if command:
                try:
                    self._handle_command(command)
                except Exception:
                    pass
                if command[0] == "quit":
                    break
            try:
                self._service_music()
            except Exception:
                pass

        self._stop_music_now()
        self._close_sfx_now()
        self.available = False
        self.music_playing = False

    def _handle_command(self, command):
        name = command[0]
        if name == "music_start":
            self._music_wanted = True
        elif name == "music_stop":
            self._music_wanted = False
            self._stop_music_now()
        elif name == "music_volume":
            self.music_volume = max(0, min(100, int(command[1])))
            self._stop_music_now()
            if self.music_volume > 0:
                self._music_wanted = True
            else:
                self._music_wanted = False
        elif name == "music_track":
            track = max(0, min(len(MUSIC_TRACKS) - 1, int(command[1])))
            self._stop_music_now()
            self.music_track = track
            self._music_wanted = self.music_volume > 0
        elif name == "sfx_volume":
            self.sfx_volume = max(0, min(100, int(command[1])))
            if self.sfx_volume <= 0:
                self._close_sfx_now()
            else:
                self._open_sfx_now(self.sfx_volume)
        elif name == "sfx":
            self._play_sfx_now(str(command[1]))
        elif name == "quit":
            self._music_wanted = False

    # -- music -------------------------------------------------------------
    @property
    def track_name(self):
        if 0 <= self.music_track < len(MUSIC_TRACKS):
            return MUSIC_TRACKS[self.music_track]["name"]
        return MUSIC_TRACKS[0]["name"]

    def _music_key(self, index=None):
        index = self.music_track if index is None else index
        return f"music{int(index)}"

    def _stop_music_now(self):
        preopened = self._preopened_alias
        self._preopened_alias = ""
        self._preopened_track = -1
        if preopened:
            self._mci(f"stop {preopened}")
            self._mci(f"close {preopened}")
        alias = self._music_alias
        self._music_alias = ""
        self._music_deadline = 0.0
        self.music_playing = False
        if alias:
            self._mci(f"stop {alias}")
            self._mci(f"close {alias}")

    def _start_music_alias(self, alias, track):
        code, _ = self._mci(f"play {alias}")
        if code:
            self._mci(f"close {alias}")
            return False
        self._music_alias = alias
        self.music_track = max(0, min(len(MUSIC_TRACKS) - 1, int(track)))
        self.music_playing = True
        code, length = self._mci(f"status {alias} length")
        try:
            seconds = max(1.0, int(length) / 1000.0)
        except (TypeError, ValueError):
            seconds = 10.0
        self._music_deadline = time.monotonic() + max(0.5, seconds - 0.05)
        return True

    def _open_music_now(self, track):
        self._stop_music_now()
        track = max(0, min(len(MUSIC_TRACKS) - 1, int(track)))
        key = self._music_key(track)
        if self.music_volume <= 0 or key not in self._samples:
            return False
        path = self._write_volume_file(key, self.music_volume)
        alias = self._next_alias("rflmusic")
        code, _ = self._mci(f'open "{path}" type waveaudio alias {alias}')
        if code:
            return False
        return self._start_music_alias(alias, track)

    def _preopen_next_music(self):
        if self._preopened_alias or not self._music_alias:
            return
        next_track = (self.music_track + 1) % len(MUSIC_TRACKS)
        key = self._music_key(next_track)
        if key not in self._samples:
            return
        path = self._write_volume_file(key, self.music_volume)
        alias = self._next_alias("rflmusic")
        code, _ = self._mci(f'open "{path}" type waveaudio alias {alias}')
        if code == 0:
            self._preopened_alias = alias
            self._preopened_track = next_track

    def _advance_music_now(self):
        old_alias = self._music_alias
        self._music_alias = ""
        self._music_deadline = 0.0
        self.music_playing = False
        if old_alias:
            self._mci(f"stop {old_alias}")
            self._mci(f"close {old_alias}")
        preopened = self._preopened_alias
        preopened_track = self._preopened_track
        self._preopened_alias = ""
        self._preopened_track = -1
        if preopened and self._start_music_alias(preopened, preopened_track):
            return
        next_track = (self.music_track + 1) % len(MUSIC_TRACKS)
        if not self._open_music_now(next_track):
            self._music_retry_at = time.monotonic() + 0.5

    def _service_music(self):
        if not self._music_wanted or self.music_volume <= 0:
            if self._music_alias or self._preopened_alias:
                self._stop_music_now()
            return
        now = time.monotonic()
        if not self._music_alias:
            if now >= self._music_retry_at:
                if not self._open_music_now(self.music_track):
                    self._music_retry_at = now + 0.5
            return
        if self._music_deadline:
            if (not self._preopened_alias
                    and now >= self._music_deadline - 1.0):
                self._preopen_next_music()
            if now >= self._music_deadline:
                self._advance_music_now()

    # -- effects -----------------------------------------------------------
    def _close_sfx_now(self):
        aliases = list(self._sfx_aliases.values())
        self._sfx_aliases = {}
        for alias in aliases:
            self._mci(f"stop {alias}")
            self._mci(f"close {alias}")

    def _open_sfx_now(self, volume):
        self._close_sfx_now()
        if volume <= 0:
            return
        for key in SFX_KEYS:
            if key not in self._samples:
                continue
            path = self._write_volume_file(key, volume)
            alias = self._next_alias(f"rflsfx{key}")
            code, _ = self._mci(f'open "{path}" type waveaudio alias {alias}')
            if code == 0:
                self._sfx_aliases[key] = alias

    def _play_sfx_now(self, key):
        alias = self._sfx_aliases.get(key)
        if not alias:
            return
        code, _ = self._mci(f"seek {alias} to start")
        if code == 0:
            code, _ = self._mci(f"play {alias}")
        if code:
            # A device alias can expire on some drivers. Reopen once, then
            # play the effect from the fresh alias.
            self._open_sfx_now(self.sfx_volume)
            alias = self._sfx_aliases.get(key)
            if alias:
                self._mci(f"seek {alias} to start")
                self._mci(f"play {alias}")

    # -- public API --------------------------------------------------------
    def start_music(self):
        if self.music_volume <= 0:
            return
        self._music_wanted = True
        self._post("music_start")

    def stop_music(self):
        self._music_wanted = False
        self._post("music_stop")

    def set_music_volume(self, value):
        value = max(0, min(100, int(round(value))))
        changed = value != self.music_volume
        self.music_volume = value
        if value <= 0:
            self._music_wanted = False
            self._post("music_stop")
            return
        self._music_wanted = True
        if changed:
            self._post("music_volume", value)
        else:
            self._post("music_start")

    def next_track(self):
        """Skip to the next playlist song and keep playing."""
        if self._worker is None or not self._worker.is_alive():
            return False
        self.music_track = (self.music_track + 1) % len(MUSIC_TRACKS)
        self._music_wanted = self.music_volume > 0
        self._post("music_track", self.music_track)
        return True

    def set_sfx_volume(self, value):
        value = max(0, min(100, int(round(value))))
        changed = value != self.sfx_volume
        self.sfx_volume = value
        if changed:
            self._post("sfx_volume", value)

    def play_sfx(self, key):
        if self.sfx_volume <= 0 or not self.available:
            return
        self._post("sfx", key)

    def close(self):
        self._closing = True
        self._music_wanted = False
        self._post("quit")
        worker = self._worker
        if worker is not None and worker.is_alive():
            worker.join(timeout=5.0)
        self.available = False
        self.music_playing = False


class RollForLuck:
    def __init__(self, root):
        self.root = root
        self.state = self.load_state()

        self.feed = deque(maxlen=60)
        self.earn_window = deque()

        # The hosted board talks to dreamlo over plain HTTP. Work happens on
        # daemon threads and results are handed back through this queue, so a
        # slow connection can never freeze the Tk event loop.
        self._net_queue = queue.Queue()
        self._public_entries = []
        self._public_fetching = False
        self._public_publishing = False
        self._public_clearing = False
        self._public_last_fetch = 0.0
        self._public_last_update = 0.0
        self._public_last_publish = 0.0
        self._public_error = ""
        self._public_publish_error = ""
        self._public_deleting = set()
        self._public_dirty = False
        self._public_name_conflict = False
        self._public_loaded = False
        self._pending_public_delete = ""
        self._public_last_meta = 0.0
        self._lb_view = "world" if self.state.get("public_on", True) else "personal"

        # Full save files are mirrored to a private cloud namespace. These
        # flags keep that traffic off the Tk thread and separate from the
        # public score board.
        self._cloud_dirty = bool(self.state.get("public_owner"))
        self._cloud_fetching = False
        self._cloud_publishing = False
        self._cloud_admin_fetching = False
        self._cloud_resetting = False
        self._cloud_last_fetch = 0.0
        self._cloud_last_sync = 0.0
        self._cloud_startup_sync = True
        self._cloud_ready = False
        self._cloud_hold_adopt = False
        self._cloud_publish_reset_epoch = 0
        self._cloud_status = ""
        self._cloud_error = ""
        self._cloud_manager_win = None
        self._cloud_manager_list = None
        self._cloud_manager_text = None
        self._cloud_manager_status = None
        self._cloud_manager_records = []
        self._cloud_manager_path = ""
        self._applying_global_reset = False

        # GitHub update checker. A stale client may still read the world board
        # but cannot publish new scores until it updates.
        self._update_checking = False
        self._update_last_check = 0.0
        self._update_required = False
        self._update_info = {}
        self._update_remote_version = ""
        self._update_prompted = False
        self._update_downloading = False
        self._update_error = ""
        self._update_gate_active = bool(
            UPDATE_CHECK_ENABLED
            and os.environ.get("RFL_DISABLE_UPDATE") != "1")
        self._update_gate_until = time.time() + 12.0

        self._admin_unlocked = False
        self._owner_unlocked = False
        self._owner_password_path = OWNER_PASSWORD_PATH
        ensure_owner_password(self._owner_password_path)
        self._season_seen = season_index()

        self._scene_active = False
        self._scene_data = None
        self._scene_job = None
        self._color_job = None
        self._particle_job = None
        self._star_job = None
        self._star_intro_job = None
        self._fly_job = None
        self._shake_job = None
        self._name_job = None
        self._particles = []
        self._last_particle = 0.0
        self._last_burst = 0.0
        self._last_chime = 0.0
        self._last_auto = 0.0
        self._suppress_auto_until = 0.0
        self._last_save = 0.0
        self._dirty = False
        if not self.state.get("public_owner"):
            self.state["public_owner"] = new_public_owner()
            self._dirty = True
        self._has_result = False
        self._chosen_tab = "roll"
        self._result_visible = False
        self._result_labels = []
        self._result_text_base = []
        self._result_char_specs = []
        self._result_name_item = None
        self._result_tier_item = None
        self._result_name_center = (0.0, 0.0)
        self._result_tier_center = (0.0, 0.0)
        self._result_star_visible = False
        self._result_star_center = (110.0, 110.0)
        self._result_text_width = 420
        self._result_text_height = 58
        self._shake_amp = 0.0
        self._shake_interval = 60
        self._shake_phase = 0.0
        self._fly_tier = 0
        self._fly_landed = set()
        self._name_shake_amp = 4
        self._name_shake_delay = 25
        self._result_tier = 0
        self._result_palette = ["#ffffff", "#8fe6ff", "#ff8fd8"]
        self._result_accent = "#8fe6ff"
        self._result_rainbow = False
        self._anim_phase = 0.0
        self._star_angle = 0.0
        self._star_scale = 1.0
        self._star_intro_result = None
        self._star_boom_fired = False
        self._star_style = "classic"
        self._fx_sparks = []
        self._bg_job = None
        self._bg_stars = []
        self._bg_key = (0, 0, "")
        self._idle_job = None
        self._idle_start = 0.0
        self._idle_face = 3
        self._combo_count = 0
        self._last_combo_time = 0.0
        self._combo_peak = 0
        self._combo_job = None
        self._viz_job = None
        self._viz_phase = 0.0
        self._last_result = None
        self._force_next = None
        self._force_crit = False
        self._force_jackpot = False
        self.admin_force_crit_btn = None
        self.admin_force_jackpot_btn = None
        self._admin_win = None
        self._audio = None
        self._audio_starting = False
        self._audio_closing = False
        self._music_track_shown = -1

        self.root.title(f"Roll for Luck v{GAME_VERSION}")
        self.root.configure(bg=BG)
        self.root.geometry("820x700")
        self.root.minsize(760, 660)
        self.root.protocol("WM_DELETE_WINDOW", self.on_close)
        self.root.bind("<Return>", self._on_enter)
        self.root.bind("<Control-Shift-A>", self.open_admin)

        style = ttk.Style(self.root)
        try:
            style.theme_use("clam")
        except tk.TclError:
            pass
        style.configure(
            "Vertical.TScrollbar",
            background=PANEL2, troughcolor=BG, bordercolor=BG, arrowcolor=MUTED,
        )

        self._build_ui()
        self._refresh_username_ui()
        self._refresh_stats()
        self._refresh_upgrade_cards()
        self._refresh_index()
        self._update_fast_button()
        self._update_auto_button()
        self._update_settings_buttons()
        self._update_lp_badges()
        self._check_season_rollover()
        self._public_dirty = self._public_needs_publish()

        self.root.after(120, self._draw_idle_scene)
        self.root.after(320, self._viz_step)
        self.root.after(250, self._init_audio)
        self.root.after(250, self._tick)
        self.root.after(150, self._auto_tick)
        if self._public_available():
            # Fetch early so duplicate names are caught before the first
            # automatic publish of this session.
            self.root.after(1500, lambda: self._request_public_board(force=True))
        if self._cloud_available():
            self.root.after(1100, lambda: self._request_cloud_self(startup=True))
        if self._update_enabled():
            self.root.after(300, self._request_update_check)

    # ------------------------------------------------------------------ save
    def load_state(self):
        try:
            with open(SAVE_PATH, "r", encoding="utf-8") as f:
                data = json.load(f)
        except (OSError, ValueError):
            return default_state()
        st = state_from_mapping(data)
        if st["cloud_local_epoch"] <= 0:
            try:
                st["cloud_local_epoch"] = max(
                    0, int(os.path.getmtime(SAVE_PATH)))
            except OSError:
                pass
        return st

    def save_state(self):
        try:
            now = time.time()
            if not self.state.get("cloud_local_epoch"):
                self.state["cloud_local_epoch"] = int(now)
            else:
                self.state["cloud_local_epoch"] = max(
                    _coerce_int(self.state.get("cloud_local_epoch", 0)),
                    int(now))
            with open(SAVE_PATH, "w", encoding="utf-8") as f:
                json.dump(self.state, f, indent=2, default=_json_default)
            self._dirty = False
            self._last_save = now
            self._cloud_dirty = True
        except OSError:
            pass

    # -------------------------------------------------------------------- ui
    def _build_ui(self):
        top = tk.Frame(self.root, bg=BG)
        top.pack(fill="x", padx=16, pady=(12, 6))
        tk.Label(top, text="🎲 ROLL FOR LUCK", font=("Segoe UI", 16, "bold"),
                 bg=BG, fg=TEXT).pack(side="left")
        tk.Label(top, text=f"v{GAME_VERSION} · HARD MODE",
                 font=("Segoe UI", 8, "bold"),
                 bg=PANEL, fg="#ff9fb0", padx=6, pady=2).pack(
            side="left", padx=(8, 0), pady=(4, 0))
        self.user_badge = tk.Label(top, text="👤 Player",
                                   font=("Segoe UI", 9, "bold"),
                                   bg=BG, fg=MUTED)
        self.user_badge.pack(side="left", padx=(12, 0), pady=(4, 0))
        self.lp_badge = tk.Label(top, text="💎 0 LP", font=("Segoe UI", 12, "bold"),
                                 bg=PANEL2, fg=ACCENT, padx=12, pady=4)
        self.lp_badge.pack(side="right")
        self.reset_btn = tk.Button(
            top, text="⟲ RESET", font=("Segoe UI", 9, "bold"), bd=0,
            padx=10, pady=4, bg=PANEL, fg="#ff9fb0", cursor="hand2",
            activebackground="#3a2030", activeforeground="#ffffff",
            command=self.reset_save,
        )
        self.reset_btn.pack(side="right", padx=(0, 8))
        self.viz_canvas = tk.Canvas(
            top, width=78, height=22, bg=BG, highlightthickness=0)
        self.viz_canvas.pack(side="right", padx=(0, 10), pady=(2, 0))

        accent_line = tk.Frame(self.root, bg="#2b3563", height=1)
        accent_line.pack(fill="x", padx=16, pady=(6, 0))

        tabbar = tk.Frame(self.root, bg=BG)
        tabbar.pack(fill="x", padx=16, pady=(6, 0))
        self.tabbar = tabbar

        self.update_banner = tk.Frame(
            self.root, bg="#3a2b10", highlightthickness=1,
            highlightbackground="#ffd166")
        self.update_banner_label = tk.Label(
            self.update_banner, text="", font=("Segoe UI", 9, "bold"),
            bg="#3a2b10", fg="#ffe1a3", anchor="w", justify="left")
        self.update_banner_label.pack(
            side="left", fill="x", expand=True, padx=(10, 6), pady=6)
        self.update_banner_btn = tk.Button(
            self.update_banner, text="UPDATE NOW",
            font=("Segoe UI", 9, "bold"), bd=0, padx=10, pady=4,
            bg="#ffd166", fg="#241a04", cursor="hand2",
            activebackground="#ffe7a3", activeforeground="#241a04",
            command=self._confirm_update)
        self.update_banner_btn.pack(side="right", padx=(0, 8), pady=5)

        self.tab_buttons = {}
        for key, label in (("roll", "🎲 Roll"), ("upgrades", "🛒 Upgrades"),
                           ("index", "📖 Index"), ("leaderboard", "🏆 Leaders"),
                           ("settings", "⚙ Settings")):
            btn = tk.Button(
                tabbar, text=label, font=("Segoe UI", 11, "bold"), bd=0,
                padx=18, pady=6, bg=PANEL, fg=MUTED, cursor="hand2",
                activebackground=PANEL2, activeforeground=TEXT,
                command=lambda k=key: self.show_tab(k),
            )
            btn.pack(side="left", padx=(0, 6))
            self.tab_buttons[key] = btn

        self.content = tk.Frame(self.root, bg=BG)
        self.content.pack(fill="both", expand=True, padx=16, pady=(8, 14))
        self.pages = {}
        for key in ("roll", "upgrades", "index", "leaderboard", "settings"):
            page = tk.Frame(self.content, bg=BG)
            page.place(relx=0, rely=0, relwidth=1, relheight=1)
            self.pages[key] = page
        self._build_roll_page(self.pages["roll"])
        self._build_upgrades_page(self.pages["upgrades"])
        self._build_index_page(self.pages["index"])
        self._build_leaderboard_page(self.pages["leaderboard"])
        self._build_settings_page(self.pages["settings"])
        self.show_tab("roll")

    def show_tab(self, key):
        self._chosen_tab = key
        self.pages[key].tkraise()
        for k, btn in self.tab_buttons.items():
            btn.configure(bg=PANEL2 if k == key else PANEL,
                          fg=TEXT if k == key else MUTED)
        if key == "upgrades":
            self._refresh_upgrade_cards()
        elif key == "index":
            self._refresh_index()
        elif key == "leaderboard":
            self._refresh_leaderboard()
            self._request_public_board()
        elif key == "settings":
            self._update_settings_buttons()
            self._refresh_username_ui()

    # ------------------------------------------------------------- roll page
    def _build_roll_page(self, page):
        self.scene_frame = tk.Frame(page, bg=BG, highlightthickness=1,
                                    highlightbackground=PANEL2)
        self.scene_frame.pack(fill="both", expand=True, pady=(4, 8))

        self.canvas = tk.Canvas(self.scene_frame, bg=BG, highlightthickness=0)
        self.canvas.pack(fill="both", expand=True)
        self.canvas.bind("<Configure>", self._on_canvas_resize)

        # Result text and the star are painted straight onto the scene canvas.
        # Tk frames are always opaque, so an overlay frame would put a dark
        # plate over the backdrop behind the "1 in ..." text.
        self.fx_canvas = tk.Canvas(self.scene_frame, bg=BG, highlightthickness=0)
        self.fx_canvas.place(relx=0, rely=0, relwidth=1, relheight=1)
        self.fx_canvas.place_forget()

        stats = tk.Frame(page, bg=BG)
        stats.pack(fill="x", pady=(0, 8))
        for col in range(6):
            stats.grid_columnconfigure(col, weight=1, uniform="stat")
        self.stat_labels = {}
        stat_specs = (
            ("rolls", "ROLLS", "🎲", "#5aa9ff"),
            ("best", "BEST ROLL", "🌟", "#ffd166"),
            ("lpsec", "LP / SEC", "💠", "#7dffd0"),
            ("total_lp", "TOTAL LP", "💎", "#c17bff"),
            ("rebirths", "REBIRTHS", "🔄", "#ff9fd6"),
            ("luck", "LUCK", "🍀", "#9dffc4"),
        )
        for col, (key, label, icon, accent) in enumerate(stat_specs):
            cell = tk.Frame(stats, bg=PANEL, padx=5, pady=6)
            cell.grid(row=0, column=col, sticky="ew",
                      padx=(0 if col == 0 else 5, 0))
            tk.Frame(cell, bg=accent, height=2).pack(fill="x", pady=(0, 4))
            tk.Label(cell, text=f"{icon} {label}", font=("Segoe UI", 7, "bold"),
                     bg=PANEL, fg=MUTED).pack()
            value = tk.Label(cell, text="—", font=("Segoe UI", 11, "bold"),
                             bg=PANEL, fg=TEXT)
            value.pack()
            self.stat_labels[key] = value

        feedrow = tk.Frame(page, bg=BG)
        feedrow.pack(fill="x", pady=(0, 8))
        tk.Label(feedrow, text="RECENT:", font=("Segoe UI", 9, "bold"),
                 bg=BG, fg=MUTED).pack(side="left", anchor="n", pady=(2, 0))
        self.feed_frame = tk.Frame(feedrow, bg=BG)
        self.feed_frame.pack(side="left", anchor="n", padx=(8, 0))

        controls = tk.Frame(page, bg=BG)
        controls.pack(fill="x")
        combo_box = tk.Frame(controls, bg=BG)
        combo_box.pack(side="left", pady=(0, 6))
        self.combo_label = tk.Label(
            combo_box, text="COMBO ×1.00", font=("Segoe UI", 9, "bold"),
            bg=BG, fg=MUTED)
        self.combo_label.pack(side="left", padx=(0, 8))
        self.combo_bar = tk.Canvas(
            combo_box, width=130, height=7, bg=BG, highlightthickness=0)
        self.combo_bar.pack(side="left", pady=(2, 0))
        self._draw_combo_bar(0.0)
        self.fast_btn = tk.Button(
            controls, text="⚡ FAST: OFF", font=("Segoe UI", 9, "bold"), bd=0,
            padx=10, pady=4, bg=PANEL, fg=MUTED, cursor="hand2",
            command=self.toggle_fast,
        )
        self.fast_btn.pack(side="right", pady=(0, 6))
        self.auto_btn = tk.Button(
            controls, text="🔒 AUTO", font=("Segoe UI", 9, "bold"), bd=0,
            padx=10, pady=4, bg=PANEL, fg=MUTED, cursor="hand2",
            command=self.toggle_auto,
        )
        self.auto_btn.pack(side="right", padx=(0, 8), pady=(0, 6))

        self.roll_glow = tk.Frame(page, bg="#2b3563")
        self.roll_glow.pack(fill="x", side="bottom", pady=(2, 0))
        self.roll_btn = tk.Button(
            self.roll_glow, text="🎲  ROLL", font=("Segoe UI", 20, "bold"),
            bd=0, pady=12, bg="#2b3563", fg=TEXT, cursor="hand2",
            activebackground="#39447c", activeforeground=TEXT,
            command=self.do_roll,
        )
        self.roll_btn.pack(fill="x", padx=2, pady=2)

    def _on_canvas_resize(self, event):
        self._draw_background()
        has_result_items = (self._result_char_specs
                            or self._result_name_item is not None)
        # Do not start the idle die over a result that is still flying in.
        if (not self._scene_active and not self._has_result
                and not has_result_items):
            self._draw_idle_scene()
        if has_result_items:
            self._layout_result()

    # --------------------------------------------------------- upgrades page
    def _build_upgrades_page(self, page):
        header = tk.Frame(page, bg=BG)
        header.pack(fill="x", pady=(4, 8))
        tk.Label(header,
                 text=(f"{len(UPGRADE_ORDER)} permanent upgrades. "
                       "Costs scale hard — plan a long climb."),
                 font=("Segoe UI", 10), bg=BG, fg=MUTED).pack(side="left")
        self.up_lp = tk.Label(header, text="💎 0 LP", font=("Segoe UI", 12, "bold"),
                              bg=BG, fg=ACCENT)
        self.up_lp.pack(side="right")

        wrap = tk.Frame(page, bg=BG)
        wrap.pack(fill="both", expand=True)
        self.up_canvas = tk.Canvas(wrap, bg=BG, highlightthickness=0)
        scrollbar = ttk.Scrollbar(wrap, orient="vertical", command=self.up_canvas.yview)
        self.up_inner = tk.Frame(self.up_canvas, bg=BG)
        self.up_inner_id = self.up_canvas.create_window((0, 0), window=self.up_inner, anchor="nw")
        self.up_canvas.configure(yscrollcommand=scrollbar.set)
        self.up_canvas.pack(side="left", fill="both", expand=True)
        scrollbar.pack(side="right", fill="y")
        self.up_inner.bind(
            "<Configure>",
            lambda e: self.up_canvas.configure(scrollregion=self.up_canvas.bbox("all")),
        )
        self.up_canvas.bind(
            "<Configure>",
            lambda e: self.up_canvas.itemconfigure(self.up_inner_id, width=e.width),
        )
        self.up_canvas.bind_all("<MouseWheel>", self._on_mousewheel)

        self.up_buttons = {}
        for group_name, group_keys in UPGRADE_GROUPS:
            tk.Label(self.up_inner, text=group_name,
                     font=("Segoe UI", 8, "bold"), bg=BG, fg="#7d8fc4",
                     anchor="w").pack(fill="x", padx=2, pady=(8, 4))
            for key in group_keys:
                spec = UPGRADES[key]
                card = tk.Frame(self.up_inner, bg=PANEL, padx=12, pady=10)
                card.pack(fill="x", pady=(0, 8))
                left = tk.Frame(card, bg=PANEL)
                left.pack(side="left", fill="x", expand=True)
                tk.Label(left, text=spec["name"], font=("Segoe UI", 12, "bold"),
                         bg=PANEL, fg=TEXT, anchor="w").pack(fill="x")
                tk.Label(left, text=spec["desc"], font=("Segoe UI", 9),
                         bg=PANEL, fg=MUTED, anchor="w", justify="left").pack(fill="x")
                info = tk.Label(left, text="", font=("Segoe UI", 9, "bold"),
                                bg=PANEL, fg=ACCENT, anchor="w")
                info.pack(fill="x", pady=(2, 0))
                btn = tk.Button(card, text="", font=("Segoe UI", 10, "bold"), bd=0,
                                padx=10, pady=8, cursor="hand2", bg="#33427a", fg=TEXT,
                                command=lambda k=key: self.buy_upgrade(k))
                btn.pack(side="right", padx=(10, 0))
                self.up_buttons[key] = {"btn": btn, "info": info}

        rcard = tk.Frame(self.up_inner, bg="#2a1f38", padx=12, pady=10)
        rcard.pack(fill="x", pady=(4, 12))
        rleft = tk.Frame(rcard, bg="#2a1f38")
        rleft.pack(side="left", fill="x", expand=True)
        tk.Label(rleft, text="🔄 Rebirth", font=("Segoe UI", 12, "bold"),
                 bg="#2a1f38", fg="#ffb3f0", anchor="w").pack(fill="x")
        tk.Label(rleft, text="Reset this life for permanent luck. Each rebirth is worth a little less than the last; your Index and best roll are kept.",
                 font=("Segoe UI", 9), bg="#2a1f38", fg=MUTED,
                 anchor="w", justify="left").pack(fill="x")
        self.rebirth_info = tk.Label(rleft, text="", font=("Segoe UI", 9, "bold"),
                                     bg="#2a1f38", fg="#ffb3f0", anchor="w")
        self.rebirth_info.pack(fill="x", pady=(2, 0))
        bulk = tk.Frame(rleft, bg="#2a1f38")
        bulk.pack(fill="x", pady=(5, 0))
        tk.Label(bulk, text="Bulk:", font=("Segoe UI", 9, "bold"),
                 bg="#2a1f38", fg=MUTED).pack(side="left", padx=(0, 4))
        self.rebirth_bulk_entry = tk.Entry(
            bulk, font=("Segoe UI", 9), bg=PANEL2, fg=TEXT,
            insertbackground=TEXT, width=6, bd=0, relief="flat")
        self.rebirth_bulk_entry.pack(side="left", ipady=4, padx=(0, 5))
        self.rebirth_bulk_entry.insert(0, "5")
        self.rebirth_bulk_btn = tk.Button(
            bulk, text="REBIRTH ×N", font=("Segoe UI", 9, "bold"), bd=0,
            padx=8, pady=4, bg="#4a3068", fg=TEXT, cursor="hand2",
            command=self.do_rebirth_bulk)
        self.rebirth_bulk_btn.pack(side="left", padx=(0, 5))
        self.rebirth_max_btn = tk.Button(
            bulk, text="MAX", font=("Segoe UI", 9, "bold"), bd=0,
            padx=8, pady=4, bg="#4a3068", fg=TEXT, cursor="hand2",
            command=lambda: self.do_rebirth_bulk(maximum=True))
        self.rebirth_max_btn.pack(side="left")
        self.rebirth_btn = tk.Button(
            rcard, text="REBIRTH", font=("Segoe UI", 10, "bold"), bd=0,
            padx=12, pady=8, bg="#5a3d78", fg=TEXT, cursor="hand2",
            command=self.do_rebirth,
        )
        self.rebirth_btn.pack(side="right", padx=(10, 0))

    def _on_mousewheel(self, event):
        try:
            if event.widget.winfo_toplevel() is not self.root:
                return
            self.up_canvas.yview_scroll(int(-event.delta / 120), "units")
        except tk.TclError:
            pass

    # ------------------------------------------------------------ index page
    def _build_index_page(self, page):
        header = tk.Frame(page, bg=BG)
        header.pack(fill="x", pady=(4, 8))
        self.index_head = tk.Label(header, text="📖 Discovered 0/10",
                                   font=("Segoe UI", 12, "bold"), bg=BG, fg=TEXT)
        self.index_head.pack(side="left")

        body = tk.Frame(page, bg=BG)
        body.pack(fill="both", expand=True)
        for col in range(2):
            body.grid_columnconfigure(col, weight=1, uniform="ix")
        for row in range(5):
            body.grid_rowconfigure(row, weight=1, uniform="ix")

        self.index_cells = {}
        for i, tier in enumerate(TIERS):
            cell = tk.Frame(body, bg=PANEL, padx=10, pady=8,
                            highlightthickness=1, highlightbackground=PANEL2)
            cell.grid(row=i // 2, column=i % 2, sticky="nsew",
                      padx=(0 if i % 2 == 0 else 6, 6 if i % 2 == 0 else 0), pady=3)
            name = tk.Label(cell, text=tier["name"], font=("Segoe UI", 11, "bold"),
                            bg=PANEL, fg=MUTED, anchor="w")
            name.pack(fill="x")
            odds = tk.Label(cell, text="", font=("Segoe UI", 9),
                            bg=PANEL, fg=MUTED, anchor="w")
            odds.pack(fill="x")
            info = tk.Label(cell, text="", font=("Segoe UI", 9, "bold"),
                            bg=PANEL, fg=MUTED, anchor="w")
            info.pack(fill="x")
            self.index_cells[tier["name"]] = {"frame": cell, "name": name, "odds": odds, "info": info}

    # ------------------------------------------------------ leaderboard page
    def _build_leaderboard_page(self, page):
        header = tk.Frame(page, bg=BG)
        header.pack(fill="x", pady=(4, 2))
        tk.Label(header, text="🏆 LEADERBOARD", font=("Segoe UI", 14, "bold"),
                 bg=BG, fg=TEXT, anchor="w").pack(side="left")
        self.lb_user = tk.Label(header, text="Playing as Player",
                                font=("Segoe UI", 10, "bold"),
                                bg=BG, fg=ACCENT, anchor="e")
        self.lb_user.pack(side="right")
        self.lb_subtitle = tk.Label(
            page, text="Live world top 10. Your best roll is published automatically.",
            font=("Segoe UI", 9), bg=BG, fg=MUTED, anchor="w")
        self.lb_subtitle.pack(fill="x", pady=(0, 2))
        self.lb_season = tk.Label(
            page, text=season_banner(), font=("Segoe UI", 9, "bold"),
            bg=BG, fg="#8fe6ff", anchor="w")
        self.lb_season.pack(fill="x", pady=(0, 4))

        controls = tk.Frame(page, bg=BG)
        controls.pack(fill="x", pady=(0, 4))
        viewbar = tk.Frame(controls, bg=BG)
        viewbar.pack(side="left")
        self.lb_view_buttons = {}
        for mode, label in (("world", "🌍 WORLD"), ("personal", "👤 MY ROLLS")):
            btn = tk.Button(
                viewbar, text=label, font=("Segoe UI", 9, "bold"), bd=0,
                padx=10, pady=4, bg=PANEL, fg=MUTED, cursor="hand2",
                activebackground=PANEL2, activeforeground=TEXT,
                command=lambda m=mode: self.set_lb_view(m),
            )
            btn.pack(side="left", padx=(0, 5))
            self.lb_view_buttons[mode] = btn
        self.lb_status = tk.Label(controls, text="", font=("Segoe UI", 9),
                                  bg=BG, fg=MUTED, anchor="w")
        self.lb_status.pack(side="left", padx=(10, 0))
        self.lb_open_btn = tk.Button(
            controls, text="OPEN ONLINE ↗", font=("Segoe UI", 8, "bold"),
            bd=0, padx=9, pady=4, bg=PANEL, fg="#9dffc4", cursor="hand2",
            activebackground=PANEL2, activeforeground=TEXT,
            command=self.open_public_board)
        self.lb_open_btn.pack(side="right")
        self.lb_refresh_btn = tk.Button(
            controls, text="⟳", font=("Segoe UI", 10, "bold"), bd=0,
            padx=8, pady=3, bg=PANEL, fg=TEXT, cursor="hand2",
            activebackground=PANEL2, activeforeground=TEXT,
            command=self._lb_refresh_clicked)
        self.lb_refresh_btn.pack(side="right", padx=(0, 5))

        self.lb_notice = tk.Frame(page, bg="#2a1620", padx=14, pady=12)
        self.lb_notice_title = tk.Label(
            self.lb_notice, text="🚫 LEADERBOARD LOCKED",
            font=("Segoe UI", 12, "bold"), bg="#2a1620",
            fg="#ff8e9e", anchor="w")
        self.lb_notice_title.pack(fill="x")
        self.lb_notice_text = tk.Label(
            self.lb_notice,
            text=("The admin panel was used on this save. New rolls are not "
                  "ranked or shared to the public board.\nReset the save to "
                  "compete and publish again."),
            font=("Segoe UI", 9), bg="#2a1620", fg=MUTED,
            anchor="w", justify="left", wraplength=700)
        self.lb_notice_text.pack(fill="x", pady=(4, 0))

        self.lb_board = tk.Frame(page, bg=PANEL, padx=10, pady=8)
        self.lb_board.pack(fill="both", expand=True)
        for col, weight in enumerate((0, 4, 2, 2)):
            self.lb_board.grid_columnconfigure(col, weight=weight,
                                               uniform="lb" if col else "")
        headers = ("#", "ROLL", "TIER", "PLAYER")
        for col, text in enumerate(headers):
            tk.Label(self.lb_board, text=text, font=("Segoe UI", 8, "bold"),
                     bg=PANEL, fg=DIM, anchor="w").grid(
                row=0, column=col, sticky="ew", padx=(0, 8), pady=(0, 6))

        self.lb_rows = []
        for i in range(LEADERBOARD_SIZE):
            row = tk.Frame(self.lb_board, bg=PANEL)
            row.grid(row=i + 1, column=0, columnspan=4, sticky="ew")
            for col in range(4):
                row.grid_columnconfigure(col, weight=(0, 4, 2, 2)[col],
                                         uniform="lb" if col else "")
            rank = tk.Label(row, text="", font=("Segoe UI", 10, "bold"),
                            bg=PANEL, fg=MUTED, width=3, anchor="w")
            rank.grid(row=0, column=0, sticky="ew", padx=(0, 8), pady=4)
            value = tk.Label(row, text="", font=("Segoe UI", 10, "bold"),
                             bg=PANEL, fg=TEXT, anchor="w")
            value.grid(row=0, column=1, sticky="ew", padx=(0, 8), pady=4)
            tier = tk.Label(row, text="", font=("Segoe UI", 9, "bold"),
                            bg=PANEL, fg=MUTED, anchor="w")
            tier.grid(row=0, column=2, sticky="ew", padx=(0, 8), pady=4)
            player = tk.Label(row, text="", font=("Segoe UI", 9),
                              bg=PANEL, fg=MUTED, anchor="w")
            player.grid(row=0, column=3, sticky="ew", pady=4)
            self.lb_rows.append({"frame": row, "rank": rank, "value": value,
                                 "tier": tier, "player": player})

        self.lb_empty = tk.Label(
            page, text="No ranked rolls yet — hit ROLL to start your board.",
            font=("Segoe UI", 9, "bold"), bg=BG, fg=DIM, anchor="w")
        self._refresh_leaderboard()

    def set_lb_view(self, mode):
        if mode not in ("world", "personal"):
            return
        self._lb_view = mode
        self._refresh_leaderboard()
        if mode == "world":
            self._request_public_board()

    def _lb_refresh_clicked(self):
        if self._lb_view == "world":
            self._request_public_board(force=True)
        else:
            self._refresh_leaderboard()

    def _refresh_lb_view_buttons(self):
        if not hasattr(self, "lb_view_buttons"):
            return
        for mode, btn in self.lb_view_buttons.items():
            active = mode == self._lb_view
            btn.configure(bg="#33427a" if active else PANEL,
                          fg=TEXT if active else MUTED)

    def _unique_board_entries(self, entries):
        """One row per visible name: the oldest entry keeps the name."""
        chosen = {}
        for entry in entries:
            name_key = str(entry.get("name", "")).casefold()
            previous = chosen.get(name_key)
            order = (float(entry.get("when") or 0), str(entry.get("key") or ""))
            if previous is None:
                chosen[name_key] = entry
                continue
            old_order = (float(previous.get("when") or 0),
                         str(previous.get("key") or ""))
            if order < old_order:
                chosen[name_key] = entry
        return sorted(
            chosen.values(),
            key=lambda e: (e.get("score", 0), e.get("crit", False)),
            reverse=True)

    def _refresh_leaderboard(self):
        if not hasattr(self, "lb_rows"):
            return
        if hasattr(self, "lb_season"):
            self.lb_season.configure(text=season_banner())

        admin_used = bool(self.state.get("admin_used"))
        update_required = bool(getattr(self, "_update_required", False))
        name = self.state.get("username", "Player")
        public_on = bool(self.state.get("public_on", True))
        self._refresh_lb_view_buttons()

        if update_required:
            remote = getattr(self, "_update_remote_version", "") or "a newer"
            if hasattr(self, "lb_notice_title"):
                self.lb_notice_title.configure(
                    text="⚠ UPDATE REQUIRED — UPLOADS PAUSED")
            self.lb_notice_text.configure(
                text=(f"Version {remote} is available. Your best rolls are "
                      "not uploaded to the world board until you update. "
                      "The live board is still readable below, and your save "
                      "is safe.\nUse UPDATE NOW at the top or in Settings."))
            self.lb_notice.pack(fill="x", pady=(0, 6), before=self.lb_board)
            self.lb_user.configure(text=f"Playing as {name} · read only",
                                   fg="#ffd166")
        elif admin_used:
            if hasattr(self, "lb_notice_title"):
                self.lb_notice_title.configure(text="🛡 WORLD BOARD — VIEW ONLY")
            self.lb_notice_text.configure(
                text=("The admin panel was used on this save. New rolls are "
                      "not ranked or published, but the live world board is "
                      "still available below.\nReset the save to compete and "
                      "publish again."))
            self.lb_notice.pack(fill="x", pady=(0, 6), before=self.lb_board)
            self.lb_user.configure(text=f"Viewing as {name} · view only",
                                   fg="#ffb36b")
        else:
            self.lb_notice.pack_forget()
            self.lb_user.configure(text=f"Playing as {name}", fg=ACCENT)

        if self._lb_view == "world":
            self.lb_subtitle.configure(
                text=("Live world top 10. Resets every 5 weeks; your best roll "
                      "is published automatically."))
            entries = self._unique_board_entries(
                self._current_season_entries())
            if update_required:
                status = "⚠ Update required — world uploads are paused."
                status_color = "#ffd166"
                empty = "Update the game to publish scores again."
            elif self._public_name_conflict:
                status = ("⚠ That name is already taken — choose a unique "
                          "name in Settings.")
                status_color = "#ff9fb0"
                empty = "Your name is already on the board. Pick a different one."
            elif self._public_fetching:
                status = ("☁ Refreshing world board…" if entries
                          else "☁ Syncing the world board…")
                status_color = MUTED
                empty = ("Refreshing world scores…" if entries
                         else "Loading world scores…")
            elif self._public_publishing:
                status = "☁ Publishing your best roll…"
                status_color = MUTED
                empty = "Publishing your best roll…"
            elif self._public_publish_error:
                status = "⚠ Publish failed — retrying automatically."
                status_color = "#ff9fb0"
                empty = "Your score could not be published yet."
            elif self._public_error:
                status = "⚠ World board offline — showing last known scores."
                status_color = "#ff9fb0"
                empty = "Could not reach the world board. Check your connection."
            elif not self._public_last_update:
                status = "🌍 World board ready — press ⟳ to refresh."
                status_color = MUTED
                empty = "No world scores loaded yet."
            else:
                age = max(0, int(time.time() - self._public_last_update))
                status = (f"🌍 LIVE WORLD BOARD · {len(entries)} ranked · "
                          f"updated {age}s ago")
                if not public_on:
                    status += " · sharing off"
                status_color = "#9dffc4" if entries else MUTED
                empty = ("The world board is empty — publish the first score "
                         "with your next best roll!")
            self.lb_refresh_btn.configure(
                state="normal" if self._public_read_available() else "disabled",
                fg=TEXT if self._public_read_available() else DIM)
        else:
            self.lb_subtitle.configure(
                text="Your top 10 personal rolls. Only non-admin rolls count.")
            entries = list(self.state.get("leaderboard", []))
            status = (f"PRIVATE TO THIS SAVE · {len(entries)}/{LEADERBOARD_SIZE} "
                      "slots used")
            status_color = MUTED
            empty = "No ranked rolls yet — hit ROLL to start your board."
            self.lb_refresh_btn.configure(state="disabled", fg=DIM)

        self.lb_status.configure(text=status, fg=status_color)
        self.lb_board.pack(fill="both", expand=True)
        self._render_lb_rows(entries, world=(self._lb_view == "world"))
        if entries:
            self.lb_empty.pack_forget()
        else:
            self.lb_empty.configure(text=empty)
            self.lb_empty.pack(fill="x", pady=(6, 0))

    def _render_lb_rows(self, entries, world):
        for i, widgets in enumerate(self.lb_rows):
            if i < len(entries):
                entry = entries[i]
                if world:
                    player_name = entry.get("name", "Player")
                    tier_index = entry.get("tier", 0)
                    crit = bool(entry.get("crit"))
                    jackpot = bool(entry.get("jackpot"))
                    display = entry.get("display", "—")
                    if not display.startswith("1 in "):
                        display = "1 in " + display
                    is_you = self._public_entry_is_mine(entry)
                else:
                    player_name = self.state.get("username", "Player")
                    tier_index = entry.get("tier", 0)
                    crit = bool(entry.get("crit"))
                    jackpot = bool(entry.get("jackpot"))
                    display = "1 in " + fmt_number(entry.get("val", 0))
                    is_you = False
                if 0 <= tier_index < len(TIERS):
                    tier = TIERS[tier_index]
                    color = self._display_color(tier)
                    tier_name = tier["name"]
                else:
                    color = MUTED
                    tier_name = "—"
                rank = ("🥇" if i == 0 else "🥈" if i == 1
                        else "🥉" if i == 2 else f"#{i + 1}")
                row_bg = "#23345a" if (world and is_you) else PANEL
                widgets["rank"].configure(text=rank, fg=color, bg=row_bg)
                widgets["value"].configure(
                    text=(display[:42] + ("  ✦" if crit else "")
                          + ("  🎰" if jackpot else "")),
                    fg=color, bg=row_bg)
                widgets["tier"].configure(text=tier_name, fg=color, bg=row_bg)
                widgets["player"].configure(
                    text=(player_name + "  (you)") if is_you else player_name,
                    fg=ACCENT if is_you else TEXT, bg=row_bg)
                widgets["frame"].configure(bg=row_bg)
            else:
                widgets["rank"].configure(text=f"#{i + 1}", fg=DIM, bg=PANEL)
                widgets["value"].configure(text="—", fg=DIM, bg=PANEL)
                widgets["tier"].configure(text="—", fg=DIM, bg=PANEL)
                widgets["player"].configure(text="", fg=DIM, bg=PANEL)
                widgets["frame"].configure(bg=PANEL)

    def open_public_board(self):
        try:
            webbrowser.open(PUBLIC_BOARD_PAGE)
        except Exception:
            pass

    # ----------------------------------------------------- public board sync
    def _public_read_available(self):
        """Reading the world board is always allowed when it is enabled."""
        return bool(PUBLIC_BOARD_ENABLED)

    def _public_available(self):
        """Publishing is gated by sharing, fairness and the version check."""
        return (self._public_read_available()
                and bool(self.state.get("public_on", True))
                and not bool(self.state.get("admin_used"))
                and not bool(getattr(self, "_update_required", False))
                and self._update_gate_open())

    def _public_mark_dirty(self):
        if self._public_available():
            self._public_dirty = True

    def _public_entry_is_mine(self, entry):
        owner = str(entry.get("owner", "") or "")
        mine = str(self.state.get("public_owner", "") or "")
        if owner and mine:
            return owner == mine
        key = str(entry.get("key", "") or "")
        if not key:
            return False
        if key == str(self.state.get("public_name", "")):
            return True
        if key == str(self._pending_public_delete or ""):
            return True
        return bool(mine) and key.endswith("~" + mine[:8])

    def _current_season_entries(self):
        """The part of the cached board that belongs to the active season."""
        index = season_index()
        _idx, start, end = season_bounds()
        result = []
        for entry in self._public_entries:
            season = entry.get("season")
            if season is not None:
                if season == index:
                    result.append(entry)
                continue
            # RFL1 entries have no season tag. Keep ones that were made inside
            # the current 5-week window, plus our own legacy entry.
            try:
                when = float(entry.get("when", 0) or 0)
            except (TypeError, ValueError, OverflowError):
                when = 0.0
            if when and start <= when < end:
                result.append(entry)
            elif str(entry.get("key") or "") == str(self.state.get("public_name") or ""):
                result.append(entry)
        result.sort(key=lambda e: (e.get("score", 0), e.get("crit", False)),
                    reverse=True)
        return result

    def _public_name_is_taken(self, name=None):
        """True when another save owns the visible name this season.

        The earliest entry wins ties so two clients that race to publish the
        same name deterministically agree on who has to rename.
        """
        target = public_safe_name(name or self.state.get("username", "Player"))
        target = target.casefold()
        candidates = [e for e in self._current_season_entries()
                      if str(e.get("name", "")).casefold() == target]
        if not candidates:
            return False

        def order(entry):
            try:
                when = float(entry.get("when", 0) or 0)
            except (TypeError, ValueError, OverflowError):
                when = 0.0
            return (when, str(entry.get("key") or ""))

        first = min(candidates, key=order)
        return not self._public_entry_is_mine(first)

    def _resolve_public_name_conflict(self):
        """Relinquish our entry if an older duplicate owns the name."""
        name = public_safe_name(self.state.get("username", "Player"))
        candidates = [e for e in self._current_season_entries()
                      if str(e.get("name", "")).casefold() == name.casefold()]
        if len(candidates) < 2:
            return False

        def order(entry):
            try:
                when = float(entry.get("when", 0) or 0)
            except (TypeError, ValueError, OverflowError):
                when = 0.0
            return (when, str(entry.get("key") or ""))

        candidates.sort(key=order)
        mine = next((e for e in candidates if self._public_entry_is_mine(e)), None)
        if mine is None or candidates[0] is mine:
            return False
        old_key = str(mine.get("key") or "")
        if old_key:
            self._pending_public_delete = old_key
            self._public_delete_async(old_key)
        self.state["public_best"] = 0
        self.state["public_name"] = ""
        self.state["public_key"] = ""
        self._public_name_conflict = True
        self._public_publish_error = ("That name was already claimed by another "
                                      "player. Choose a different name.")
        self._dirty = True
        return True

    def _check_season_rollover(self, now=None):
        """Start a fresh world-board season when the 5-week window flips."""
        current = season_index(now)
        saved = max(0, _coerce_int(self.state.get("public_season", current)))
        if saved == current:
            return False
        if saved > current:
            # A clock rollback should not wipe the current season.
            self.state["public_season"] = current
            self._dirty = True
            return False
        old_key = str(self.state.get("public_name") or "")
        if old_key:
            self._public_delete_async(old_key)
        self.state["public_season"] = current
        self.state["public_best"] = 0
        self.state["public_name"] = ""
        self.state["public_key"] = ""
        self._public_entries = []
        self._public_name_conflict = False
        self._public_loaded = False
        self._public_dirty = self._public_available()
        self._public_last_fetch = 0.0
        self._dirty = True
        if self._chosen_tab == "leaderboard":
            self._refresh_leaderboard()
        return True

    def _request_public_board(self, force=False):
        if not self._public_read_available():
            return False
        now = time.time()
        if self._public_fetching:
            # A dropped connection must never leave the refresh button stuck
            # in "syncing" forever. Take over after 15 seconds.
            if now - self._public_last_fetch < 15:
                return False
            self._public_fetching = False
        if not force and now - self._public_last_fetch < 8:
            return False
        self._public_fetching = True
        self._public_last_fetch = now
        self._public_error = ""
        if self._chosen_tab == "leaderboard":
            self._refresh_leaderboard()
        threading.Thread(target=self._public_fetch_worker, daemon=True).start()
        return True

    def _public_fetch_worker(self):
        try:
            # The nonce defeats any cache between the game and dreamlo, so the
            # refresh button always asks the live service.
            url = f"{PUBLIC_BOARD_READ}?t={int(time.time() * 1000)}"
            req = urllib.request.Request(
                url, headers={"User-Agent": "RollForLuck/1.0",
                              "Cache-Control": "no-cache"})
            with urllib.request.urlopen(req, timeout=8) as response:
                payload = json.loads(response.read(500_000).decode("utf-8"))
            entries = parse_public_board(payload)
            marker = find_reset_marker(payload)
            self._net_queue.put(("public_board", entries, "", marker))
        except Exception as exc:
            self._net_queue.put(("public_board", None, str(exc)[:120], None))

    def _public_publish_worker(self, name, value, score, text):
        try:
            url = (f"{PUBLIC_BOARD_WRITE}/add/{urllib.parse.quote(name, safe='')}"
                   f"/{score}/0/{urllib.parse.quote(text, safe='')}")
            req = urllib.request.Request(
                url, headers={"User-Agent": "RollForLuck/1.0"})
            with urllib.request.urlopen(req, timeout=10) as response:
                body = response.read(200).decode("utf-8", "replace").strip()
            if not body.upper().startswith("OK"):
                raise RuntimeError(body[:120] or "the service rejected the score")
            self._net_queue.put(("public_publish", True, name, value, text, ""))
        except Exception as exc:
            self._net_queue.put(("public_publish", False, name, value, text,
                                 str(exc)[:120]))

    def _public_delete_worker(self, name):
        try:
            url = f"{PUBLIC_BOARD_WRITE}/delete/{urllib.parse.quote(name, safe='')}"
            req = urllib.request.Request(
                url, headers={"User-Agent": "RollForLuck/1.0"})
            with urllib.request.urlopen(req, timeout=10) as response:
                response.read(200)
            self._net_queue.put(("public_delete", name, ""))
        except Exception as exc:
            self._net_queue.put(("public_delete", name, str(exc)[:120]))

    def _public_clear_worker(self, reset_epoch=0, nonce=""):
        """Owner-only: wipe every score and leave a global reset marker."""
        try:
            req = urllib.request.Request(
                PUBLIC_BOARD_CLEAR, headers={"User-Agent": "RollForLuck/1.0"})
            with urllib.request.urlopen(req, timeout=12) as response:
                body = response.read(200).decode("utf-8", "replace").strip()
            if body and not body.upper().startswith("OK"):
                raise RuntimeError(body[:120])
            if reset_epoch:
                marker = encode_reset_marker(reset_epoch, nonce)
                url = (f"{PUBLIC_BOARD_WRITE}/add/{PUBLIC_RESET_NAME}"
                       f"/{int(reset_epoch)}/0/"
                       f"{urllib.parse.quote(marker, safe='')}")
                req = urllib.request.Request(
                    url, headers={"User-Agent": "RollForLuck/1.0"})
                with urllib.request.urlopen(req, timeout=12) as response:
                    marker_body = response.read(
                        200).decode("utf-8", "replace").strip()
                if marker_body and not marker_body.upper().startswith("OK"):
                    raise RuntimeError(marker_body[:120])
            self._net_queue.put(("public_clear", True, "",
                                 int(reset_epoch)))
        except Exception as exc:
            self._net_queue.put(("public_clear", False, str(exc)[:120],
                                 int(reset_epoch)))

    def _clear_world_board(self, reset_epoch=0, nonce=""):
        """Start a board-wide clear. Returns False when it cannot be started."""
        if not PUBLIC_BOARD_ENABLED or self._public_clearing:
            return False
        self._public_clearing = True
        self._public_error = ""
        self._public_publish_error = ""
        self._public_entries = []
        self._public_loaded = True
        self._public_last_update = time.time()
        if self._chosen_tab == "leaderboard":
            self._refresh_leaderboard()
        threading.Thread(
            target=self._public_clear_worker,
            args=(int(reset_epoch), str(nonce)), daemon=True).start()
        return True

    def _public_delete_async(self, key):
        if not PUBLIC_BOARD_ENABLED or not key:
            return
        safe = public_safe_key(key)
        self._pending_public_delete = safe
        self._public_remove_local(safe)
        threading.Thread(target=self._public_delete_worker, args=(safe,),
                         daemon=True).start()

    def _public_remove_local(self, key):
        before = len(self._public_entries)
        wanted = str(key or "").casefold()
        self._public_entries = [
            e for e in self._public_entries
            if str(e.get("key", "")).casefold() != wanted
            and str(e.get("name", "")).casefold() != wanted]
        if len(self._public_entries) != before and self._chosen_tab == "leaderboard":
            self._refresh_leaderboard()

    def _public_merge_entry(self, name, value, tier, crit, key="", season=None,
                            owner="", when=None):
        season = season_index() if season is None else max(0, int(season))
        owner = owner or str(self.state.get("public_owner") or "")
        key = key or public_entry_key(name, owner)
        score = public_board_score(value, season)
        entry = {
            "key": key,
            "name": name,
            "score": score,
            "season": season,
            "owner": owner,
            "tier": tier,
            "crit": bool(crit),
            "display": "1 in " + fmt_number(value),
            "when": float(when or time.time()),
        }
        self._public_entries = [
            e for e in self._public_entries
            if str(e.get("key", "")).casefold() != key.casefold()
            and not (str(e.get("name", "")).casefold() == name.casefold()
                     and owner and str(e.get("owner", "")) == owner)]
        self._public_entries.append(entry)
        self._public_entries.sort(
            key=lambda e: (e.get("score", 0), e.get("crit", False)),
            reverse=True)
        self._public_entries = self._public_entries[:100]
        self._public_last_update = time.time()
        if self._chosen_tab == "leaderboard":
            self._refresh_leaderboard()

    def _public_needs_publish(self):
        if not self._public_available() or not self._public_loaded:
            return False
        best = _coerce_number(self.state.get("best", 0))
        if best <= 0:
            return False
        owner = str(self.state.get("public_owner") or "")
        if not owner:
            return False
        name = public_safe_name(self.state.get("username", "Player"))
        if self._public_name_is_taken(name):
            return False
        published = _coerce_number(self.state.get("public_best", 0))
        key = public_entry_key(name, owner)
        season = season_index()
        return (best > published
                or key != str(self.state.get("public_name") or "")
                or max(0, _coerce_int(self.state.get("public_season", season)))
                != season)

    def _public_publish(self):
        if not self._public_available() or self._public_publishing:
            return
        if not self._public_loaded:
            return
        best = _coerce_number(self.state.get("best", 0))
        if best <= 0:
            return
        name = public_safe_name(self.state.get("username", "Player"))
        if self._public_name_is_taken(name):
            self._public_name_conflict = True
            self._public_publish_error = "That player name is already taken."
            self._public_dirty = False
            if self._chosen_tab == "leaderboard":
                self._refresh_leaderboard()
            return
        owner = str(self.state.get("public_owner") or "")
        season = season_index()
        key = public_entry_key(name, owner)
        if not key:
            return
        board = self.state.get("leaderboard", [])
        best_entry = next((e for e in board if e.get("val") == best), None)
        tier = best_entry["tier"] if best_entry else self.tier_index(best)
        crit = bool(best_entry.get("crit")) if best_entry else False
        text = encode_public_score(best, tier, crit, owner=owner, season=season)
        self._public_publishing = True
        self._public_publish_error = ""
        self._public_dirty = False
        self._public_last_publish = time.time()
        if self._chosen_tab == "leaderboard" and self._lb_view == "world":
            self._refresh_leaderboard()
        threading.Thread(
            target=self._public_publish_worker,
            args=(key, best, public_board_score(best, season), text),
            daemon=True).start()

    def _public_tick(self, now):
        self._check_season_rollover(now)
        if self._public_needs_publish():
            self._public_dirty = True
        if (self._public_dirty and self._public_available()
                and not self._public_publishing
                and not self._public_name_conflict
                and now - self._public_last_publish >= PUBLIC_PUBLISH_SECONDS):
            self._public_publish()
        if (self._public_read_available()
                and (not self._public_loaded
                     or (self._chosen_tab == "leaderboard"
                         and self._lb_view == "world"))
                and now - self._public_last_fetch >= PUBLIC_REFRESH_SECONDS):
            # _request_public_board also unsticks a fetch that never reported
            # back, so it must be called even while _public_fetching is set.
            self._request_public_board()

    # --------------------------------------------------------------- updates
    def _update_enabled(self):
        return (UPDATE_CHECK_ENABLED
                and os.environ.get("RFL_DISABLE_UPDATE") != "1")

    def _update_gate_open(self):
        """Hold world uploads briefly until the startup version check answers."""
        if not getattr(self, "_update_gate_active", False):
            return True
        if time.time() >= getattr(self, "_update_gate_until", 0.0):
            return True
        return False

    def _update_tick(self, now):
        if not self._update_enabled() or self._update_checking:
            return
        if now - self._update_last_check >= UPDATE_CHECK_SECONDS:
            self._request_update_check()

    def _request_update_check(self, force=False):
        if not self._update_enabled() or self._update_checking:
            return False
        now = time.time()
        if (not force and self._update_last_check
                and now - self._update_last_check < UPDATE_CHECK_SECONDS):
            return False
        self._update_checking = True
        self._update_last_check = now
        self._update_error = ""
        self._set_update_status(
            "Checking GitHub for the latest version...", MUTED)
        threading.Thread(target=self._update_check_worker,
                         daemon=True).start()
        return True

    def _update_check_worker(self):
        try:
            url = f"{UPDATE_CHECK_URL}?t={int(time.time() * 1000)}"
            req = urllib.request.Request(
                url, headers={"User-Agent": "RollForLuck/1.0",
                              "Cache-Control": "no-cache"})
            with urllib.request.urlopen(req, timeout=12) as response:
                payload = json.loads(response.read(64_000).decode("utf-8"))
            manifest = parse_update_manifest(payload)
            if not manifest:
                raise RuntimeError("the update manifest is invalid")
            self._net_queue.put(("update_check", manifest, ""))
        except Exception as exc:
            self._net_queue.put((
                "update_check", None, " ".join(str(exc).split())[:160]))

    def _manual_update_check(self):
        if self._update_downloading:
            return
        if self._update_required:
            self._confirm_update()
            return
        if not self._request_update_check(force=True):
            if self._update_checking:
                self._set_update_status(
                    "Already checking GitHub...", MUTED)
        else:
            self._set_update_status(
                "Checking GitHub for the latest version...", MUTED)

    def _set_update_status(self, text, color=MUTED):
        if hasattr(self, "update_settings_label"):
            try:
                self.update_settings_label.configure(text=text, fg=color)
            except tk.TclError:
                pass
        if not hasattr(self, "update_settings_btn"):
            return
        try:
            if self._update_downloading:
                self.update_settings_btn.configure(
                    text="INSTALLING...", state="disabled",
                    bg="#5a4a1f", fg="#ffe1a3")
            elif self._update_required:
                self.update_settings_btn.configure(
                    text="UPDATE NOW", state="normal",
                    bg="#ffd166", fg="#241a04",
                    activebackground="#ffe7a3")
            else:
                self.update_settings_btn.configure(
                    text="CHECK NOW", state="normal",
                    bg="#33427a", fg=TEXT,
                    activebackground="#475a9c")
        except tk.TclError:
            pass

    def _show_update_banner(self):
        if not hasattr(self, "update_banner"):
            return
        remote = self._update_remote_version or "a newer version"
        try:
            if self._update_downloading:
                text = f"Installing {remote} — the game will restart."
                self.update_banner_btn.configure(
                    text="INSTALLING", state="disabled")
            else:
                text = (f"⚠ Update {remote} is required — world leaderboard "
                        "uploads are paused. Your save is safe.")
                self.update_banner_btn.configure(
                    text="UPDATE NOW", state="normal")
            self.update_banner_label.configure(text=text)
            if not self.update_banner.winfo_manager():
                self.update_banner.pack(
                    fill="x", padx=16, pady=(4, 0), before=self.tabbar)
        except tk.TclError:
            pass

    def _hide_update_banner(self):
        if not hasattr(self, "update_banner"):
            return
        try:
            self.update_banner.pack_forget()
        except tk.TclError:
            pass

    def _prompt_update_required(self):
        if not self._update_required or self._update_prompted:
            return
        self._update_prompted = True
        remote = self._update_remote_version or "a newer version"
        notes = str(self._update_info.get("notes", "") or "").strip()
        extra = f"\n\nWhat's new: {notes}" if notes else ""
        if messagebox.askyesno(
                "Update required",
                f"Roll for Luck {remote} is available.{extra}\n\n"
                "World leaderboard uploads are paused on this older version "
                "so scores stay fair. Your save, cloud save and settings are "
                "kept.\n\nDownload and install the update now?",
                parent=self.root):
            self._start_update()

    def _confirm_update(self):
        if self._update_downloading:
            return
        if not self._update_required:
            self._manual_update_check()
            return
        remote = self._update_remote_version or "the latest version"
        if not messagebox.askyesno(
                "Install update",
                f"Download {remote} from GitHub and restart the game?\n\n"
                "Your local save, cloud save and settings are kept. A backup "
                "of the current game file is saved as roll_for_luck.py.bak.",
                parent=self.root):
            return
        self._start_update()

    def _start_update(self):
        info = self._update_info or {}
        version = str(info.get("version", "") or "")
        url = str(info.get("script_url", "") or "")
        if not version or not version_is_newer(version, GAME_VERSION):
            return
        if not url.startswith(UPDATE_URL_PREFIX):
            self._update_error = "The update download address is not trusted."
            self._set_update_status(self._update_error, "#ffb3c1")
            return
        if self._update_downloading:
            return
        self._update_downloading = True
        self._update_error = ""
        self._set_update_status(
            f"Downloading {version} from GitHub...", "#ffe1a3")
        self._show_update_banner()
        threading.Thread(
            target=self._update_download_worker,
            args=(version, url), daemon=True).start()

    def _update_download_worker(self, version, url):
        try:
            separator = "&" if "?" in url else "?"
            req = urllib.request.Request(
                f"{url}{separator}t={int(time.time() * 1000)}",
                headers={"User-Agent": "RollForLuck/1.0",
                         "Cache-Control": "no-cache"})
            with urllib.request.urlopen(req, timeout=30) as response:
                raw = response.read(1_500_000)
            if len(raw) >= 1_500_000:
                raise RuntimeError("the downloaded game file is too large")
            source = raw.decode("utf-8")
            validate_update_source(source, version)
            install_update_source(source, os.path.abspath(__file__))
            self._net_queue.put(("update_download", True, version, ""))
        except Exception as exc:
            self._net_queue.put((
                "update_download", False, version,
                " ".join(str(exc).split())[:200]))

    def _finish_update(self, version):
        self._update_required = False
        self._update_remote_version = version
        self._update_info = {}
        self._set_update_status(
            f"Version {version} installed. Restarting...", "#b8ffd6")
        try:
            self.update_banner_label.configure(
                text=f"Update {version} installed — restarting the game...")
            self.update_banner_btn.configure(
                text="RESTARTING", state="disabled")
        except (AttributeError, tk.TclError):
            pass
        self.root.after(800, self._relaunch_updated)

    def _relaunch_updated(self):
        self._audio_closing = True
        try:
            self.save_state()
        except Exception:
            pass
        if getattr(self, "_audio", None) is not None:
            try:
                self._audio.close()
            except Exception:
                pass
        script = os.path.abspath(__file__)
        env = dict(os.environ)
        env["RFL_RELAUNCHED"] = "1"
        flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
        try:
            subprocess.Popen(
                [sys.executable, script], cwd=os.path.dirname(script),
                env=env, creationflags=flags, close_fds=True)
        except OSError as exc:
            messagebox.showerror(
                "Update installed",
                "The new version is installed, but it could not restart "
                f"automatically:\n\n{exc}\n\nClose and reopen the game.",
                parent=self.root)
            return
        try:
            self.root.destroy()
        except tk.TclError:
            pass

    def _drain_net_queue(self):
        for _ in range(20):
            try:
                message = self._net_queue.get_nowait()
            except queue.Empty:
                break
            kind = message[0]
            if kind == "update_check":
                _, manifest, error = message
                self._update_checking = False
                self._update_gate_active = False
                self._update_last_check = time.time()
                if error:
                    self._update_error = str(error)
                    if self._update_required:
                        self._set_update_status(
                            "Update check failed — world uploads stay paused "
                            f"until v{self._update_remote_version} is installed.",
                            "#ffd166")
                    else:
                        self._set_update_status(
                            "Update check failed — playing this version.",
                            MUTED)
                else:
                    self._update_error = ""
                    remote = str(manifest.get("version", "") or "")
                    self._update_remote_version = remote
                    if version_is_newer(remote, GAME_VERSION):
                        was_required = self._update_required
                        self._update_info = manifest
                        self._update_required = True
                        self._public_dirty = False
                        self._show_update_banner()
                        self._set_update_status(
                            f"Version {remote} is available — update "
                            "required to publish world scores.", "#ffd166")
                        if not was_required:
                            self.root.after(
                                300, self._prompt_update_required)
                        if self._chosen_tab == "leaderboard":
                            self._refresh_leaderboard()
                    else:
                        self._update_required = False
                        self._update_info = {}
                        self._hide_update_banner()
                        self._set_update_status(
                            f"Up to date — v{GAME_VERSION} is the latest "
                            "version.", "#b8ffd6")
            elif kind == "update_download":
                _, ok, version, error = message
                self._update_downloading = False
                if ok:
                    self._finish_update(version)
                else:
                    self._update_error = str(error)
                    self._set_update_status(
                        "Update failed: " + str(error)[:160], "#ffb3c1")
                    try:
                        self.update_banner_btn.configure(
                            text="RETRY", state="normal")
                    except (AttributeError, tk.TclError):
                        pass
                    messagebox.showerror(
                        "Update failed",
                        "The update could not be installed:\n\n"
                        + str(error)[:300], parent=self.root)
            elif kind == "public_board":
                self._public_fetching = False
                entries, error = message[1], message[2]
                marker = message[3] if len(message) > 3 else None
                if error:
                    self._public_error = " ".join(error.split())
                else:
                    self._public_entries = entries or []
                    self._public_loaded = True
                    self._public_error = ""
                    self._public_last_update = time.time()
                    self._public_name_conflict = self._public_name_is_taken()
                    if self._public_name_conflict:
                        # Another save owns the name. Give up our duplicate
                        # entry if we have one and ask for a fresh name.
                        self._public_dirty = False
                        self._resolve_public_name_conflict()
                    if (isinstance(marker, dict)
                            and _coerce_int(marker.get("epoch", 0))
                            > _coerce_int(self.state.get("last_reset_epoch", 0))):
                        self._apply_global_reset(
                            marker.get("epoch", 0), source="world board")
                if self._chosen_tab == "leaderboard":
                    self._refresh_leaderboard()
            elif kind == "public_publish":
                _, ok, key, value, text, error = message
                self._public_publishing = False
                current = public_safe_name(self.state.get("username", "Player"))
                owner = str(self.state.get("public_owner", "") or "")
                expected_key = public_entry_key(current, owner)
                best = _coerce_number(self.state.get("best", 0))
                still_mine = (key == expected_key
                              and best > 0
                              and not self.state.get("admin_used")
                              and not getattr(self, "_update_required", False)
                              and self.state.get("public_on", True))
                if ok and still_mine:
                    previous_key = str(self.state.get("public_name", "") or "")
                    published = _coerce_number(self.state.get("public_best", 0))
                    if value > published:
                        self.state["public_best"] = value
                    tier = self.tier_index(value)
                    crit = False
                    season = season_index()
                    try:
                        decoded = decode_public_score(text)
                        if decoded is not None:
                            tier = decoded["tier"]
                            crit = decoded["crit"]
                            if decoded["season"] is not None:
                                season = decoded["season"]
                    except (IndexError, TypeError, ValueError):
                        pass
                    self.state["public_name"] = key
                    self.state["public_key"] = key
                    self.state["public_season"] = season
                    self._public_name_conflict = False
                    self._dirty = True
                    self._public_merge_entry(
                        current, value, tier, crit, key=key, season=season,
                        owner=owner, when=time.time())
                    self._public_last_update = time.time()
                    self._public_publish_error = ""
                    self._public_last_fetch = 0.0
                    if previous_key and previous_key != key:
                        self._public_delete_async(previous_key)
                    self.root.after(1200, self._request_public_board)
                elif ok:
                    # The name, public setting or save changed while this
                    # upload was in flight. Delete the stale entry instead of
                    # resurrecting a score the player already reset/renamed.
                    self._public_delete_async(key)
                    self._public_publish_error = ""
                    self._public_last_fetch = 0.0
                    self.root.after(1200, self._request_public_board)
                else:
                    self._public_dirty = True
                    self._public_publish_error = " ".join(str(error).split())
                    if self._chosen_tab == "leaderboard":
                        self._refresh_leaderboard()
            elif kind == "public_delete":
                _, key, error = message
                if not error:
                    self._public_remove_local(key)
                    if str(key) == str(self._pending_public_delete or ""):
                        self._pending_public_delete = ""
            elif kind == "public_clear":
                _, ok, error = message[0], message[1], message[2]
                marker_epoch = _coerce_int(message[3]) if len(message) > 3 else 0
                self._public_clearing = False
                if ok:
                    if marker_epoch:
                        self.state["last_reset_epoch"] = max(
                            marker_epoch,
                            _coerce_int(self.state.get("last_reset_epoch", 0)))
                    self._public_entries = []
                    self._public_loaded = True
                    self._public_last_update = time.time()
                    self._public_last_fetch = 0.0
                    self._public_name_conflict = False
                    self._public_dirty = False
                    self._public_error = ""
                    self._public_publish_error = ""
                    self.root.after(900, self._request_public_board)
                else:
                    self._public_error = " ".join(str(error).split())
                if self._chosen_tab == "leaderboard":
                    self._refresh_leaderboard()
            elif kind == "cloud_self":
                _, startup, record, meta, error = message
                self._cloud_fetching = False
                self._cloud_startup_sync = False
                if error:
                    self._cloud_error = " ".join(str(error).split())
                    self._cloud_status = "Cloud sync unavailable"
                else:
                    self._cloud_error = ""
                    self._cloud_ready = True
                    reset_epoch = _coerce_int(
                        (meta or {}).get("reset_epoch", 0))
                    if reset_epoch > _coerce_int(
                            self.state.get("last_reset_epoch", 0)):
                        self._apply_global_reset(
                            reset_epoch, source="cloud vault")
                        self._cloud_dirty = True
                    else:
                        revision = _coerce_int(
                            (record or {}).get("updated_epoch", 0))
                        synced = _coerce_int(
                            self.state.get("cloud_synced_epoch", 0))
                        local_epoch = _coerce_int(
                            self.state.get("cloud_local_epoch", 0))
                        adopt = False
                        hold = bool(getattr(
                            self, "_cloud_hold_adopt", False))
                        if (record and isinstance(record.get("save"), dict)
                                and revision > synced):
                            admin_edit = bool(record.get("edited_by_admin"))
                            reset_safe = (_coerce_int(
                                record.get("reset_epoch", 0))
                                >= _coerce_int(self.state.get(
                                    "last_reset_epoch", 0)))
                            if hold:
                                # After a reset, only accept a newer admin
                                # edit that was made on top of that reset.
                                adopt = admin_edit and reset_safe
                            elif admin_edit and reset_safe:
                                # Admin edits take precedence even while the
                                # player is running, so a periodic autosave
                                # cannot silently overwrite them.
                                adopt = True
                            elif startup and local_epoch <= synced:
                                adopt = True
                        if adopt:
                            self._apply_remote_cloud_save(record, revision)
                            self._cloud_status = "Cloud save loaded"
                        else:
                            if not record or local_epoch > synced:
                                self._cloud_dirty = True
                            self._cloud_status = (
                                "Cloud save current" if record
                                else "Cloud save created")
                self._cloud_manager_set_status(self._cloud_status,
                                               MUTED if self._cloud_error
                                               else ACCENT)
            elif kind == "cloud_publish_blocked":
                _, path, record, revision, error = message
                self._cloud_publishing = False
                synced = _coerce_int(
                    self.state.get("cloud_synced_epoch", 0))
                # An edit made before a global reset must not be adopted on
                # top of that reset. Only a record written at or after the
                # current reset epoch is allowed to win.
                reset_safe = (_coerce_int(
                    (record or {}).get("reset_epoch", 0))
                    >= _coerce_int(self.state.get("last_reset_epoch", 0)))
                if (isinstance(record, dict) and revision > synced
                        and reset_safe):
                    self._apply_remote_cloud_save(record, revision)
                    self._cloud_status = "Admin edit applied"
                    self._cloud_manager_set_status(
                        self._cloud_status, ACCENT)
                else:
                    self._cloud_dirty = True
            elif kind == "cloud_publish":
                _, ok, revision, path, error = message
                self._cloud_publishing = False
                local_epoch = _coerce_int(
                    self.state.get("cloud_local_epoch", 0))
                snapshot = _coerce_int(getattr(
                    self, "_cloud_publish_local_epoch", 0))
                if ok:
                    self.state["cloud_synced_epoch"] = max(
                        _coerce_int(self.state.get("cloud_synced_epoch", 0)),
                        _coerce_int(revision))
                    current_reset = _coerce_int(
                        self.state.get("last_reset_epoch", 0))
                    reset_during_publish = (
                        current_reset != _coerce_int(getattr(
                            self, "_cloud_publish_reset_epoch", 0)))
                    if reset_during_publish:
                        # A reset happened while this older save was in
                        # flight; the reset copy still has to be uploaded.
                        self._cloud_hold_adopt = True
                        self._cloud_dirty = True
                    else:
                        self._cloud_hold_adopt = False
                        self._cloud_dirty = local_epoch > snapshot
                    self._save_state_plain()
                    self._cloud_last_sync = time.time()
                    self._cloud_error = ""
                    self._cloud_status = "Cloud save synced"
                else:
                    self._cloud_dirty = True
                    self._cloud_error = " ".join(str(error).split())
                    self._cloud_status = "Cloud upload failed"
                self._cloud_manager_set_status(
                    self._cloud_status,
                    MUTED if self._cloud_error else ACCENT)
            elif kind == "cloud_admin":
                _, ok, records, error = message
                self._cloud_admin_fetching = False
                if ok:
                    self._cloud_admin_apply_records(records or [])
                else:
                    self._cloud_manager_set_status(
                        "Refresh failed: " + str(error)[:80], "#ffb3c1")
            elif kind == "cloud_admin_save":
                _, ok, path, revision, payload, error = message
                if ok:
                    self._cloud_manager_set_status(
                        "Cloud save updated", "#b8ffd6")
                    if path == self._cloud_self_path():
                        self._apply_remote_cloud_save(payload, revision)
                    self._cloud_admin_fetching = False
                    self._cloud_admin_refresh()
                else:
                    self._cloud_manager_set_status(
                        "Save failed: " + str(error)[:80], "#ffb3c1")
            elif kind == "cloud_admin_delete":
                _, ok, path, error = message
                if ok:
                    if path == self._cloud_self_path():
                        self._cloud_dirty = True
                    self._cloud_manager_set_status(
                        "Cloud save deleted", ACCENT)
                    self._cloud_admin_fetching = False
                    self._cloud_admin_refresh()
                else:
                    self._cloud_manager_set_status(
                        "Delete failed: " + str(error)[:80], "#ffb3c1")
            elif kind == "cloud_reset":
                _, ok, removed, error = message
                self._cloud_resetting = False
                if ok:
                    self._cloud_dirty = True
                    self._cloud_error = ""
                    self.state["cloud_synced_epoch"] = 0
                    self._cloud_status = f"Cloud reset: {removed} save(s) cleared"
                    self._cloud_manager_set_status(
                        self._cloud_status, ACCENT)
                    self._cloud_admin_fetching = False
                    self._cloud_admin_refresh()
                else:
                    self._cloud_error = " ".join(str(error).split())
                    self._cloud_status = "Cloud reset incomplete"
                    self._cloud_manager_set_status(
                        self._cloud_error[:120], "#ffb3c1")

    # ------------------------------------------------------------- cloud saves
    def _cloud_available(self):
        return (CLOUD_SAVES_ENABLED and bool(CLOUD_NAMESPACE and CLOUD_KEY)
                and os.environ.get("RFL_DISABLE_CLOUD") != "1")

    def _cloud_url(self, path):
        if str(path).startswith("@"):
            return f"{CLOUD_BASE}/{urllib.parse.quote(str(path)[1:], safe='/')}"
        return f"{CLOUD_BASE}/{CLOUD_NAMESPACE}/{urllib.parse.quote(path, safe='/')}"

    def _cloud_headers(self):
        return {
            "Content-Type": "application/json",
            "X-Mantle-Key": CLOUD_KEY,
            "User-Agent": "RollForLuck/1.0",
        }

    def _cloud_call(self, method, path, payload=None,
                    timeout=CLOUD_REQUEST_TIMEOUT):
        data = None
        if payload is not None:
            data = json.dumps(payload, default=_json_default).encode("utf-8")
        req = urllib.request.Request(
            self._cloud_url(path), data=data, method=method,
            headers=self._cloud_headers())
        with urllib.request.urlopen(req, timeout=timeout) as response:
            raw = response.read(1_000_000)
        if not raw:
            return {}
        return json.loads(raw.decode("utf-8", "replace"))

    def _cloud_owner(self):
        owner = "".join(
            ch for ch in str(self.state.get("public_owner") or "")
            if ch.isalnum())[:12]
        if not owner:
            owner = new_public_owner()
            self.state["public_owner"] = owner
            self._dirty = True
        return owner

    def _cloud_self_path(self):
        return f"{CLOUD_PLAYER_ROOT}/{self._cloud_owner()}"

    def _cloud_next_revision(self, minimum=0):
        return max(int(time.time()), int(minimum) + 1)

    def _request_cloud_self(self, startup=False):
        if not self._cloud_available():
            return False
        now = time.time()
        if self._cloud_fetching and now - self._cloud_last_fetch < 20:
            return False
        self._cloud_fetching = True
        self._cloud_last_fetch = now
        self._cloud_error = ""
        self._cloud_startup_sync = self._cloud_startup_sync or bool(startup)
        threading.Thread(target=self._cloud_fetch_self_worker,
                         args=(bool(startup),), daemon=True).start()
        return True

    def _cloud_fetch_self_worker(self, startup):
        record = None
        meta = None
        error = ""
        try:
            try:
                meta = self._cloud_call("GET", CLOUD_META_PATH)
            except urllib.error.HTTPError as exc:
                if exc.code != 404:
                    raise
            try:
                record = self._cloud_call("GET", self._cloud_self_path())
            except urllib.error.HTTPError as exc:
                if exc.code != 404:
                    raise
        except Exception as exc:
            error = " ".join(str(exc).split())[:160]
        self._net_queue.put(("cloud_self", startup, record, meta, error))

    def _cloud_publish(self, force=False):
        if not self._cloud_available() or self._cloud_publishing:
            return False
        if not force and (not self._cloud_dirty or not self._cloud_ready):
            return False
        try:
            owner = self._cloud_owner()
        except Exception:
            return False
        if not owner:
            return False
        revision = self._cloud_next_revision(
            _coerce_int(self.state.get("cloud_synced_epoch", 0)))
        state_copy = _cloud_safe_value(self.state)
        payload = {
            "schema": CLOUD_SCHEMA,
            "name": public_safe_name(self.state.get("username", "Player")),
            "owner": owner,
            "game_version": GAME_VERSION,
            "updated_epoch": revision,
            "edited_by_admin": False,
            "reset_epoch": max(0, _coerce_int(
                self.state.get("last_reset_epoch", 0))),
            "save": state_copy,
        }
        self._cloud_publishing = True
        self._cloud_dirty = False
        self._cloud_last_sync = time.time()
        self._cloud_publish_local_epoch = _coerce_int(
            self.state.get("cloud_local_epoch", 0))
        self._cloud_publish_reset_epoch = _coerce_int(
            self.state.get("last_reset_epoch", 0))
        self._cloud_error = ""
        path = f"{CLOUD_PLAYER_ROOT}/{owner}"
        threading.Thread(
            target=self._cloud_publish_worker,
            args=(path, payload, revision,
                  _coerce_int(self.state.get("cloud_synced_epoch", 0)),
                  _coerce_int(self.state.get("last_reset_epoch", 0))),
            daemon=True).start()
        return True

    def _cloud_publish_worker(self, path, payload, revision, synced,
                              reset_epoch):
        try:
            # Check for a newer owner edit before overwriting the cloud copy.
            # Admin edits carry a future revision and an explicit flag, so a
            # normal autosave must never silently erase one.
            current = None
            try:
                current = self._cloud_call("GET", path)
            except urllib.error.HTTPError as exc:
                if exc.code != 404:
                    raise
            if (isinstance(current, dict)
                    and current.get("edited_by_admin")
                    and _coerce_int(current.get("updated_epoch", 0)) > synced
                    and _coerce_int(current.get("reset_epoch", 0))
                    >= reset_epoch):
                self._net_queue.put((
                    "cloud_publish_blocked", path, current,
                    _coerce_int(current.get("updated_epoch", 0)), ""))
                return
            response = self._cloud_call("POST", path, payload)
            if not response.get("success"):
                raise RuntimeError("the cloud store rejected the save")
            self._net_queue.put(("cloud_publish", True, revision, path, ""))
        except Exception as exc:
            self._net_queue.put(("cloud_publish", False, revision, path,
                                 " ".join(str(exc).split())[:160]))

    def _cloud_tick(self, now):
        if not self._cloud_available():
            return
        if (not self._cloud_fetching
                and now - self._cloud_last_fetch >= CLOUD_REFRESH_SECONDS):
            self._request_cloud_self()
        if (self._cloud_dirty and not self._cloud_publishing
                and now - self._cloud_last_sync >= CLOUD_SYNC_SECONDS):
            self._cloud_publish()

    def _save_state_plain(self):
        """Write the local file without marking another cloud upload pending."""
        try:
            with open(SAVE_PATH, "w", encoding="utf-8") as f:
                json.dump(self.state, f, indent=2, default=_json_default)
            self._dirty = False
            self._last_save = time.time()
        except OSError:
            pass

    def _apply_remote_cloud_save(self, record, revision):
        save = record.get("save") if isinstance(record, dict) else None
        if not isinstance(save, dict):
            return False
        remote = state_from_mapping(save)
        owner = self._cloud_owner()
        remote["public_owner"] = owner
        remote["cloud_synced_epoch"] = max(0, int(revision))
        remote["cloud_local_epoch"] = max(0, int(revision))
        remote["last_reset_epoch"] = max(
            _coerce_int(self.state.get("last_reset_epoch", 0)),
            _coerce_int(remote.get("last_reset_epoch", 0)))
        self.state = remote
        self._save_state_plain()
        self._cloud_hold_adopt = False
        self._cloud_dirty = False
        self._cloud_last_sync = time.time()
        self._cloud_status = "Loaded edited cloud save"
        self._refresh_all()
        if getattr(self, "_audio", None) is not None:
            try:
                self._audio.set_music_volume(self.state["music_volume"])
                self._audio.set_sfx_volume(self.state["sfx_volume"])
            except Exception:
                pass
        self._sync_music_track()
        return True

    def _apply_global_reset(self, epoch, source="cloud"):
        epoch = max(0, _coerce_int(epoch))
        if epoch <= _coerce_int(self.state.get("last_reset_epoch", 0)):
            return False
        if self._applying_global_reset:
            return False
        self._applying_global_reset = True
        try:
            self._wipe_progress(reset_epoch=epoch)
            self._cloud_dirty = True
            self._cloud_status = f"Applied owner reset from {source}"
        finally:
            self._applying_global_reset = False
        return True

    def _cloud_reset_async(self, epoch, nonce):
        if not self._cloud_available() or self._cloud_resetting:
            return False
        self._cloud_resetting = True
        self._cloud_error = ""
        threading.Thread(
            target=self._cloud_reset_worker,
            args=(int(epoch), str(nonce)), daemon=True).start()
        return True

    def _cloud_reset_worker(self, epoch, nonce):
        try:
            listing = self._cloud_call(
                "GET", f"@list/{CLOUD_NAMESPACE}")
            paths = []
            for item in listing.get("entries", []) or []:
                path = str(item.get("path", "") or "")
                if (path.startswith(CLOUD_PLAYER_ROOT + "/")
                        and path != self._cloud_self_path()):
                    paths.append(path)
            revision = self._cloud_next_revision(epoch)
            self._cloud_call("POST", CLOUD_META_PATH, {
                "schema": CLOUD_SCHEMA,
                "reset_epoch": int(epoch),
                "nonce": nonce,
                "updated_epoch": revision,
            })
            removed = 0
            errors = []

            def remove(path):
                try:
                    self._cloud_call("DELETE", path)
                    return 0
                except urllib.error.HTTPError as exc:
                    if exc.code == 404:
                        return 0
                    return 1
                except Exception:
                    return 1

            if paths:
                with ThreadPoolExecutor(max_workers=min(8, len(paths))) as pool:
                    for result in pool.map(remove, paths):
                        if result:
                            errors.append(result)
                        else:
                            removed += 1
            if errors:
                raise RuntimeError(
                    f"reset marker saved, but {len(errors)} cloud save(s) "
                    "could not be deleted")
            self._net_queue.put(("cloud_reset", True, removed, ""))
        except Exception as exc:
            self._net_queue.put(("cloud_reset", False, 0,
                                 " ".join(str(exc).split())[:180]))

    def _cloud_open_manager(self):
        if not self._owner_unlocked and not self._prompt_owner_password():
            return
        if not self._cloud_available():
            messagebox.showinfo(
                "Cloud saves",
                "Cloud saving is disabled in this build.",
                parent=self._admin_win or self.root)
            return
        win = self._cloud_manager_win
        if win is not None:
            try:
                if win.winfo_exists():
                    win.lift()
                    win.focus_force()
                    return
            except tk.TclError:
                pass
        win = tk.Toplevel(self.root)
        self._cloud_manager_win = win
        win.title("Roll for Luck - Cloud Saves")
        win.configure(bg=BG)
        win.geometry("900x660")
        win.minsize(760, 520)
        win.transient(self.root)

        head = tk.Frame(win, bg=BG)
        head.pack(fill="x", padx=14, pady=(12, 6))
        tk.Label(head, text="CLOUD SAVES", font=("Segoe UI", 15, "bold"),
                 bg=BG, fg=TEXT).pack(side="left")
        self._cloud_manager_status = tk.Label(
            head, text="Loading...", font=("Segoe UI", 9, "bold"),
            bg=BG, fg=ACCENT)
        self._cloud_manager_status.pack(side="right")

        tools = tk.Frame(win, bg=BG)
        tools.pack(fill="x", padx=14, pady=(0, 8))

        def cloud_btn(parent, text, cmd, bg="#3a2b52", fg=TEXT):
            return tk.Button(
                parent, text=text, font=("Segoe UI", 9, "bold"), bd=0,
                padx=9, pady=6, bg=bg, fg=fg, cursor="hand2",
                activebackground="#4d3a6e", activeforeground=TEXT,
                command=cmd)

        cloud_btn(tools, "REFRESH", self._cloud_admin_refresh).pack(
            side="left", padx=(0, 5))
        cloud_btn(tools, "SYNC MY SAVE", self._cloud_sync_now).pack(
            side="left", padx=(0, 5))
        cloud_btn(tools, "RESET ALL PLAYERS", self._cloud_manager_reset_all,
                  "#5a2436", "#ffb3c1").pack(side="left")
        tk.Label(tools, text="Names are live cloud saves; edit the JSON directly.",
                 font=("Segoe UI", 8), bg=BG, fg=MUTED).pack(
            side="right")

        split = tk.Frame(win, bg=BG)
        split.pack(fill="both", expand=True, padx=14, pady=(0, 10))

        left = tk.Frame(split, bg=PANEL)
        left.pack(side="left", fill="y", padx=(0, 8))
        self._cloud_manager_list = tk.Listbox(
            left, width=32, font=("Consolas", 9), bg="#10162a", fg=TEXT,
            selectbackground="#4d3a6e", selectforeground="#ffffff",
            bd=0, highlightthickness=0, activestyle="none")
        lscroll = ttk.Scrollbar(left, orient="vertical",
                                command=self._cloud_manager_list.yview)
        self._cloud_manager_list.configure(yscrollcommand=lscroll.set)
        self._cloud_manager_list.pack(side="left", fill="y", padx=(2, 0), pady=2)
        lscroll.pack(side="right", fill="y")
        self._cloud_manager_list.bind(
            "<<ListboxSelect>>", self._cloud_manager_select)

        right = tk.Frame(split, bg=PANEL)
        right.pack(side="left", fill="both", expand=True)
        self._cloud_manager_text = tk.Text(
            right, font=("Consolas", 9), bg="#10162a", fg=TEXT,
            insertbackground=TEXT, bd=0, relief="flat", wrap="none",
            undo=True)
        tscroll = ttk.Scrollbar(right, orient="vertical",
                                command=self._cloud_manager_text.yview)
        hscroll = ttk.Scrollbar(right, orient="horizontal",
                                command=self._cloud_manager_text.xview)
        self._cloud_manager_text.configure(
            yscrollcommand=tscroll.set, xscrollcommand=hscroll.set)
        tscroll.pack(side="right", fill="y")
        hscroll.pack(side="bottom", fill="x")
        self._cloud_manager_text.pack(fill="both", expand=True, padx=2, pady=2)

        actions = tk.Frame(win, bg=BG)
        actions.pack(fill="x", padx=14, pady=(0, 12))
        cloud_btn(actions, "SAVE SELECTED JSON", self._cloud_manager_save,
                  "#244d3a", "#b8ffd6").pack(side="left", padx=(0, 5))
        cloud_btn(actions, "DELETE SELECTED", self._cloud_manager_delete,
                  "#5a2436", "#ffb3c1").pack(side="left", padx=(0, 5))
        cloud_btn(actions, "COPY JSON", self._cloud_manager_copy).pack(
            side="left")
        tk.Label(actions, text="Reset deletes every cloud save and clears the world board.",
                 font=("Segoe UI", 8), bg=BG, fg=MUTED).pack(side="right")

        win.protocol("WM_DELETE_WINDOW", self._cloud_close_manager)
        self._cloud_admin_fetching = False
        self._cloud_admin_refresh()

    def _cloud_close_manager(self):
        if self._cloud_manager_win is not None:
            try:
                self._cloud_manager_win.destroy()
            except tk.TclError:
                pass
            self._cloud_manager_win = None
        self._cloud_manager_list = None
        self._cloud_manager_text = None
        self._cloud_manager_status = None

    def _cloud_manager_set_status(self, text, color=ACCENT):
        try:
            if self._cloud_manager_status is not None:
                self._cloud_manager_status.configure(text=text, fg=color)
        except tk.TclError:
            pass

    def _cloud_admin_refresh(self):
        if not self._cloud_available() or self._cloud_admin_fetching:
            return
        self._cloud_admin_fetching = True
        self._cloud_manager_set_status("Syncing...", MUTED)
        threading.Thread(target=self._cloud_admin_list_worker,
                         daemon=True).start()

    def _cloud_admin_list_worker(self):
        try:
            listing = self._cloud_call(
                "GET", f"@list/{CLOUD_NAMESPACE}")
            entries = []
            for item in listing.get("entries", []) or []:
                path = str(item.get("path", "") or "")
                if path.startswith(CLOUD_PLAYER_ROOT + "/"):
                    entries.append((path, int(item.get("updated_at", 0) or 0)))

            def fetch(item):
                path, updated = item
                try:
                    data = self._cloud_call("GET", path)
                    return {"path": path, "updated_at": updated,
                            "data": data, "error": ""}
                except Exception as exc:
                    return {"path": path, "updated_at": updated,
                            "data": None,
                            "error": " ".join(str(exc).split())[:120]}

            records = []
            if entries:
                with ThreadPoolExecutor(max_workers=min(8, len(entries))) as pool:
                    records = list(pool.map(fetch, entries))
            records.sort(key=lambda r: (
                str((r.get("data") or {}).get("name", r["path"])).casefold(),
                r["path"]))
            self._net_queue.put(("cloud_admin", True, records, ""))
        except Exception as exc:
            self._net_queue.put(("cloud_admin", False, [],
                                 " ".join(str(exc).split())[:180]))

    def _cloud_admin_apply_records(self, records):
        self._cloud_manager_records = records
        listing = self._cloud_manager_list
        if listing is None:
            return
        listing.delete(0, "end")
        for record in records:
            data = record.get("data") or {}
            name = str(data.get("name") or "Player")
            owner = str(data.get("owner") or
                        record.get("path", "").rsplit("/", 1)[-1])
            stamp = _coerce_int(record.get("updated_at", 0)) // 1000
            when = time.strftime("%d %b %H:%M", time.localtime(stamp)) if stamp else "?"
            if record.get("error"):
                label = f"! {name} [{owner}]"
            else:
                label = f"{name} [{owner}]  {when}"
            listing.insert("end", label)
        self._cloud_manager_set_status(
            f"{len(records)} cloud save(s)", ACCENT)

    def _cloud_manager_select(self, event=None):
        listing = self._cloud_manager_list
        text = self._cloud_manager_text
        if listing is None or text is None:
            return
        try:
            selected = listing.curselection()
        except tk.TclError:
            return
        if not selected:
            return
        index = int(selected[0])
        if index < 0 or index >= len(self._cloud_manager_records):
            return
        record = self._cloud_manager_records[index]
        self._cloud_manager_path = record.get("path", "")
        data = record.get("data")
        text.delete("1.0", "end")
        if data is None:
            text.insert("1.0", record.get("error", "The save could not be loaded."))
        else:
            text.insert("1.0", json.dumps(data, indent=2,
                                          default=_json_default))
        self._cloud_manager_set_status(
            f"Viewing {self._cloud_manager_path}", MUTED)

    def _cloud_manager_payload(self):
        text = self._cloud_manager_text
        path = self._cloud_manager_path
        if text is None or not path:
            raise ValueError("Select a cloud save first.")
        raw = text.get("1.0", "end-1c").strip()
        if not raw:
            raise ValueError("The JSON editor is empty.")
        data = json.loads(raw)
        if not isinstance(data, dict):
            raise ValueError("The cloud save must be a JSON object.")
        if isinstance(data.get("save"), dict):
            save_data = data["save"]
        elif any(k in data for k in ("lp", "upgrades", "username")):
            save_data = data
            data = {}
        else:
            raise ValueError("The JSON must contain a 'save' object.")
        state = state_from_mapping(save_data)
        previous = 0
        for record in self._cloud_manager_records:
            if record.get("path") == path:
                previous = _coerce_int(
                    (record.get("data") or {}).get("updated_epoch", 0))
                break
        revision = self._cloud_next_revision(previous)
        owner = path.rsplit("/", 1)[-1]
        payload = {
            "schema": CLOUD_SCHEMA,
            "name": public_safe_name(state.get("username", "Player")),
            "owner": owner,
            "game_version": GAME_VERSION,
            "updated_epoch": revision,
            "edited_by_admin": True,
            "reset_epoch": max(
                _coerce_int(data.get("reset_epoch", 0)),
                _coerce_int(state.get("last_reset_epoch", 0))),
            "save": _cloud_safe_value(state),
        }
        return path, payload, revision

    def _cloud_manager_save(self):
        try:
            path, payload, revision = self._cloud_manager_payload()
        except (ValueError, TypeError) as exc:
            messagebox.showerror("Cloud save", str(exc)[:300],
                                 parent=self._cloud_manager_win or self.root)
            return
        self._cloud_manager_set_status("Saving...", MUTED)
        threading.Thread(
            target=self._cloud_admin_save_worker,
            args=(path, payload, revision), daemon=True).start()

    def _cloud_admin_save_worker(self, path, payload, revision):
        try:
            response = self._cloud_call("POST", path, payload)
            if not response.get("success"):
                raise RuntimeError("the cloud store rejected the save")
            self._net_queue.put(("cloud_admin_save", True, path, revision,
                                 payload, ""))
        except Exception as exc:
            self._net_queue.put(("cloud_admin_save", False, path, revision,
                                 payload, " ".join(str(exc).split())[:180]))

    def _cloud_manager_delete(self):
        path = self._cloud_manager_path
        if not path:
            messagebox.showinfo("Cloud save", "Select a cloud save first.",
                                parent=self._cloud_manager_win or self.root)
            return
        if not messagebox.askyesno(
                "Delete cloud save",
                f"Delete this cloud save permanently?\n\n{path}\n\n"
                "The player's local save is not changed until they sync again.",
                parent=self._cloud_manager_win or self.root):
            return
        self._cloud_manager_set_status("Deleting...", MUTED)
        threading.Thread(target=self._cloud_admin_delete_worker,
                         args=(path,), daemon=True).start()

    def _cloud_admin_delete_worker(self, path):
        try:
            self._cloud_call("DELETE", path)
            self._net_queue.put(("cloud_admin_delete", True, path, ""))
        except urllib.error.HTTPError as exc:
            if exc.code == 404:
                self._net_queue.put(("cloud_admin_delete", True, path, ""))
            else:
                self._net_queue.put(("cloud_admin_delete", False, path,
                                     str(exc)[:160]))
        except Exception as exc:
            self._net_queue.put(("cloud_admin_delete", False, path,
                                 " ".join(str(exc).split())[:160]))

    def _cloud_manager_copy(self):
        text = self._cloud_manager_text
        if text is None:
            return
        try:
            self.root.clipboard_clear()
            self.root.clipboard_append(text.get("1.0", "end-1c"))
            self.root.update_idletasks()
        except tk.TclError:
            return
        self._cloud_manager_set_status("JSON copied", ACCENT)

    def _cloud_sync_now(self):
        self._cloud_dirty = True
        if self._cloud_publish(force=True):
            self._cloud_manager_set_status("Syncing my save...", MUTED)
        else:
            self._cloud_manager_set_status("Sync already running", MUTED)

    def _cloud_manager_reset_all(self):
        self.admin_reset_all_players()

    def _refresh_username_ui(self):
        name = self.state.get("username", "Player")
        if hasattr(self, "user_badge"):
            self.user_badge.configure(text=f"👤 {name}")
        if hasattr(self, "username_entry"):
            try:
                if self.root.focus_get() is not self.username_entry:
                    current = self.username_entry.get()
                    if current != name:
                        self.username_entry.delete(0, "end")
                        self.username_entry.insert(0, name)
            except tk.TclError:
                pass

    def save_username(self):
        try:
            raw = self.username_entry.get()
        except tk.TclError:
            return
        name = public_safe_name(raw)
        old_name = self.state.get("username", "Player")
        if name != old_name:
            if self._public_name_is_taken(name):
                messagebox.showerror(
                    "Name already taken",
                    f"“{name}” is already on the world leaderboard.\n\n"
                    "Choose a unique player name.",
                    parent=self.root,
                )
                self._refresh_username_ui()
                return
            published_key = (self.state.get("public_key")
                             or self.state.get("public_name") or "")
            if published_key:
                self._public_delete_async(published_key)
            self.state["public_best"] = 0
            self.state["public_name"] = ""
            self.state["public_key"] = ""
            self._public_name_conflict = False
        self.state["username"] = name
        self._dirty = True
        self._public_mark_dirty()
        self._refresh_username_ui()
        self._refresh_leaderboard()
        self.save_state()
        if name != old_name and self._public_available():
            self.root.after(900, lambda: self._request_public_board(force=True))

    # --------------------------------------------------------- settings page
    def _build_settings_page(self, page):
        tk.Label(page, text="Settings", font=("Segoe UI", 14, "bold"),
                 bg=BG, fg=TEXT, anchor="w").pack(fill="x", pady=(4, 10))

        update_card = tk.Frame(page, bg=PANEL, padx=12, pady=10)
        update_card.pack(fill="x", pady=(0, 8))
        update_left = tk.Frame(update_card, bg=PANEL)
        update_left.pack(side="left", fill="x", expand=True)
        tk.Label(update_left, text="🔄 Game updates",
                 font=("Segoe UI", 11, "bold"), bg=PANEL, fg=TEXT,
                 anchor="w").pack(fill="x")
        self.update_settings_label = tk.Label(
            update_left,
            text=(f"Version v{GAME_VERSION}. The game checks GitHub "
                  "automatically every 6 hours."),
            font=("Segoe UI", 9), bg=PANEL, fg=MUTED, anchor="w",
            justify="left")
        self.update_settings_label.pack(fill="x")
        self.update_settings_btn = tk.Button(
            update_card, text="CHECK NOW", font=("Segoe UI", 10, "bold"),
            bd=0, padx=12, pady=8, cursor="hand2",
            bg="#33427a", fg=TEXT, activebackground="#475a9c",
            activeforeground="#ffffff", command=self._manual_update_check)
        self.update_settings_btn.pack(side="right", padx=(10, 0))

        def make_row(title, desc):
            card = tk.Frame(page, bg=PANEL, padx=12, pady=10)
            card.pack(fill="x", pady=(0, 8))
            left = tk.Frame(card, bg=PANEL)
            left.pack(side="left", fill="x", expand=True)
            tk.Label(left, text=title, font=("Segoe UI", 11, "bold"),
                     bg=PANEL, fg=TEXT, anchor="w").pack(fill="x")
            tk.Label(left, text=desc, font=("Segoe UI", 9),
                     bg=PANEL, fg=MUTED, anchor="w", justify="left").pack(fill="x")
            btn = tk.Button(card, text="", font=("Segoe UI", 10, "bold"), bd=0,
                            padx=12, pady=8, cursor="hand2")
            btn.pack(side="right", padx=(10, 0))
            return btn

        self.set_star_btn = make_row(
            "⭐ Star animation",
            "Spinning rarity star + star particles on rolls of 20K and above.")
        self.set_star_btn.configure(command=self.toggle_star)

        self.set_star_style_btn = make_row(
            "🌟 Star style",
            f"{len(STAR_STYLES)} silhouettes — classic, sparkle, sunburst, "
            "flower, gear, crystal, ringed and comet. AUTO varies each roll.")
        self.set_star_style_btn.configure(command=self.cycle_star_style)

        self.set_bg_style_btn = make_row(
            "🌌 Background",
            f"{len(BACKGROUNDS)} scenes — galaxy, nebula, aurora, starfield, "
            "retro grid and deep void. Purely cosmetic.")
        self.set_bg_style_btn.configure(command=self.cycle_bg_style)

        self.set_fast_btn = make_row(
            "⚡ Fast rolls",
            "Skip the dice cutscene instantly. Unlocked by the Fast Roll upgrade.")
        self.set_fast_btn.configure(command=self.toggle_fast)

        def make_slider_row(title, desc, key, command, preview=None):
            card = tk.Frame(page, bg=PANEL, padx=12, pady=10)
            card.pack(fill="x", pady=(0, 8))
            left = tk.Frame(card, bg=PANEL)
            left.pack(side="left", fill="x", expand=True)
            tk.Label(left, text=title, font=("Segoe UI", 11, "bold"),
                     bg=PANEL, fg=TEXT, anchor="w").pack(fill="x")
            tk.Label(left, text=desc, font=("Segoe UI", 9),
                     bg=PANEL, fg=MUTED, anchor="w", justify="left").pack(fill="x")
            right = tk.Frame(card, bg=PANEL)
            right.pack(side="right", padx=(10, 0))
            default = {"music_volume": DEFAULT_MUSIC_VOLUME,
                       "sfx_volume": DEFAULT_SFX_VOLUME}.get(key, 0)
            value = max(0, min(100, _coerce_int(
                self.state.get(key, default), default)))
            value_label = tk.Label(right, text=f"{value}%", width=4, anchor="e",
                                   font=("Segoe UI", 10, "bold"),
                                   bg=PANEL, fg=ACCENT)
            scale = tk.Scale(right, from_=0, to=100, orient="horizontal",
                             length=150, resolution=1, showvalue=0,
                             bg=PANEL, fg=TEXT, troughcolor=PANEL2,
                             highlightthickness=0, bd=0, sliderrelief="flat",
                             activebackground=ACCENT, command=command)
            scale.set(value)
            scale.pack(side="left")
            value_label.pack(side="left", padx=(8, 0))
            if preview is not None:
                scale.bind("<ButtonRelease-1>",
                           lambda e: (self.save_state(), preview()))
            else:
                scale.bind("<ButtonRelease-1>", lambda e: self.save_state())
            return scale, value_label

        self.music_scale, self.music_volume_label = make_slider_row(
            "🎵 Music volume", "Looping background soundtrack. 0% mutes it.",
            "music_volume", self._on_music_volume,
            preview=self._start_music_preview)
        self.sfx_scale, self.sfx_volume_label = make_slider_row(
            "🔊 SFX volume", "Dice rolls, purchases and rare-roll chimes.",
            "sfx_volume", self._on_sfx_volume,
            preview=self._preview_sfx)

        track_card = tk.Frame(page, bg=PANEL, padx=12, pady=9)
        track_card.pack(fill="x", pady=(0, 8))
        track_left = tk.Frame(track_card, bg=PANEL)
        track_left.pack(side="left", fill="x", expand=True)
        tk.Label(track_left, text="🎧 Music playlist",
                 font=("Segoe UI", 11, "bold"), bg=PANEL, fg=TEXT,
                 anchor="w").pack(fill="x")
        tk.Label(track_left,
                 text=(f"{len(MUSIC_TRACKS)} original songs rotate "
                       "automatically. Skip or pause any time."),
                 font=("Segoe UI", 9), bg=PANEL, fg=MUTED,
                 anchor="w").pack(fill="x")
        track_right = tk.Frame(track_card, bg=PANEL)
        track_right.pack(side="right", padx=(10, 0))
        self.music_track_label = tk.Label(
            track_right, text="", font=("Segoe UI", 9, "bold"),
            bg=PANEL, fg="#9de3ff", anchor="e")
        self.music_track_label.pack(side="left", padx=(0, 8))
        self.music_pause_btn = tk.Button(
            track_right, text="▶ PLAY", font=("Segoe UI", 9, "bold"),
            bd=0, padx=10, pady=6, bg="#2e3f4a", fg=TEXT, cursor="hand2",
            activebackground="#3d5566", activeforeground=TEXT,
            command=self._toggle_music)
        self.music_pause_btn.pack(side="left", padx=(0, 6))
        self.music_next_btn = tk.Button(
            track_right, text="NEXT ⏭", font=("Segoe UI", 9, "bold"),
            bd=0, padx=10, pady=6, bg="#2e3f4a", fg=TEXT, cursor="hand2",
            activebackground="#3d5566", activeforeground=TEXT,
            command=self._next_music_track)
        self.music_next_btn.pack(side="left")

        self.set_public_btn = make_row(
            "🌍 Public leaderboard",
            "Publish your best roll to the shared world board. Turn this off "
            "to keep new scores private.")
        self.set_public_btn.configure(command=self.toggle_public)

        self.set_color_btn = make_row(
            "🎨 Roll color style",
            f"{len(COLOR_THEMES)} gradient palettes. Random picks a new one "
            "each roll; Tier matches rarity; Rainbow animates the full spectrum.")
        self.set_color_btn.configure(command=self.cycle_color_mode)

        name_card = tk.Frame(page, bg=PANEL, padx=12, pady=10)
        name_card.pack(fill="x", pady=(0, 8))
        name_left = tk.Frame(name_card, bg=PANEL)
        name_left.pack(side="left", fill="x", expand=True)
        tk.Label(name_left, text="👤 Player name",
                 font=("Segoe UI", 11, "bold"), bg=PANEL, fg=TEXT,
                 anchor="w").pack(fill="x")
        tk.Label(name_left, text="Shown on your leaderboard. Up to 20 characters.",
                 font=("Segoe UI", 9), bg=PANEL, fg=MUTED,
                 anchor="w").pack(fill="x")
        name_right = tk.Frame(name_card, bg=PANEL)
        name_right.pack(side="right", padx=(10, 0))
        self.username_entry = tk.Entry(
            name_right, font=("Segoe UI", 10), bg=PANEL2, fg=TEXT,
            insertbackground=TEXT, width=18, bd=0, relief="flat")
        self.username_entry.pack(side="left", ipady=6, padx=(0, 6))
        self.username_entry.bind("<Return>", lambda e: self.save_username())
        self.username_save_btn = tk.Button(
            name_right, text="SAVE", font=("Segoe UI", 10, "bold"), bd=0,
            padx=12, pady=7, bg="#33427a", fg=TEXT, cursor="hand2",
            command=self.save_username)
        self.username_save_btn.pack(side="left")
        self.username_entry.insert(0, self.state.get("username", "Player"))

        reset_card = tk.Frame(page, bg="#2a1620", padx=12, pady=10)
        reset_card.pack(fill="x", pady=(4, 8))
        rleft = tk.Frame(reset_card, bg="#2a1620")
        rleft.pack(side="left", fill="x", expand=True)
        tk.Label(rleft, text="⚠ Reset save", font=("Segoe UI", 11, "bold"),
                 bg="#2a1620", fg="#ff8e9e", anchor="w").pack(fill="x")
        tk.Label(rleft, text="Erase LP, upgrades, rebirths, index, leaderboard and stats. "
                            "Your name is kept.",
                 font=("Segoe UI", 9), bg="#2a1620", fg=MUTED, anchor="w").pack(fill="x")
        tk.Button(reset_card, text="RESET", font=("Segoe UI", 10, "bold"), bd=0,
                  padx=12, pady=8, bg="#5a2436", fg="#ffb3c1", cursor="hand2",
                  command=self.reset_save).pack(side="right", padx=(10, 0))

        tk.Label(page,
                 text="Luck Names type faster on lower tiers — 50K+ types 2 letters at a time, "
                      "500K+ types 1 letter at a time, below 50K the name just appears.",
                 font=("Segoe UI", 9), bg=BG, fg=DIM, wraplength=740,
                 justify="left", anchor="w").pack(fill="x", pady=(6, 0))

        tk.Label(page, text="🛠 Admin panel: Ctrl+Shift+A",
                 font=("Segoe UI", 9, "bold"), bg=BG, fg=DIM,
                 anchor="w").pack(fill="x", pady=(4, 0))

    def toggle_star(self):
        self.state["star_spin"] = not self.state["star_spin"]
        if not self.state["star_spin"]:
            self._hide_star()
        else:
            self._refresh_star()
        self._update_settings_buttons()
        self._dirty = True

    def _init_audio(self):
        if (getattr(self, "_audio", None) is not None
                or getattr(self, "_audio_starting", False)
                or getattr(self, "_audio_closing", False)):
            return
        self._audio_starting = True

        def build_audio():
            try:
                audio = AudioEngine(
                    self.state.get("music_volume", DEFAULT_MUSIC_VOLUME),
                    self.state.get("sfx_volume", DEFAULT_SFX_VOLUME),
                    self.state.get("music_track", 0),
                )
                if getattr(self, "_audio_closing", False):
                    audio.close()
                    return
                self._audio = audio
                # The MCI worker may still be generating the first-run
                # soundtrack. start_music() queues the request, so playback
                # begins as soon as the audio thread is ready.
                audio.start_music()
            except Exception:
                self._audio = None
            finally:
                self._audio_starting = False

        threading.Thread(target=build_audio, daemon=True).start()

    def _sync_music_track(self):
        audio = getattr(self, "_audio", None)
        if audio is not None and audio.available:
            track = max(0, min(len(MUSIC_TRACKS) - 1, audio.music_track))
        else:
            track = max(0, min(len(MUSIC_TRACKS) - 1, _coerce_int(
                self.state.get("music_track", 0), 0)))
        if track != self._music_track_shown:
            self._music_track_shown = track
            if hasattr(self, "music_track_label"):
                self.music_track_label.configure(
                    text=(f"Track {track + 1}/{len(MUSIC_TRACKS)} · "
                          f"{MUSIC_TRACKS[track]['name']}"))
        if hasattr(self, "music_pause_btn"):
            playing = bool(audio is not None and audio.available
                           and audio.music_playing)
            self.music_pause_btn.configure(
                text="⏸ PAUSE" if playing else "▶ PLAY")
        if self.state.get("music_track") != track:
            self.state["music_track"] = track
            self._dirty = True

    def _toggle_music(self):
        audio = getattr(self, "_audio", None)
        if audio is None:
            self._init_audio()
            return
        if audio.available and audio.music_playing:
            audio.stop_music()
        else:
            volume = _coerce_int(
                self.state.get("music_volume", DEFAULT_MUSIC_VOLUME),
                DEFAULT_MUSIC_VOLUME)
            if volume <= 0:
                volume = DEFAULT_MUSIC_VOLUME
                self.state["music_volume"] = volume
                self._dirty = True
                if hasattr(self, "music_scale"):
                    self.music_scale.set(volume)
                if hasattr(self, "music_volume_label"):
                    self.music_volume_label.configure(text=f"{volume}%")
            audio.set_music_volume(volume)
            audio.start_music()
        self._music_track_shown = -1
        self._sync_music_track()

    def _next_music_track(self):
        audio = getattr(self, "_audio", None)
        if audio is not None and audio.available:
            audio.next_track()
        track = max(0, min(len(MUSIC_TRACKS) - 1, _coerce_int(
            self.state.get("music_track", 0), 0)))
        if audio is not None and audio.available:
            track = max(0, min(len(MUSIC_TRACKS) - 1, audio.music_track))
        else:
            track = (track + 1) % len(MUSIC_TRACKS)
            self.state["music_track"] = track
        self._music_track_shown = -1
        self._sync_music_track()
        self._dirty = True
        self.save_state()

    def _start_music_preview(self):
        if getattr(self, "_audio", None) is None:
            self._init_audio()
        audio = getattr(self, "_audio", None)
        if audio is not None:
            audio.set_music_volume(
                self.state.get("music_volume", DEFAULT_MUSIC_VOLUME))

    def _apply_sfx_volume(self):
        if getattr(self, "_audio", None) is None:
            self._init_audio()
        audio = getattr(self, "_audio", None)
        if audio is not None:
            audio.set_sfx_volume(
                self.state.get("sfx_volume", DEFAULT_SFX_VOLUME))

    def _preview_sfx(self):
        self._apply_sfx_volume()
        self._play_sfx("buy")

    def _on_music_volume(self, raw):
        try:
            value = max(0, min(100, int(round(float(raw)))))
        except (TypeError, ValueError):
            return
        self.state["music_volume"] = value
        self._dirty = True
        if hasattr(self, "music_volume_label"):
            self.music_volume_label.configure(text=f"{value}%")

    def _on_sfx_volume(self, raw):
        try:
            value = max(0, min(100, int(round(float(raw)))))
        except (TypeError, ValueError):
            return
        self.state["sfx_volume"] = value
        self._dirty = True
        if hasattr(self, "sfx_volume_label"):
            self.sfx_volume_label.configure(text=f"{value}%")

    def _play_sfx(self, name):
        if _coerce_int(self.state.get("sfx_volume", DEFAULT_SFX_VOLUME)) <= 0:
            return
        audio = getattr(self, "_audio", None)
        if audio is not None and audio.available:
            audio.play_sfx(name)
            return
        # Fallback for machines where MCI is unavailable: keep the rare-roll
        # chime working with the old system sound, but never beep on every roll.
        if winsound is not None and name in ("tier", "big"):
            try:
                winsound.PlaySound("SystemAsterisk",
                                   winsound.SND_ALIAS | winsound.SND_ASYNC)
            except Exception:
                pass

    def cycle_color_mode(self):
        order = ("random", "tier", "rainbow")
        current = str(self.state.get("color_mode", "random"))
        try:
            index = order.index(current)
        except ValueError:
            index = 0
        self.state["color_mode"] = order[(index + 1) % len(order)]
        self._dirty = True
        self._update_settings_buttons()
        self.save_state()
        # Repaint the current result so the change is visible immediately.
        if self._has_result and self._last_result is not None:
            tier = TIERS[self._last_result["tier"]]
            palette, rainbow = self._pick_result_palette(tier)
            self._result_palette = palette
            self._result_accent = palette[-1]
            self._result_rainbow = rainbow
            self._apply_result_colors(0.0)
            if rainbow:
                self._animate_colors()

    def cycle_star_style(self):
        order = ("auto",) + STAR_STYLES
        current = str(self.state.get("star_style", "auto"))
        try:
            index = order.index(current)
        except ValueError:
            index = 0
        self.state["star_style"] = order[(index + 1) % len(order)]
        self._dirty = True
        self._update_settings_buttons()
        self.save_state()
        if self._has_result and self._last_result is not None:
            self._star_style = self._pick_star_style(
                self._last_result["tier"])
            if self.state["star_spin"]:
                self._refresh_star()

    def cycle_bg_style(self):
        current = str(self.state.get("bg_style", "galaxy"))
        try:
            index = BACKGROUNDS.index(current)
        except ValueError:
            index = 0
        self.state["bg_style"] = BACKGROUNDS[(index + 1) % len(BACKGROUNDS)]
        self._dirty = True
        self._update_settings_buttons()
        self._draw_background(force=True)
        self.save_state()

    def toggle_public(self):
        self.state["public_on"] = not bool(self.state.get("public_on", True))
        self._dirty = True
        self._update_settings_buttons()
        if self.state["public_on"]:
            self._public_mark_dirty()
            self._request_public_board(force=True)
        else:
            self._public_dirty = False
        self._refresh_leaderboard()
        self.save_state()

    def _update_settings_buttons(self):
        on = self.state["star_spin"]
        self.set_star_btn.configure(text="ON" if on else "OFF",
                                    bg="#2e4a38" if on else PANEL2,
                                    fg="#9dffc4" if on else DIM)
        if hasattr(self, "set_star_style_btn"):
            style = str(self.state.get("star_style", "auto"))
            self.set_star_style_btn.configure(
                text=STAR_STYLE_LABELS.get(style, "AUTO"),
                bg="#2e3f4a" if style != "auto" else PANEL2,
                fg="#9de3ff" if style != "auto" else MUTED,
            )
        if hasattr(self, "set_bg_style_btn"):
            bg_style = str(self.state.get("bg_style", "galaxy"))
            self.set_bg_style_btn.configure(
                text=BACKGROUND_LABELS.get(bg_style, "GALAXY"),
                bg="#2e3f4a", fg="#9de3ff",
            )
        if hasattr(self, "music_scale"):
            music = max(0, min(100, _coerce_int(
                self.state.get("music_volume", DEFAULT_MUSIC_VOLUME),
                DEFAULT_MUSIC_VOLUME)))
            self.music_scale.set(music)
            self.music_volume_label.configure(text=f"{music}%")
        if hasattr(self, "sfx_scale"):
            sfx = max(0, min(100, _coerce_int(
                self.state.get("sfx_volume", DEFAULT_SFX_VOLUME),
                DEFAULT_SFX_VOLUME)))
            self.sfx_scale.set(sfx)
            self.sfx_volume_label.configure(text=f"{sfx}%")
        if hasattr(self, "music_track_label"):
            self._sync_music_track()
        public_on = bool(self.state.get("public_on", True))
        self.set_public_btn.configure(
            text="ON" if public_on else "OFF",
            bg="#2e4a38" if public_on else PANEL2,
            fg="#9dffc4" if public_on else DIM,
        )
        mode = str(self.state.get("color_mode", "random"))
        self.set_color_btn.configure(
            text=mode.upper(),
            bg="#2e3f4a" if mode != "random" else PANEL2,
            fg="#9de3ff" if mode != "random" else MUTED,
        )
        unlocked = self.state["upgrades"]["fastroll"] > 0
        fast = unlocked and self.state["fast"]
        self.set_fast_btn.configure(
            text=("ON" if fast else "OFF") if unlocked else "🔒 LOCKED",
            state="normal" if unlocked else "disabled",
            bg=("#2e4a38" if fast else PANEL2) if unlocked else PANEL2,
            fg=("#9dffc4" if fast else DIM) if unlocked else DIM,
            disabledforeground=DIM,
        )

    # ------------------------------------------------------------- game math
    # The curve is just a log10 multiplier for rolls. Values above this still
    # roll fine, but anything bigger is already past the Decimal exponent cap.
    LUCK_CURVE_CAP = 1e12

    def _apply_rebirth_mastery(self, value):
        level = self._upgrade_level("rebirthmastery")
        if level <= 0:
            return min(self.LUCK_CURVE_CAP, value)
        return min(self.LUCK_CURVE_CAP,
                   value * (1.0 + REBIRTH_MASTERY_PER_LEVEL * level))

    def _rebirth_luck_bonus(self, rebirths=None):
        """Permanent luck from rebirths, with diminishing returns.

        Each rebirth is worth less than the one before, so even a huge bulk
        rebirth stays sane. The result still grows without a hard cap.
        """
        if rebirths is None:
            rebirths = self.state.get("rebirths", 0)
        try:
            if isinstance(rebirths, Decimal):
                if not rebirths.is_finite() or rebirths <= 0:
                    return 0.0
                # Avoid float(Decimal('1e1000000')) while keeping useful
                # precision for every realistic save.
                if rebirths.adjusted() > 300:
                    rough = (rebirths.adjusted() + 1) * 3.32192809489
                    return self._apply_rebirth_mastery(
                        min(self.LUCK_CURVE_CAP, REBIRTH_LUCK_STEP * rough))
                count = float(rebirths)
            else:
                count = float(rebirths)
        except (ArithmeticError, OverflowError, TypeError, ValueError):
            return 0.0
        if not math.isfinite(count) or count <= 0:
            return 0.0
        return self._apply_rebirth_mastery(
            min(self.LUCK_CURVE_CAP, REBIRTH_LUCK_STEP * math.log2(1.0 + count)))

    def _format_curve(self, value):
        if value >= 10_000:
            return fmt_number(value)
        return f"{value:,.2f}"

    def luck_curve(self, auto=False):
        try:
            luck = self.state["upgrades"]["luck"]
            if isinstance(luck, Decimal):
                if not luck.is_finite() or luck > Decimal("1e15"):
                    return self.LUCK_CURVE_CAP
                luck = float(luck)
            else:
                luck = float(luck)
            if not math.isfinite(luck):
                return self.LUCK_CURVE_CAP
            value = (LUCK_BASE
                     + LUCK_PER_LEVEL * max(0.0, luck)
                     + self._rebirth_luck_bonus())
            if auto:
                value += AUTO_LUCK_PER_LEVEL * self._upgrade_level("autoluck")
        except (ArithmeticError, OverflowError, TypeError, ValueError):
            return LUCK_BASE
        if not math.isfinite(value) or value > self.LUCK_CURVE_CAP:
            return self.LUCK_CURVE_CAP
        return max(LUCK_BASE, value)

    def _upgrade_level(self, key):
        """Read an upgrade level without ever letting a bad save crash a roll."""
        try:
            level = float(self.state["upgrades"].get(key, 0))
        except (OverflowError, TypeError, ValueError):
            return 0.0
        if not math.isfinite(level):
            return 0.0
        spec = UPGRADES.get(key, {})
        cap = spec.get("max")
        if cap is not None:
            level = min(level, float(cap))
        return max(0.0, level)

    def _auto_interval(self):
        if self.state["upgrades"]["autoroll"] <= 0:
            return None
        speed = self._upgrade_level("autospeed")
        overclock = self._upgrade_level("overclock")
        interval = (5.0 * (0.85 ** speed)
                    * (OVERCLOCK_STEP ** overclock))
        return max(AUTO_INTERVAL_FLOOR, interval)

    def _crit_chance(self):
        try:
            level = float(self.state["upgrades"]["crit"])
            if not math.isfinite(level):
                level = 40.0
        except (OverflowError, TypeError, ValueError):
            level = 40.0
        return min(CRIT_CHANCE_CAP, max(0.0, CRIT_PER_LEVEL * level))

    def _crit_mult(self):
        return (CRIT_POWER_BASE
                + CRIT_POWER_STEP * self._upgrade_level("critpower"))

    def _fortune_mult(self):
        try:
            level = float(self.state["upgrades"]["fortune"])
        except (OverflowError, TypeError, ValueError):
            return 1e18
        if not math.isfinite(level):
            return 1e18
        return min(1e18, 1.0 + FORTUNE_PER_LEVEL * max(0.0, level))

    def _multi_lp_mult(self):
        """LP multiplier from Multi Roll: 1.10x at level 1, +0.10x per level."""
        return min(1e18, 1.0 + MULTI_LP_STEP * self._upgrade_level("multi"))

    def _tier_floor_chance(self):
        return min(0.50, TIER_FLOOR_CHANCE * self._upgrade_level("tierfloor"))

    def _jackpot_chance(self):
        return min(0.50, JACKPOT_CHANCE_PER_LEVEL
                   * self._upgrade_level("jackpot"))

    def _combo_mult(self):
        level = self._upgrade_level("combo")
        if level <= 0 or self._combo_count <= 1:
            return 1.0
        # Logarithmic growth means the first few chained rolls matter most,
        # while very long chains still get a bounded bonus instead of a
        # runaway multiplier that makes every later roll trivial.
        bonus = COMBO_PER_LEVEL * level * math.log2(self._combo_count)
        return 1.0 + min(COMBO_CAP, bonus)

    def _roll_one(self, auto=False):
        forced = self._force_next is not None
        floored = False
        if forced:
            raw = self._force_next
            val = raw if isinstance(raw, Decimal) else max(1, int(raw))
            self._force_next = None
        else:
            u = random.random()
            a = self.luck_curve(auto=auto)
            denominator = max(1e-16, 1.0 - u)
            log10_value = math.log10(1.0 / denominator) * a
            if not math.isfinite(log10_value):
                log10_value = DECIMAL_EXP_LIMIT - 100
            log10_value = min(log10_value, DECIMAL_EXP_LIMIT - 100)
            if log10_value < 320:
                try:
                    val = int((1.0 / denominator) ** a)
                except (OverflowError, ValueError):
                    val = number_from_log10(log10_value)
            else:
                val = number_from_log10(log10_value)

            floor_chance = self._tier_floor_chance()
            if floor_chance > 0 and random.random() < floor_chance:
                floored = True
                val = max(val, TIER_FLOOR_VALUE)

        crit = bool(self._force_crit)
        if not crit and not forced:
            crit_chance = self._crit_chance()
            crit = crit_chance > 0 and random.random() < crit_chance
        if crit:
            try:
                factor = self._crit_mult()
                if isinstance(val, Decimal):
                    val *= Decimal(str(factor))
                else:
                    val *= factor
            except (OverflowError, InvalidOperation):
                pass

        jackpot = bool(self._force_jackpot)
        if not jackpot and not forced:
            jackpot_chance = self._jackpot_chance()
            jackpot = jackpot_chance > 0 and random.random() < jackpot_chance
        if jackpot:
            try:
                val *= JACKPOT_MULT
            except (OverflowError, InvalidOperation):
                pass

        val = max(1, val)
        return {"val": val, "tier": self.tier_index(val), "crit": crit,
                "jackpot": jackpot, "floored": floored, "auto": auto}

    def _clear_forced_effects(self):
        """Disarm the admin crit/jackpot toggles after one roll batch."""
        if not (self._force_crit or self._force_jackpot):
            return
        self._force_crit = False
        self._force_jackpot = False
        self._refresh_force_buttons()
        self._admin_refresh_status()

    def tier_index(self, val):
        for i, tier in enumerate(TIERS):
            if val <= tier["hi"]:
                return i
        return len(TIERS) - 1

    def _gain_lp(self, amount):
        if amount <= 0:
            return
        try:
            mult = self._fortune_mult()
        except (OverflowError, TypeError):
            mult = 1.0
        gain = int(amount * mult)
        self.state["lp"] += gain
        self.state["total_lp"] += gain
        self.earn_window.append((time.time(), gain))

    def _draw_combo_bar(self, fraction):
        if not hasattr(self, "combo_bar"):
            return
        try:
            self.combo_bar.delete("all")
            width = 130
            self.combo_bar.create_rectangle(
                0, 0, width, 7, fill=PANEL2, outline="")
            filled = int(max(0.0, min(1.0, fraction)) * width)
            if filled > 0:
                color = ("#ff6b6b" if fraction < 0.30 else
                         "#ff9f43" if fraction < 0.62 else ACCENT)
                self.combo_bar.create_rectangle(
                    0, 0, filled, 7, fill=color, outline="")
            for tick in (26, 52, 78, 104):
                self.combo_bar.create_line(tick, 0, tick, 7, fill=BG)
        except tk.TclError:
            pass

    def _viz_step(self):
        try:
            c = self.viz_canvas
            c.delete("all")
            phase = self._viz_phase
            volume = _coerce_int(self.state.get("music_volume",
                                              DEFAULT_MUSIC_VOLUME))
            if volume <= 0:
                palette = ("#2b3563", "#33427a", "#2b3563")
            else:
                palette = ("#5aa9ff", "#c17bff", "#ff8fd8", "#7dffd0")
            loud = 0.55 + 0.45 * min(1.0, max(0.0, volume / 70.0))
            for i in range(12):
                wave = abs(math.sin(phase * (1.05 + i * 0.13) + i * 0.85))
                amp = 2.0 + 15.0 * wave * (loud if volume > 0 else 0.35)
                x = 2 + i * 6.2
                col = palette[i % len(palette)]
                c.create_rectangle(x, 20 - amp, x + 4.4, 20,
                                   fill=col, outline="")
                peak = max(1.0, amp - 3.0)
                c.create_rectangle(x, 20 - peak - 2, x + 4.4, 20 - peak,
                                   fill="#ffffff", outline="",
                                   stipple="gray50")
            self._viz_phase = (phase + 0.26) % math.tau
            self._viz_job = self.root.after(70, self._viz_step)
        except tk.TclError:
            self._viz_job = None

    def _draw_background(self, force=False):
        """Paint the selected backdrop once per canvas size, behind everything."""
        c = self.canvas
        width = max(50, c.winfo_width())
        height = max(50, c.winfo_height())
        style = str(self.state.get("bg_style", "galaxy"))
        if style not in BACKGROUNDS:
            style = "galaxy"
        key = (width, height, style)
        if not force and key == self._bg_key and c.find_withtag("bg"):
            return
        c.delete("bg")
        self._bg_key = key
        seed = width * 131 + height * 17 + BACKGROUNDS.index(style) * 7919
        rng = random.Random(seed)
        if style == "galaxy":
            self._bg_galaxy(c, rng, width, height)
        elif style == "nebula":
            self._bg_nebula(c, rng, width, height)
        elif style == "aurora":
            self._bg_aurora(c, rng, width, height)
        elif style == "grid":
            self._bg_grid(c, rng, width, height)
        elif style == "void":
            self._bg_void(c, rng, width, height)
        else:
            self._bg_starfield(c, rng, width, height)
        # A resize can repaint the background while a result is still on
        # screen; keep it underneath every scene/result item.
        c.tag_lower("bg")

    def _bg_scatter(self, c, rng, width, height, count, colors=None,
                    min_radius=0.6, max_radius=2.2, top=0.0, bottom=None):
        colors = colors or ("#3b4a7a", "#55689c", "#7d8fc4", "#a8b8ff")
        bottom = height if bottom is None else bottom
        for _ in range(count):
            x = rng.uniform(0, width)
            y = rng.uniform(top, bottom)
            radius = rng.uniform(min_radius, max_radius)
            color = rng.choice(colors)
            c.create_oval(x - radius, y - radius, x + radius, y + radius,
                          fill=color, outline="", tags="bg")

    def _bg_starfield(self, c, rng, width, height):
        c.create_rectangle(0, 0, width, height, fill="#0b1226",
                           outline="", tags="bg")
        for i, color in enumerate(("#101a36", "#0e1730", "#131d3b")):
            y0 = height * (0.24 + 0.20 * i)
            c.create_rectangle(0, y0, width, y0 + height * 0.16,
                               fill=color, outline="", stipple="gray12",
                               tags="bg")
        self._bg_scatter(c, rng, width, height,
                         min(150, max(45, width * height // 5200)))
        for _ in range(7):
            x = rng.uniform(0, width)
            y = rng.uniform(0, height)
            size = rng.uniform(1.8, 4.0)
            pts = star_points(x, y, size * 2.2, size * 0.6,
                              rng.uniform(0, math.tau), points=4)
            c.create_polygon(*[v for pt in pts for v in pt],
                             fill="#7d8fc4", outline="", stipple="gray50",
                             tags="bg")

    def _bg_galaxy(self, c, rng, width, height):
        c.create_rectangle(0, 0, width, height, fill="#050814",
                           outline="", tags="bg")
        for i, color in enumerate(("#0c1230", "#0a0f28", "#111634")):
            y0 = height * (0.16 + 0.22 * i)
            c.create_rectangle(0, y0, width, y0 + height * 0.20,
                               fill=color, outline="", stipple="gray12",
                               tags="bg")
        cx = width * rng.uniform(0.56, 0.66)
        cy = height * rng.uniform(0.38, 0.50)
        reach = min(width, height) * 0.54
        for factor, color, stipple in (
                (1.45, "#111a3c", "gray12"),
                (0.98, "#1d2450", "gray12"),
                (0.52, "#3b3266", "gray25")):
            rx = reach * factor
            ry = rx * 0.60
            c.create_oval(cx - rx, cy - ry, cx + rx, cy + ry,
                          fill=color, outline="", stipple=stipple, tags="bg")
        arm_colors = ("#8fa8ff", "#c58bff", "#7de3ff", "#ff9fd6")
        for arm in range(3):
            phase = arm * math.tau / 3 + rng.uniform(-0.18, 0.18)
            for step in range(82):
                t = step / 82.0
                angle = phase + t * 4.7
                radius = reach * (0.08 + 0.92 * t)
                x = cx + math.cos(angle) * radius
                y = cy + math.sin(angle) * radius * 0.56
                size = 0.7 + 2.6 * (1.0 - t) ** 1.6 + rng.uniform(0.0, 0.9)
                color = arm_colors[(arm + step // 20) % len(arm_colors)]
                if t > 0.58:
                    c.create_oval(x - size, y - size, x + size, y + size,
                                  fill=color, outline="", stipple="gray50",
                                  tags="bg")
                else:
                    c.create_oval(x - size, y - size, x + size, y + size,
                                  fill=color, outline="", tags="bg")
        for radius, color, stipple in (
                (reach * 0.20, "#ffe9c4", "gray25"),
                (reach * 0.11, "#fff6df", ""),
                (reach * 0.055, "#ffffff", "")):
            c.create_oval(cx - radius, cy - radius * 0.72,
                          cx + radius, cy + radius * 0.72,
                          fill=color, outline="",
                          stipple=stipple, tags="bg")
        self._bg_scatter(c, rng, width, height, 90,
                         colors=("#3b4a7a", "#55689c", "#7d8fc4", "#a8b8ff"),
                         min_radius=0.6, max_radius=1.8)
        for _ in range(6):
            x = rng.uniform(0, width)
            y = rng.uniform(0, height)
            size = rng.uniform(1.8, 4.2)
            pts = star_points(x, y, size * 2.2, size * 0.55,
                              rng.uniform(0, math.tau), points=4)
            c.create_polygon(*[v for pt in pts for v in pt],
                             fill="#c8d4ff", outline="", stipple="gray50",
                             tags="bg")

    def _bg_nebula(self, c, rng, width, height):
        c.create_rectangle(0, 0, width, height, fill="#070a14",
                           outline="", tags="bg")
        clouds = (
            ("#3a2a6e", "gray12"), ("#1e3f63", "gray12"),
            ("#5a2a55", "gray12"), ("#243b6b", "gray25"),
            ("#2a4a58", "gray12"), ("#4a2a5e", "gray25"),
        )
        for i in range(17):
            x = rng.uniform(-0.10, 1.10) * width
            y = rng.uniform(0.05, 0.95) * height
            rx = rng.uniform(0.10, 0.30) * width
            ry = rng.uniform(0.08, 0.26) * height
            color, stipple = clouds[i % len(clouds)]
            c.create_oval(x - rx, y - ry, x + rx, y + ry,
                          fill=color, outline="", stipple=stipple, tags="bg")
        self._bg_scatter(c, rng, width, height,
                         min(150, max(55, width * height // 6000)),
                         colors=("#55689c", "#7d8fc4", "#a8b8ff",
                                 "#ff9fd6", "#9de3ff"))
        for _ in range(5):
            x = rng.uniform(0, width)
            y = rng.uniform(0, height)
            size = rng.uniform(2.2, 5.0)
            pts = star_points(x, y, size * 2.4, size * 0.55,
                              rng.uniform(0, math.tau), points=4)
            c.create_polygon(*[v for pt in pts for v in pt],
                             fill="#e8eeff", outline="", stipple="gray50",
                             tags="bg")

    def _bg_aurora(self, c, rng, width, height):
        c.create_rectangle(0, 0, width, height, fill="#060b16",
                           outline="", tags="bg")
        self._bg_scatter(c, rng, width, height, 110,
                         colors=("#3b4a7a", "#55689c", "#7d8fc4",
                                 "#a8b8ff"),
                         min_radius=0.5, max_radius=1.7)
        bands = (
            ("#2a8f78", "gray25"), ("#2b6f9e", "gray25"),
            ("#5a3d8f", "gray25"), ("#2f8f9e", "gray12"),
        )
        for i, (color, stipple) in enumerate(bands):
            top = height * (0.08 + i * 0.075)
            amp = height * (0.022 + i * 0.006)
            thickness = height * (0.10 + i * 0.018)
            top_pts = []
            bottom_pts = []
            for step in range(33):
                x = width * step / 32.0
                wave = (math.sin(step * 0.55 + i * 1.7) * amp
                        + math.sin(step * 0.23 + i * 0.8) * amp * 0.55)
                top_pts.append((x, top + wave))
                bottom_pts.append((x, top + wave + thickness))
            points = top_pts + list(reversed(bottom_pts))
            c.create_polygon(*[v for pt in points for v in pt],
                             fill=color, outline="", stipple=stipple,
                             tags="bg")
        c.create_rectangle(0, height * 0.60, width, height,
                           fill="#07101f", outline="", stipple="gray12",
                           tags="bg")
        for _ in range(4):
            x = rng.uniform(0, width)
            y = rng.uniform(0, height * 0.55)
            size = rng.uniform(2.0, 4.5)
            pts = star_points(x, y, size * 2.2, size * 0.5,
                              rng.uniform(0, math.tau), points=4)
            c.create_polygon(*[v for pt in pts for v in pt],
                             fill="#d8fff4", outline="", stipple="gray50",
                             tags="bg")

    def _bg_grid(self, c, rng, width, height):
        c.create_rectangle(0, 0, width, height, fill="#090517",
                           outline="", tags="bg")
        horizon = height * 0.58
        c.create_rectangle(0, 0, width, horizon, fill="#1a0d2e",
                           outline="", stipple="gray12", tags="bg")
        self._bg_scatter(c, rng, width, height, 70,
                         colors=("#55689c", "#7d8fc4", "#a8b8ff"),
                         min_radius=0.5, max_radius=1.6,
                         top=0, bottom=horizon * 0.90)
        cx = width * 0.5
        cy = horizon * 0.64
        radius = min(width, height) * 0.17
        c.create_oval(cx - radius * 1.45, cy - radius * 1.45,
                      cx + radius * 1.45, cy + radius * 1.45,
                      fill="#3a1240", outline="", stipple="gray12", tags="bg")
        c.create_oval(cx - radius, cy - radius, cx + radius, cy + radius,
                      fill="#ff6f91", outline="", stipple="gray25", tags="bg")
        for i in range(1, 8):
            dy = -radius + (2.0 * radius) * i / 8.0
            half = math.sqrt(max(0.0, radius * radius - dy * dy))
            c.create_line(cx - half, cy + dy, cx + half, cy + dy,
                          fill="#090517", width=max(2, int(radius * 0.08)),
                          tags="bg")
        c.create_rectangle(0, horizon - 1, width, horizon + 2,
                           fill="#ff8fb3", outline="", stipple="gray50",
                           tags="bg")
        for i in range(-8, 9):
            x = cx + i * width * 0.12
            c.create_line(cx, horizon, x, height, fill="#2b2a5e",
                          tags="bg")
        for i in range(1, 14):
            t = (i / 13.0) ** 1.7
            y = horizon + (height - horizon) * t
            c.create_line(0, y, width, y, fill="#2b2a5e", tags="bg")

    def _bg_void(self, c, rng, width, height):
        c.create_rectangle(0, 0, width, height, fill="#03050c",
                           outline="", tags="bg")
        c.create_oval(-width * 0.15, height * 0.30,
                      width * 0.92, height * 1.25,
                      fill="#0a1024", outline="", stipple="gray12",
                      tags="bg")
        self._bg_scatter(c, rng, width, height,
                         min(130, max(40, width * height // 7000)),
                         colors=("#2b3563", "#3b4a7a", "#55689c",
                                 "#7d8fc4", "#a8b8ff"),
                         min_radius=0.4, max_radius=1.8)
        px = width * 0.78
        py = height * 0.72
        pr = min(width, height) * 0.22
        c.create_oval(px - pr * 1.55, py - pr * 0.38,
                      px + pr * 1.55, py + pr * 0.38,
                      outline="#3b4a7a", width=1, tags="bg")
        c.create_oval(px - pr * 1.78, py - pr * 0.47,
                      px + pr * 1.78, py + pr * 0.47,
                      outline="#2b3563", width=1, tags="bg")
        c.create_oval(px - pr, py - pr, px + pr, py + pr,
                      fill="#0b1122", outline="#33427a", width=2, tags="bg")
        c.create_arc(px - pr, py - pr, px + pr, py + pr,
                     start=198, extent=92, style="arc",
                     outline="#7d8fc4", width=3, tags="bg")
        c.create_arc(px - pr, py - pr, px + pr, py + pr,
                     start=20, extent=72, style="arc",
                     outline="#55689c", width=2, tags="bg")
        x0 = width * 0.14
        y0 = height * 0.16
        c.create_line(x0, y0, x0 + width * 0.13, y0 + height * 0.055,
                      fill="#a8b8ff", width=2, tags="bg")

    # --------------------------------------------------------- ambient layer
    def _start_ambient(self):
        """Twinkling foreground stars and the occasional shooting star."""
        if not self._bg_stars:
            rng = random.Random(4242)
            for _ in range(26):
                self._bg_stars.append({
                    "x": rng.uniform(0.02, 0.98),
                    "y": rng.uniform(0.03, 0.97),
                    "size": rng.uniform(0.9, 2.6),
                    "phase": rng.uniform(0.0, math.tau),
                    "speed": rng.uniform(0.6, 2.2),
                    "color": rng.choice(("#7d8fc4", "#a8b8ff", "#c8d4ff",
                                         "#ffd9f2", "#b9fff2")),
                    "star": rng.random() < 0.28,
                })
        if self._bg_job is None:
            self._ambient_step()

    def _ambient_step(self):
        try:
            if self._scene_active or self._chosen_tab != "roll":
                self._bg_job = self.root.after(140, self._ambient_step)
                return
            c = self.canvas
            c.delete("bgfx")
            width = max(50, c.winfo_width())
            height = max(50, c.winfo_height())
            if width < 50 or height < 50:
                self._bg_job = self.root.after(140, self._ambient_step)
                return
            now = time.perf_counter()
            for s in self._bg_stars:
                tw = 0.5 + 0.5 * math.sin(now * s["speed"] + s["phase"])
                radius = s["size"] * (0.45 + 0.95 * tw)
                x = s["x"] * width
                y = s["y"] * height
                color = lerp_color(s["color"], "#ffffff", 0.45 * tw)
                c.create_oval(x - radius, y - radius, x + radius, y + radius,
                              fill=color, outline="", tags="bgfx")
                if s["star"] and tw > 0.82:
                    glint = radius * 2.6
                    pts = star_points(x, y, glint, glint * 0.30,
                                      s["phase"] + now * 0.4, points=4)
                    c.create_polygon(*[v for pt in pts for v in pt],
                                     fill="#ffffff", outline="", tags="bgfx")
            # A shooting star crosses the top of the sky about every 9s.
            cycle = now % 9.0
            if cycle < 0.85 and self._has_result is False:
                p = cycle / 0.85
                sx = width * (0.08 + 0.78 * p)
                sy = height * (0.10 + 0.30 * p)
                tail = 90 + 40 * (1.0 - p)
                c.create_line(sx - tail, sy - tail * 0.42, sx, sy,
                              fill="#dfe8ff", width=2,
                              stipple="gray50", tags="bgfx")
                c.create_oval(sx - 2.2, sy - 2.2, sx + 2.2, sy + 2.2,
                              fill="#ffffff", outline="", tags="bgfx")
            c.tag_raise("bgfx", "bg")
            self._bg_job = self.root.after(110, self._ambient_step)
        except tk.TclError:
            self._bg_job = None

    def _stop_ambient(self):
        if self._bg_job is not None:
            try:
                self.root.after_cancel(self._bg_job)
            except Exception:
                pass
            self._bg_job = None
        try:
            self.canvas.delete("bgfx")
        except tk.TclError:
            pass

    def _refresh_combo_ui(self):
        if not hasattr(self, "combo_label"):
            return
        level = self._upgrade_level("combo")
        mult = self._combo_mult()
        remaining = 0.0
        if self._combo_count > 0:
            remaining = max(0.0, 1.0 - (
                time.perf_counter() - self._last_combo_time) / COMBO_WINDOW)
        try:
            if level <= 0:
                self.combo_label.configure(text="COMBO —", fg=MUTED)
            else:
                self.combo_label.configure(
                    text=f"COMBO ×{mult:.2f}",
                    fg=ACCENT if mult > 1.0 else MUTED)
            self._draw_combo_bar(remaining)
        except tk.TclError:
            pass

    def _combo_tick(self):
        try:
            now = time.perf_counter()
            if (self._combo_count > 0
                    and now - self._last_combo_time > COMBO_WINDOW):
                self._combo_count = 0
            self._refresh_combo_ui()
            if self._combo_count > 0:
                self._combo_job = self.root.after(90, self._combo_tick)
            else:
                self._combo_job = None
        except tk.TclError:
            self._combo_job = None

    def _bump_combo(self):
        level = self._upgrade_level("combo")
        now = time.perf_counter()
        if level <= 0:
            self._combo_count = 0
            self._last_combo_time = now
            self._refresh_combo_ui()
            return
        if (self._combo_count > 0
                and now - self._last_combo_time <= COMBO_WINDOW):
            self._combo_count += 1
        else:
            self._combo_count = 1
        self._last_combo_time = now
        self._combo_peak = max(self._combo_peak, self._combo_count)
        if self._combo_count in (5, 10, 25, 50, 100):
            self._play_sfx("combo")
        self._refresh_combo_ui()
        if self._combo_job is None:
            self._combo_job = self.root.after(90, self._combo_tick)

    def _apply_results(self, results):
        count = len(results)
        multi_factor = 1.0 + (MULTI_BONUS_PER_LEVEL
                              * self._upgrade_level("multibonus")
                              * max(0, count - 1))
        multi_lp_factor = self._multi_lp_mult()
        combo_factor = self._combo_mult()
        gold_level = self._upgrade_level("goldcrit")
        star_level = self._upgrade_level("starfortune")
        total = 0.0
        previous_best = _coerce_number(self.state.get("best", 0))
        for r in results:
            tier = TIERS[r["tier"]]
            reward = float(tier["reward"])
            if r.get("crit"):
                reward *= 1.0 + GOLD_CRIT_PER_LEVEL * gold_level
            if r["val"] >= STAR_MIN:
                reward *= 1.0 + STAR_FORTUNE_PER_LEVEL * star_level
            total += reward
            cell = self.state["index"][tier["name"]]
            cell["count"] += 1
            cell["best"] = max(cell["best"], r["val"])
            self.state["rolls"] += 1
            self.state["best"] = max(self.state["best"], r["val"])
        total *= multi_factor * multi_lp_factor * combo_factor
        if self.state["best"] > previous_best:
            self._public_mark_dirty()
        # Newest results first: appendleft in roll order so the feed starts
        # with the last roll of the batch, and keep the whole batch visible.
        for r in results:
            self.feed.appendleft(r)
        # Render once for the whole batch. Rendering inside the loop rebuilt
        # the entire feed for every result, which made Multi Roll lag hard.
        self._render_feed()
        if not self.state.get("admin_used"):
            self._record_leaderboard(results)
        self._gain_lp(total)
        self._dirty = True
        self._refresh_stats()
        if self._chosen_tab == "upgrades":
            self._refresh_upgrade_cards()
        elif self._chosen_tab == "index":
            self._refresh_index()

    def _on_enter(self, event):
        if isinstance(event.widget, (tk.Entry, tk.Text)):
            return
        self.do_roll()

    def do_roll(self, auto=False):
        if self._scene_active:
            return
        self._play_sfx(random.choice(("roll", "roll2", "roll3")))
        self._suppress_auto_until = time.perf_counter() + 1.8
        self._bump_combo()
        forced_effect = self._force_crit or self._force_jackpot
        count = 1 if self._force_next is not None else 1 + self.state["upgrades"]["multi"]
        results = [self._roll_one(auto=auto) for _ in range(count)]
        self._clear_forced_effects()
        self._apply_results(results)
        best = max(results, key=lambda r: (r["val"], bool(r.get("jackpot")),
                                           r["crit"]))
        fast_ready = (self.state["fast"] and self.state["upgrades"]["fastroll"] > 0
                      and not forced_effect)
        if fast_ready:
            self._reveal(best)
        else:
            self._start_scene(best, results)

    # ------------------------------------------------------------ feed/stats
    def _record_leaderboard(self, results):
        """Keep the best personal rolls. Admin-modified saves are excluded."""
        board = list(self.state.get("leaderboard", []))
        now = time.time()
        for r in results:
            board.append({
                "val": r["val"],
                "tier": r["tier"],
                "crit": bool(r["crit"]),
                "jackpot": bool(r.get("jackpot")),
                "when": now,
            })
        board.sort(key=lambda e: (e["val"], e["crit"], e["when"]),
                   reverse=True)
        self.state["leaderboard"] = board[:LEADERBOARD_SIZE]
        if self._chosen_tab == "leaderboard":
            self._refresh_leaderboard()

    def _render_feed(self):
        for widget in self.feed_frame.winfo_children():
            widget.destroy()
        # Wrap the latest results instead of hiding most of a Multi Roll batch.
        for idx, r in enumerate(list(self.feed)[:30]):
            tier = TIERS[r["tier"]]
            color = self._display_color(tier)
            text = fmt_number(r["val"]) + ("✦" if r["crit"] else "")
            if r.get("jackpot"):
                text += "🎰"
            tk.Label(self.feed_frame, text=text, font=("Segoe UI", 9, "bold"),
                     bg=BG, fg=color).grid(
                row=idx // 10, column=idx % 10, sticky="w", padx=(0, 8), pady=1)

    def _refresh_stats(self):
        self.stat_labels["rolls"].configure(text=fmt_number(self.state["rolls"]))
        best = self.state["best"]
        self.stat_labels["best"].configure(
            text=("1 in " + fmt_number(best)) if best else "—")
        now = time.time()
        while self.earn_window and now - self.earn_window[0][0] > 30:
            self.earn_window.popleft()
        if self.earn_window:
            span = max(3.0, now - self.earn_window[0][0])
            lps = sum(g for _, g in self.earn_window) / span
        else:
            lps = 0.0
        self.stat_labels["lpsec"].configure(text=fmt_number(int(lps)) + "/s")
        self.stat_labels["total_lp"].configure(
            text=fmt_number(self.state["total_lp"]))
        self.stat_labels["rebirths"].configure(
            text=fmt_number(self.state["rebirths"]))
        luck = self.luck_curve()
        self.stat_labels["luck"].configure(
            text=("∞" if luck >= 1e18 else self._format_curve(luck)))

    def _update_lp_badges(self):
        text = f"💎 {fmt_number(self.state['lp'])} LP"
        self.lp_badge.configure(text=text)
        self.up_lp.configure(text=text)

    # ------------------------------------------------------------- reveal ui
    def _display_color(self, tier):
        if tier["kind"] == "solid":
            return tier["color"]
        if tier["kind"] == "gradient":
            return "#8fe6ff"
        return "#ff8fd8"

    def _pick_star_style(self, tier_index):
        """Pick the silhouette for this result. AUTO keeps every roll fresh."""
        style = str(self.state.get("star_style", "auto"))
        if style in STAR_STYLES:
            return style
        return random.choice(STAR_STYLES)

    def _pick_result_palette(self, tier):
        """Choose a gradient for one result according to the player setting."""
        tier_palettes = TIER_PALETTES.get(tier["name"], [])
        mode = str(self.state.get("color_mode", "random"))
        if mode == "tier" and tier_palettes:
            palette = random.choice(tier_palettes)
        elif mode == "rainbow":
            base = random.random()
            palette = (
                hsv_hex(base, 0.85, 1.0),
                hsv_hex(base + 1 / 3, 0.90, 1.0),
                hsv_hex(base + 2 / 3, 0.90, 1.0),
            )
        elif tier_palettes and random.random() < 0.5:
            # Half the time keep the tier's own colors; otherwise pull from
            # the wider shared palette so consecutive rolls look different.
            palette = random.choice(tier_palettes)
        else:
            palette = random.choice(COLOR_THEMES + list(tier_palettes))
        rainbow = (mode == "rainbow"
                   or (tier["kind"] == "rainbow"
                       and random.random() < RAINBOW_CHANCE.get(tier["name"], 0.0)))
        return palette, rainbow

    def _result_font(self):
        return tkfont.Font(family="Consolas", size=30, weight="bold")

    def _layout_result(self):
        """Centre the result block on the canvas, over the live backdrop."""
        if not self._result_char_specs and self._result_name_item is None:
            return
        width = max(50, self.canvas.winfo_width())
        height = max(50, self.canvas.winfo_height())
        cx = width / 2.0
        star_h = 222 if self._result_star_visible else 0
        text_h = 58
        name_gap = 2
        name_h = 26
        tier_gap = 6
        tier_h = 22
        total = star_h + text_h + name_gap + name_h + tier_gap + tier_h
        top = height / 2.0 - total / 2.0
        self._result_star_center = (cx, top + 110.0)
        text_top = top + star_h
        name_y = text_top + text_h + name_gap + name_h / 2.0
        tier_y = text_top + text_h + name_gap + name_h + tier_gap + tier_h / 2.0
        self._result_name_center = (cx, name_y)
        self._result_tier_center = (cx, tier_y)

        font = self._result_font()
        line = font.metrics("linespace")
        y = int(round(text_top + (text_h - line) / 2.0))
        total_w = sum(char_w for _, _, char_w in self._result_char_specs)
        x = cx - total_w / 2.0
        base = []
        for item, _ch, char_w in self._result_char_specs:
            px = int(round(x))
            self.canvas.coords(item, px, y)
            base.append((item, px, y))
            x += char_w
        self._result_text_base = base

        if self._result_name_item is not None:
            self.canvas.coords(self._result_name_item, cx, name_y)
        if self._result_tier_item is not None:
            self.canvas.coords(self._result_tier_item, cx, tier_y)
        self.canvas.tag_raise("result_text")
        self.canvas.tag_raise("result_name")
        self.canvas.tag_raise("result_tier")
        if self._result_star_visible:
            self._draw_star()

    def _show_result_items(self):
        try:
            self.canvas.itemconfigure("result", state="normal")
        except tk.TclError:
            return
        self._result_visible = True

    def _hide_result_items(self):
        try:
            self.canvas.itemconfigure("result", state="hidden")
        except tk.TclError:
            pass
        self._result_visible = False

    def _clear_result(self):
        self._stop_color_anim()
        self._cancel_fly()
        self._stop_text_shake()
        try:
            self.canvas.delete("result")
        except tk.TclError:
            pass
        self._result_labels = []
        self._result_text_base = []
        self._result_char_specs = []
        self._result_name_item = None
        self._result_tier_item = None
        self._result_name_center = (0.0, 0.0)
        self._result_tier_center = (0.0, 0.0)
        self._result_star_visible = False
        self._result_visible = False
        self._has_result = False

    def _set_name_text(self, text):
        if self._result_name_item is None:
            return
        try:
            self.canvas.itemconfigure(self._result_name_item, text=text)
        except tk.TclError:
            pass

    def _set_name_color(self, color):
        if self._result_name_item is None:
            return
        try:
            self.canvas.itemconfigure(self._result_name_item, fill=color)
        except tk.TclError:
            pass

    def _set_name_offset(self, dx=0, dy=0):
        if self._result_name_item is None:
            return
        bx, by = self._result_name_center
        try:
            self.canvas.coords(self._result_name_item, bx + dx, by + dy)
        except tk.TclError:
            pass

    def _show_result(self, result):
        self._stop_color_anim()
        self._reset_text_offset()
        self.canvas.delete("result")
        self._result_labels = []
        self._result_text_base = []
        self._result_char_specs = []
        self._result_name_item = None
        self._result_tier_item = None
        self._result_star_visible = False
        self._result_visible = False

        tier = TIERS[result["tier"]]
        self._result_palette, self._result_rainbow = self._pick_result_palette(tier)
        self._result_accent = self._result_palette[-1]
        text_font = self._result_font()
        number = fmt_number(result["val"])
        prefix = "1 in "
        for ch in prefix:
            item = self.canvas.create_text(
                0, 0, text=ch, font=("Consolas", 30, "bold"),
                fill=MUTED, anchor="nw", tags=("result", "result_text"))
            self._result_char_specs.append(
                (item, ch, text_font.measure(ch)))
        for ch in number:
            item = self.canvas.create_text(
                0, 0, text=ch, font=("Consolas", 30, "bold"),
                fill=TEXT, anchor="nw", tags=("result", "result_text"))
            self._result_labels.append(item)
            self._result_char_specs.append(
                (item, ch, text_font.measure(ch)))

        self._result_tier = result["tier"]
        self._star_style = self._pick_star_style(result["tier"])
        self._anim_phase = 0.0
        self._apply_result_colors(0.0)

        label_parts = []
        if result.get("jackpot"):
            label_parts.append("JACKPOT ×100")
        if result["crit"]:
            label_parts.append(f"CRIT ×{self._crit_mult():g}")
        label_parts.append(tier["name"].upper())
        label = "   ·   ".join(label_parts)
        label_color = "#ffd166" if result.get("jackpot") else tier["name_color"]
        self._result_name_item = self.canvas.create_text(
            0, 0, text="", font=("Segoe UI", 12, "bold"), fill=MUTED,
            anchor="center", tags=("result", "result_name"))
        self._result_tier_item = self.canvas.create_text(
            0, 0, text=label, font=("Segoe UI", 11, "bold"),
            fill=label_color, anchor="center", width=430,
            justify="center", tags=("result", "result_tier"))
        self._layout_result()
        self._show_result_items()

        if self._result_rainbow:
            self._animate_colors()

    def _apply_result_colors(self, phase):
        labels = self._result_labels
        count = max(1, len(labels))
        for i, item in enumerate(labels):
            if self._result_rainbow:
                hue = (i / count * 0.9 + phase) % 1.0
                color = hsv_hex(hue, 0.8, 1.0)
            else:
                f = i / max(1, count - 1) if count > 1 else 0.0
                color = gradient_color(self._result_palette, f)
            try:
                self.canvas.itemconfigure(item, fill=color)
            except tk.TclError:
                return

    def _restore_letter_colors(self):
        try:
            self._apply_result_colors(self._anim_phase)
        except tk.TclError:
            pass

    def _animate_colors(self):
        try:
            if not self._result_rainbow:
                return
            self._anim_phase = (self._anim_phase + 0.03) % 1.0
            self._apply_result_colors(self._anim_phase)
            self._color_job = self.root.after(90, self._animate_colors)
        except tk.TclError:
            return

    def _stop_color_anim(self):
        if self._color_job is not None:
            try:
                self.root.after_cancel(self._color_job)
            except Exception:
                pass
            self._color_job = None

    # ---------------------------------------------------------- dice cutscene
    def _draw_die(self, cx, cy, size, angle_deg, face, tag="scene", accent=None,
                  shadow=True, fill="#f1f4ff", pip="#1b2340", outline=None,
                  width=2, squash=1.0, depth=True, sheen=True):
        h = size / 2.0
        ang = math.radians(angle_deg)
        ca, sa = math.cos(ang), math.sin(ang)
        sx = max(0.35, min(2.6, float(squash)))
        sy = 1.0 / sx

        def rot(px, py):
            px *= sx
            py *= sy
            return (cx + px * ca - py * sa, cy + px * sa + py * ca)

        k = max(3.0, h * 0.22)
        local = [(-h + k, -h), (h - k, -h), (h, -h + k), (h, h - k),
                 (h - k, h), (-h + k, h), (-h, h - k), (-h, -h + k)]
        corners = [rot(x, y) for x, y in local]

        if shadow:
            off = max(3.0, size * 0.09)
            shadow_pts = [(x + off, y + off * 1.25) for x, y in corners]
            self.canvas.create_polygon(
                *[c for pt in shadow_pts for c in pt], fill="#05070e",
                outline="", tags=tag)
        if depth:
            off = max(2.0, size * 0.045)
            side = lerp_color(fill, "#05070d", 0.34)
            side_pts = [(x + off, y + off * 1.15) for x, y in corners]
            self.canvas.create_polygon(
                *[c for pt in side_pts for c in pt], fill=side,
                outline=lerp_color(outline or accent or "#97a3c8",
                                   "#05070d", 0.35),
                width=1, tags=tag)
        self.canvas.create_polygon(
            *[c for pt in corners for c in pt],
            fill=fill, outline=outline or accent or "#97a3c8",
            width=width, tags=tag)
        if sheen:
            glare = [rot(-h * 0.66, -h * 0.62), rot(h * 0.10, -h * 0.74),
                     rot(h * 0.02, -h * 0.52), rot(-h * 0.58, -h * 0.40)]
            self.canvas.create_polygon(
                *[c for pt in glare for c in pt], fill="#ffffff",
                outline="", stipple="gray25", tags=tag)

        grid = h * 0.52
        pips = {
            1: [(0, 0)],
            2: [(-1, -1), (1, 1)],
            3: [(-1, -1), (0, 0), (1, 1)],
            4: [(-1, -1), (1, -1), (-1, 1), (1, 1)],
            5: [(-1, -1), (1, -1), (0, 0), (-1, 1), (1, 1)],
            6: [(-1, -1), (1, -1), (-1, 0), (1, 0), (-1, 1), (1, 1)],
        }
        radius = max(2.5, size * 0.075)
        for gx, gy in pips.get(face, []):
            px, py = rot(gx * grid, gy * grid)
            self.canvas.create_oval(px - radius, py - radius, px + radius, py + radius,
                                    fill=pip, outline="", tags=tag)

    def _draw_idle_scene(self):
        was_idle = self._idle_job is not None
        self._stop_idle()
        self.canvas.delete("scene")
        self._draw_background()
        width = self.canvas.winfo_width()
        height = self.canvas.winfo_height()
        if width < 50 or height < 50:
            width, height = 760, 300
        if not was_idle:
            # Keep the same face and bob phase while the window is resized;
            # only a genuinely fresh start gets a new die.
            self._idle_face = random.randint(1, 6)
            self._idle_start = time.perf_counter()
        self._idle_step()
        self._start_ambient()

    def _idle_step(self):
        """A gentle bobbing die keeps the start screen alive."""
        try:
            if self._scene_active or self._has_result:
                self._idle_job = None
                return
            c = self.canvas
            c.delete("idle")
            width = max(50, c.winfo_width())
            height = max(50, c.winfo_height())
            if width < 50 or height < 50:
                width, height = 760, 300
            t = time.perf_counter() - self._idle_start
            bob = math.sin(t * 1.55) * 5.0
            tilt = -8.0 + math.sin(t * 1.05) * 3.2
            self._draw_die(width / 2, height / 2 - 6 + bob, 120, tilt,
                           self._idle_face, tag="idle",
                           squash=1.0 + 0.012 * math.sin(t * 1.55))
            c.create_text(width / 2, height - 26,
                          text="Press ROLL to test your luck",
                          fill=MUTED, font=("Segoe UI", 10), tags="idle")
            self._idle_job = self.root.after(33, self._idle_step)
        except tk.TclError:
            self._idle_job = None

    def _stop_idle(self):
        if self._idle_job is not None:
            try:
                self.root.after_cancel(self._idle_job)
            except Exception:
                pass
            self._idle_job = None
        try:
            self.canvas.delete("idle")
        except tk.TclError:
            pass

    def _start_scene(self, result, results=None):
        self._stop_idle()
        self._stop_particles()
        self._stop_color_anim()
        self._hide_star()
        self._cancel_name_build()
        self._reset_text_offset()
        if self._scene_job is not None:
            try:
                self.root.after_cancel(self._scene_job)
            except Exception:
                pass
            self._scene_job = None
        self._hide_result_items()
        self.canvas.delete("scene")
        self.canvas.delete("boom")
        self._draw_background()
        self.roll_btn.configure(state="disabled", text="🎲  ROLLING…")
        self._scene_active = True
        if results is None:
            results = [result]
        count = len(results)
        kind = ("jackpot" if result.get("jackpot")
                else "crit" if result.get("crit") else "normal")
        if kind == "jackpot":
            duration = 4.6 + min(0.5, 0.03 * result["tier"])
        elif kind == "crit":
            duration = 3.35 + min(0.4, 0.03 * result["tier"])
        else:
            duration = 1.35 + 0.07 * result["tier"]
            if count > 1:
                duration += min(0.45, 0.02 * count)
        best_index = max(range(count),
                         key=lambda i: (results[i]["val"],
                                        bool(results[i].get("jackpot")),
                                        results[i]["crit"]))
        special = kind != "normal"
        self._scene_data = {
            "start": time.perf_counter(),
            "duration": duration,
            "result": result,
            "results": results,
            "faces": [random.randint(1, 6) for _ in results],
            "best_index": best_index,
            "kind": kind,
            "special": special,
            "labels": [fmt_number(r["val"])
                       + ("🎰" if r.get("jackpot") else "✦" if r["crit"] else "")
                       for r in results],
            "colors": [self._display_color(TIERS[r["tier"]]) for r in results],
            "best_text": f"BEST  1 in {fmt_number(result['val'])}",
            "best_color": self._display_color(TIERS[result["tier"]]),
            "label_items": {},
            "label_settled": set(),
            "fx_flags": set(),
            "embers": [{"x": random.uniform(-1.0, 1.0),
                        "phase": random.random(),
                        "speed": random.uniform(0.55, 1.6),
                        "size": random.uniform(1.5, 4.6)}
                       for _ in range(54)],
            "sparks": [{"ang": random.uniform(0.0, math.tau),
                        "speed": random.uniform(0.25, 1.25),
                        "size": random.uniform(1.5, 5.0),
                        "phase": random.random()}
                       for _ in range(46)],
            "cracks": [{"ang": random.uniform(0.0, math.tau),
                        "length": random.uniform(0.35, 1.0),
                        "bend": random.uniform(-0.22, 0.22)}
                       for _ in range(9)],
        }
        self._scene_step()

    def _scene_freeze(self, seconds):
        """Briefly hold the whole cinematic for impact weight."""
        data = self._scene_data
        if data is None or data.get("freeze") is not None:
            return
        now = time.perf_counter()
        data["freeze"] = {
            "until": now + seconds,
            "at": now - data["start"] - data.get("time_shift", 0.0),
            "duration": seconds,
        }

    def _scene_step(self):
        data = self._scene_data
        if data is None:
            return
        try:
            now = time.perf_counter()
            shift = data.get("time_shift", 0.0)
            freeze = data.get("freeze")
            if freeze is not None:
                if now < freeze["until"]:
                    elapsed = freeze["at"]
                else:
                    data["time_shift"] = shift + freeze["duration"]
                    data["freeze"] = None
                    elapsed = now - data["start"] - data["time_shift"]
            else:
                elapsed = now - data["start"] - shift
            t = elapsed / data["duration"]
            if t >= 1.0:
                self._finish_scene()
                return
            self._render_scene(t)
            results = data.get("results", [])
            # Multi Roll scenes draw many dice, so ~33fps keeps them smooth
            # without hammering Tk's canvas 60 times a second. The cinematic
            # scenes are heavier still, so they get a steady ~42fps.
            if data.get("special"):
                delay = 22
            elif len(results) > 1:
                delay = 30
            else:
                delay = 16
            self._scene_job = self.root.after(delay, self._scene_step)
        except tk.TclError:
            return

    def _render_scene(self, t):
        data = self._scene_data
        width = max(50, self.canvas.winfo_width())
        height = max(50, self.canvas.winfo_height())
        if data is not None and data.get("special"):
            self.canvas.delete("scene")
            self._render_special_scene(t, width, height, data)
            return
        if data is not None and len(data.get("results", [])) > 1:
            # Labels are cached as static canvas items; only the moving dice
            # and header need to be rebuilt each frame.
            self.canvas.delete("scene_die")
            self.canvas.delete("scene_top")
        else:
            self.canvas.delete("scene")
        if data is not None and len(data.get("results", [])) > 1:
            self._render_multi_scene(t, width, height, data)
            return
        cx, cy = width / 2, height / 2
        accent = (self._display_color(TIERS[data["result"]["tier"]])
                  if data is not None else None)
        tumble_end, zoom_end = 0.55, 0.8

        if t < tumble_end:
            p = t / tumble_end
            x = 90 + (cx - 90) * ease_out_cubic(p)
            bounce = abs(math.sin(p * math.pi * 2.4)) * (70 * (1 - p * 0.35))
            y = cy + 40 - bounce
            # Motion streaks behind the tumbling die.
            streak_fade = 1.0 - p
            for i in range(6):
                sy = y - 34 + i * 13
                ln = (26 + 18 * (i % 3)) * (0.35 + streak_fade)
                self.canvas.create_line(
                    x - 42 - ln, sy, x - 42, sy,
                    fill=accent or "#97a3c8", width=2,
                    stipple="gray50", tags="scene")
            squash = 1.0 + 0.10 * math.sin(p * math.pi * 7.0)
            self._draw_die(x, y, 110, p * 540, random.randint(1, 6),
                           accent=accent, squash=squash)
            self.canvas.create_text(width / 2, height - 24, text="ROLLING…",
                                    fill=MUTED, font=("Segoe UI", 10, "bold"), tags="scene")
        elif t < zoom_end:
            p = (t - tumble_end) / (zoom_end - tumble_end)
            e = ease_in_cubic(p)
            size = 110 + 290 * e
            # Radial speed lines rush outward as the die grows.
            for i in range(12):
                ang = i * math.tau / 12 + t * 2.4
                inner = size * 0.58
                outer = inner + (30 + 120 * e) * (0.6 + (i % 3) * 0.2)
                self.canvas.create_line(
                    cx + math.cos(ang) * inner, cy + math.sin(ang) * inner,
                    cx + math.cos(ang) * outer, cy + math.sin(ang) * outer,
                    fill="#ffffff", width=2 if i % 2 else 1,
                    stipple="gray50", tags="scene")
            self._draw_die(cx, cy, size, (1 - e) * 180,
                           random.randint(1, 6), accent=accent, shadow=False)
        else:
            p = (t - zoom_end) / (1 - zoom_end)
            if p < 0.28:
                # A colored shockwave announces the reveal before the whiteout.
                rr = 60 + 320 * ease_out_cubic(p / 0.28)
                self.canvas.create_oval(
                    cx - rr, cy - rr * 0.72, cx + rr, cy + rr * 0.72,
                    outline=accent or "#ffffff", width=3,
                    stipple="gray50", tags="scene")
            if p < 0.42:
                self.canvas.create_rectangle(0, 0, width, height, fill="white",
                                             outline="", tags="scene")
            elif p < 0.62:
                self.canvas.create_rectangle(0, 0, width, height, fill="white",
                                             outline="", stipple="gray50",
                                             tags="scene")
            else:
                stipple = "gray50" if p < 0.82 else "gray25"
                self.canvas.create_rectangle(0, 0, width, height, fill="white",
                                             outline="", stipple=stipple, tags="scene")

    def _render_multi_scene(self, t, width, height, data):
        results = data["results"]
        count = len(results)
        rows = 1 if count <= 10 else 2
        cols = math.ceil(count / rows)
        cell_w = (width - 60) / cols
        cell_h = (height - 74) / rows
        size = min(82.0, cell_w - 10.0, cell_h - 38.0)
        size = max(24.0, size)
        total_w = cols * cell_w
        total_h = rows * cell_h
        x0 = width / 2 - total_w / 2 + cell_w / 2
        y0 = height / 2 - total_h / 2 + cell_h / 2 - 6
        stagger = min(0.013, 0.18 / max(1, count))
        entry = 0.46
        flash_start = 0.83
        best_index = data.get("best_index", 0)
        labels = data.get("labels") or [
            fmt_number(r["val"]) + ("✦" if r["crit"] else "") for r in results
        ]
        colors = data.get("colors") or [
            self._display_color(TIERS[r["tier"]]) for r in results
        ]
        label_items = data.setdefault("label_items", {})
        label_settled = data.setdefault("label_settled", set())
        if (data.get("layout_width") != width
                or data.get("layout_height") != height):
            for item in label_items.values():
                self.canvas.delete(item)
            label_items.clear()
            label_settled.clear()
            data["layout_width"] = width
            data["layout_height"] = height

        if t >= flash_start:
            p = (t - flash_start) / (1.0 - flash_start)
            if p < 0.5:
                self.canvas.create_rectangle(
                    0, 0, width, height, fill="white", outline="",
                    tags=("scene", "scene_top"))
            else:
                stipple = "gray50" if p < 0.8 else "gray25"
                self.canvas.create_rectangle(
                    0, 0, width, height, fill="white", outline="",
                    stipple=stipple, tags=("scene", "scene_top"))
            return

        if t < 0.64:
            self.canvas.create_text(
                width / 2, 18, text=f"MULTI ROLL ×{count}",
                fill=MUTED, font=("Segoe UI", 9, "bold"),
                tags=("scene", "scene_top"))
        else:
            best_text = data.get("best_text")
            if best_text is None:
                best_text = f"BEST  1 in {fmt_number(results[best_index]['val'])}"
            self.canvas.create_text(
                width / 2, 18, text=best_text,
                fill=data.get("best_color",
                             self._display_color(TIERS[results[best_index]["tier"]])),
                font=("Segoe UI", 9, "bold"), tags=("scene", "scene_top"))

        for i, r in enumerate(results):
            col = i % cols
            row = i // cols
            tx = x0 + col * cell_w
            ty = y0 + row * cell_h
            start = i * stagger
            if t < start:
                continue
            p = min(1.0, (t - start) / entry)
            e = ease_out_cubic(p)
            accent = colors[i]
            jackpot = bool(r.get("jackpot"))
            crit = bool(r.get("crit"))
            special = jackpot or crit
            if jackpot:
                # Jackpot dice cycle through the spectrum like the cinematic
                # rainbow die, so a lucky extra roll is readable at a glance.
                die_accent = "#ffffff"
                die_kwargs = {
                    "fill": hsv_hex((t * 1.1 + i * 0.17) % 1.0, 0.72, 1.0),
                    "pip": "#ffffff", "outline": "#ffffff", "width": 3,
                }
            elif crit:
                # Crit dice use the same gold body as the Golden Crit scene.
                die_accent = "#fff2ad"
                die_kwargs = {
                    "fill": "#ffd35e", "pip": "#6b3b00",
                    "outline": "#fff6c7", "width": 3,
                }
            else:
                die_accent = accent
                die_kwargs = {}
            if p < 1.0:
                y = ty - 180 * (1.0 - e)
                angle = (1.0 - e) * 720 + i * 23
                face = (data["faces"][i] + int(e * 17)) % 6 + 1
                drop_size = size * (0.55 + 0.45 * e)
                self._draw_die(tx, y, drop_size, angle, face,
                               tag=("scene", "scene_die"),
                               accent=die_accent, shadow=count <= 12,
                               **die_kwargs)
                continue

            land = t - (start + entry)
            bounce = 0.0
            squash = 1.0
            if 0.0 <= land < 0.14:
                phase = land / 0.14 * math.pi
                bounce = math.sin(phase) * size * 0.10
                squash = 1.0 + 0.10 * math.cos(phase)
            y = ty - bounce
            if special:
                glow = size * (0.72 + 0.035 * math.sin(t * 28 + i))
                self.canvas.create_oval(
                    tx - glow, y - glow, tx + glow, y + glow,
                    outline=("#ffffff" if jackpot else "#ffe89a"),
                    width=2, dash=(4, 5), tags=("scene", "scene_die"))
            if i == best_index and t >= 0.64:
                pulse = 1.0 + 0.035 * math.sin(t * 34 + i)
                rr = size * 0.68 * pulse
                self.canvas.create_oval(
                    tx - rr, y - rr, tx + rr, y + rr,
                    outline=die_accent, width=2, dash=(4, 4),
                    tags=("scene", "scene_die"))
                for s in range(6):
                    ang = t * 2.6 + s * math.tau / 6
                    sx = tx + math.cos(ang) * rr * 1.05
                    sy = y + math.sin(ang) * rr * 0.72
                    g = max(1.4, size * 0.035)
                    pts = star_points(sx, sy, g * 2.0, g * 0.55,
                                      ang, points=4)
                    self.canvas.create_polygon(
                        *[v for pt in pts for v in pt],
                        fill="#ffffff", outline="",
                        tags=("scene", "scene_die"))
            self._draw_die(tx, y, size, 0, data["faces"][i],
                           tag=("scene", "scene_die"), accent=die_accent,
                           shadow=count <= 12, squash=squash,
                           depth=count <= 20, sheen=count <= 10,
                           **die_kwargs)

            label_color = ("#ffffff" if jackpot else
                           "#ffe89a" if crit else accent)
            item = label_items.get(i)
            if item is None:
                label_size = max(7, min(11, int(size * 0.16)))
                item = self.canvas.create_text(
                    tx, ty + size / 2 + 33,
                    text=labels[i], fill=label_color,
                    font=("Segoe UI", label_size, "bold"),
                    tags=("scene", "scene_label"))
                label_items[i] = item
            elif special:
                self.canvas.itemconfigure(item, fill=label_color)
            if i not in label_settled:
                label_p = min(1.0, land / 0.16) if land > 0 else 0.0
                lift = 20 * (1.0 - ease_out_cubic(label_p))
                self.canvas.coords(item, tx, ty + size / 2 + 13 + lift)
                if label_p >= 1.0:
                    label_settled.add(i)

    # ------------------------------------------------------- cinematic scenes
    def _paint_sky(self, width, height, top, bottom, bands=28):
        for i in range(bands):
            f = i / max(1, bands - 1)
            y0 = int(height * i / bands)
            y1 = int(height * (i + 1) / bands) + 1
            self.canvas.create_rectangle(
                0, y0, width, y1, fill=lerp_color(top, bottom, f),
                outline="", tags="scene")

    def _glow_text(self, x, y, text, color, font, glow="#000000"):
        for dx, dy in ((-3, 0), (3, 0), (0, -3), (0, 3),
                       (-2, -2), (2, 2), (-2, 2), (2, -2)):
            self.canvas.create_text(
                x + dx, y + dy, text=text, fill=glow, font=font, tags="scene")
        self.canvas.create_text(
            x, y, text=text, fill=color, font=font, tags="scene")

    def _cinematic_shake(self, t, start, end, amp):
        if t < start or t > end:
            return 0.0, 0.0
        p = clamp01((t - start) / max(1e-6, end - start))
        decay = (1.0 - p) ** 2
        return (math.sin(t * 173.0) * amp * decay,
                math.cos(t * 127.0) * amp * decay * 0.7)

    def _render_special_scene(self, t, width, height, data):
        if data.get("kind") == "jackpot":
            self._render_jackpot_scene(t, width, height, data)
        else:
            self._render_crit_scene(t, width, height, data)

    def _render_crit_scene(self, t, width, height, data):
        cx = width / 2.0
        ground = height * 0.73
        shake_x, shake_y = self._cinematic_shake(t, 0.30, 0.58, 13.0)
        flags = data.setdefault("fx_flags", set())
        self._paint_sky(width, height, "#02050f", "#0d3b58", bands=32)

        # Storm moon with a soft halo and drifting cloud wisps.
        moon_x, moon_y = width * 0.80, height * 0.16
        for r, col, stipple in ((86, "#0d2b3f", "gray12"),
                                (66, "#16506e", "gray25"),
                                (50, "#8fd8ff", "gray50"),
                                (34, "#d6f4ff", "gray50")):
            self.canvas.create_oval(
                moon_x - r, moon_y - r, moon_x + r, moon_y + r,
                fill=col, outline="", stipple=stipple, tags="scene")
        for i in range(3):
            cw = width * (0.30 + 0.05 * i)
            cxp = ((width * (0.18 + 0.26 * i) + t * width * 0.045
                    * (1 if i % 2 else -1)) % (width + cw)) - cw * 0.5
            cy = height * (0.09 + 0.055 * i)
            self.canvas.create_oval(
                cxp - cw * 0.5, cy - 12, cxp + cw * 0.5, cy + 12,
                fill="#081a2c", outline="", stipple="gray25", tags="scene")

        # Lightning forks at two scripted beats.
        bolts = data.setdefault("bolts", [
            {"x": 0.17, "seed": 0.0, "at": 0.09},
            {"x": 0.70, "seed": 1.7, "at": 0.22},
        ])
        for bolt in bolts:
            if abs(t - bolt["at"]) > 0.035:
                continue
            pts = []
            bx = bolt["x"] * width
            for i in range(8):
                yy = height * (0.02 + i * 0.052)
                xx = bx + math.sin(i * 2.4 + bolt["seed"] + t * 70) * width * 0.022
                pts.extend((xx, yy))
            self.canvas.create_line(*pts, fill="#7fd8ff", width=6,
                                    stipple="gray50", tags="scene")
            self.canvas.create_line(*pts, fill="#ffffff", width=2,
                                    tags="scene")

        # Slanted rain, wrapping across the sky.
        for i in range(44):
            rx = (i * 61 + t * 300) % (width + 60) - 30
            ry = (i * 89 + t * 610) % max(1, height * 0.58)
            col = ("#1d4b66", "#2d6280", "#3a7d9e")[i % 3]
            self.canvas.create_line(rx, ry, rx - 7, ry + 20,
                                    fill=col, width=1, tags="scene")

        # Layered ocean with a rolling horizon.
        self.canvas.create_rectangle(
            0, ground - 18, width, height, fill="#04101f", outline="",
            tags="scene")
        ocean_h = height - ground + 18
        for band in range(3):
            y0 = ground - 18 + ocean_h * band / 3.0
            col = ("#0a2a44", "#071d33", "#04101f")[band]
            self.canvas.create_rectangle(
                0, y0, width, y0 + ocean_h / 3.0 + 1,
                fill=col, outline="", stipple="gray12", tags="scene")
        for phase, col, wd in ((0.0, "#1a5a7a", 2), (1.9, "#123f5a", 1)):
            horizon = []
            for i in range(41):
                hx = width * i / 40.0
                hy = ground - 16 + math.sin(i * 0.55 + t * 8.0 + phase) * 4
                horizon.append((hx, hy))
            self.canvas.create_line(
                *[v for pt in horizon for v in pt], fill=col, width=wd,
                smooth=True, tags="scene")

        # The hero die waits on a dark rock.
        self.canvas.create_oval(
            cx - 68, ground - 24, cx + 68, ground + 18,
            fill="#03101c", outline="#123a52", width=1, tags="scene")
        die_y = ground - 66 + math.sin(t * 7.0) * 4
        submerged = 0.30 <= t <= 0.50 and (
            width * (0.10 + 0.90 * ease_in_cubic(clamp01((t - 0.30) / 0.20)))
            > cx - 20)
        if t < 0.50 and not submerged:
            self._draw_die(cx, die_y, 104, -6 + math.sin(t * 6) * 5,
                           data["faces"][0], accent="#7fd8ff")

        # Build / crash wave, with a dark underlay for depth and a curling lip.
        if t < 0.58:
            if t < 0.30:
                build = clamp01(t / 0.30)
                front = width * (0.06 + 0.17 * ease_in_out_cubic(build))
                wave_h = height * (0.10 + 0.24 * build)
            else:
                crash = clamp01((t - 0.30) / 0.24)
                front = width * (0.23 + 0.96 * ease_in_cubic(crash))
                wave_h = height * (0.34 + 0.10 * math.sin(math.pi * crash))
            top = ground - wave_h

            def crest_point(p):
                return (front * p,
                        top - math.sin(p * math.pi) * wave_h * 0.22
                        + math.sin(p * math.pi * 3.0 + t * 22.0)
                        * height * 0.018)

            body = [(0, height), (0, top)]
            for i in range(29):
                body.append(crest_point(i / 28.0))
            body.append((front, height))
            shadow_body = [(x - 7 + shake_x, y - 9 + shake_y) for x, y in body]
            self.canvas.create_polygon(
                *[v for pt in shadow_body for v in pt], fill="#06293f",
                outline="", tags="scene")
            self.canvas.create_polygon(
                *[v + o for pt in body for v, o in zip(pt, (shake_x, shake_y))],
                fill="#0c4f7a", outline="", tags="scene")
            # Inner foam streaks inside the wall of water.
            for k in range(7):
                p = (k / 7.0 + t * 0.22) % 1.0
                fx, fy = crest_point(p)
                self.canvas.create_line(
                    fx, fy + 16, fx + 20, fy + 16 + (k % 3) * 7,
                    fill="#1d6a92", width=2, tags="scene")
            # White crest.
            crest = [crest_point(i / 28.0) for i in range(29)]
            crest = [(x + shake_x, y + shake_y) for x, y in crest]
            if len(crest) > 1:
                self.canvas.create_line(
                    *[v for pt in crest for v in pt], fill="#d9f8ff",
                    width=6, smooth=True, tags="scene")
                self.canvas.create_line(
                    *[v for pt in crest for v in pt], fill="#ffffff",
                    width=2, smooth=True, tags="scene")
            # Curling lip at the leading edge.
            if front > width * 0.20:
                self.canvas.create_arc(
                    front - 96 + shake_x, top - 34 + shake_y,
                    front + 16 + shake_x, top + 74 + shake_y,
                    start=188, extent=150, style="arc",
                    outline="#d9f8ff", width=4, tags="scene")
                self.canvas.create_arc(
                    front - 84 + shake_x, top - 24 + shake_y,
                    front + 4 + shake_x, top + 60 + shake_y,
                    start=192, extent=140, style="arc",
                    outline="#ffffff", width=2, tags="scene")
            # Foam beads along the crest.
            for i in range(30):
                p = (i / 30.0 + t * 0.45) % 1.0
                fx, fy = crest_point(p)
                r = 2.0 + (i % 4)
                self.canvas.create_oval(
                    fx - r + shake_x, fy - r + shake_y,
                    fx + r + shake_x, fy + r + shake_y,
                    fill="#bff3ff", outline="", tags="scene")

        if t >= 0.30 and "wave" not in flags:
            flags.add("wave")
            self._play_sfx("big")

        # The wave smashes the die: a fan of splash droplets.
        if 0.31 <= t <= 0.46:
            sp = clamp01((t - 0.31) / 0.15)
            for i in range(16):
                ang = -math.pi * 0.92 + i * math.pi * 0.84 / 15
                dist = (18 + 105 * sp) * (0.55 + ((i * 7) % 5) / 7.0)
                dx = cx + math.cos(ang) * dist
                dy = (ground - 48 + math.sin(ang) * dist * 0.85
                      + 55 * sp * sp)
                r = max(1.2, 5.5 * (1.0 - sp))
                self.canvas.create_oval(
                    dx - r, dy - r, dx + r, dy + r,
                    fill="#bff3ff", outline="", tags="scene")
            if "splash" not in flags:
                flags.add("splash")
                self.canvas.create_oval(
                    cx - 40, ground - 82, cx + 40, ground - 14,
                    fill="#ffffff", outline="", stipple="gray50",
                    tags="scene")

        # The wave tosses the die away with a water trail.
        if 0.50 <= t < 0.64:
            p = clamp01((t - 0.50) / 0.14)
            tx = cx + width * 0.30 * ease_in_cubic(p)
            ty = ground - 84 - height * 0.19 * math.sin(p * math.pi)
            for k in range(3):
                gx = cx + width * 0.30 * ease_in_cubic(max(0.0, p - 0.05 * k))
                gy = ground - 84 - height * 0.19 * math.sin(
                    max(0.0, p - 0.05 * k) * math.pi)
                self.canvas.create_oval(
                    gx - 24 + k * 6, gy - 24 + k * 6,
                    gx + 24 - k * 6, gy + 24 - k * 6,
                    outline="#7fd8ff", width=2, stipple="gray50",
                    tags="scene")
            self._draw_die(tx, ty, 92, p * 760, data["faces"][0],
                           accent="#7fd8ff")

        # Golden die descends through a pillar of light.
        if t >= 0.60:
            gp = clamp01((t - 0.60) / 0.24)
            target_y = ground - 78
            gy = -90 + (target_y + 90) * ease_in_cubic(gp)
            beam_w = 46 + 34 * gp
            beam = [(cx - beam_w, 0), (cx + beam_w, 0),
                    (cx + beam_w * 0.34, gy), (cx - beam_w * 0.34, gy)]
            self.canvas.create_polygon(
                *[v for pt in beam for v in pt], fill="#ffd35e",
                outline="", stipple="gray12", tags="scene")
            self.canvas.create_polygon(
                *[v for pt in beam for v in pt], fill="#fff4c2",
                outline="", stipple="gray25", tags="scene")
            # Shimmering bands slide down the beam.
            for k in range(5):
                by = ((t * 1.6 + k / 5.0) % 1.0) * max(1, gy)
                self.canvas.create_line(
                    cx - beam_w * 0.30, by, cx + beam_w * 0.30, by,
                    fill="#fff6c7", width=2, stipple="gray50", tags="scene")
            # Rotating god rays around the landing point.
            if gp > 0.25:
                ray_alpha = clamp01((gp - 0.25) / 0.35)
                for i in range(12):
                    ang = t * 0.65 + i * math.tau / 12
                    reach = (92 + 44 * math.sin(t * 2.6 + i)) * ray_alpha
                    spread = 0.035
                    p1 = (cx + math.cos(ang - spread) * 24,
                          target_y + math.sin(ang - spread) * 24)
                    p2 = (cx + math.cos(ang + spread) * 24,
                          target_y + math.sin(ang + spread) * 24)
                    tip = (cx + math.cos(ang) * reach,
                           target_y + math.sin(ang) * reach)
                    self.canvas.create_polygon(
                        tip[0], tip[1], p1[0], p1[1], p2[0], p2[1],
                        fill="#ffd35e", outline="", stipple="gray25",
                        tags="scene")
            self._draw_die(
                cx, gy, 58 + 46 * gp, (1.0 - gp) * 620,
                data["faces"][0], accent="#fff2ad", fill="#ffd35e",
                pip="#6b3b00", outline="#fff6c7", width=3)
            if gp >= 1.0:
                if "goldland" not in flags:
                    flags.add("goldland")
                    self._scene_freeze(0.07)
                pulse = 1.0 + 0.05 * math.sin(t * 42.0)
                for ring in range(3):
                    rr = (58 + 30 * ring) * pulse
                    self.canvas.create_oval(
                        cx - rr, target_y - rr, cx + rr, target_y + rr,
                        outline=("#ffe89a", "#ffb52e", "#a86a00")[ring],
                        width=3 - ring, tags="scene")
                # Landing shockwave rolling across the water.
                lp = clamp01((t - 0.84) / 0.22)
                if lp < 1.0:
                    for ring in range(3):
                        rr = (40 + 165 * ease_out_cubic(lp)) * (1 + ring * 0.32)
                        self.canvas.create_oval(
                            cx - rr, target_y - rr * 0.42,
                            cx + rr, target_y + rr * 0.42,
                            outline=("#fff6c7", "#ffd35e", "#c98a10")[ring],
                            width=max(1, 4 - ring), stipple="gray50",
                            tags="scene")
                # Rising golden motes.
                for s in data.get("sparks", []):
                    p = (t * 1.9 + s["phase"]) % 1.0
                    rad = (18 + 130 * p) * s["speed"]
                    sx = cx + math.cos(s["ang"]) * rad
                    sy = target_y + math.sin(s["ang"]) * rad * 0.7 - p * 26
                    r = max(1.0, s["size"] * (1.0 - p))
                    self.canvas.create_oval(
                        sx - r, sy - r, sx + r, sy + r,
                        fill="#ffe89a", outline="", tags="scene")

        if t >= 0.62 and "gold" not in flags:
            flags.add("gold")
            self._play_sfx("star")

        # Headline with a soft fade-in and a pulsing golden title.
        if t < 0.56:
            p = clamp01((t - 0.14) / 0.14)
            if p > 0:
                self._glow_text(
                    width / 2, height * 0.12, "TSUNAMI!",
                    lerp_color("#06314a", "#d9f8ff", p),
                    ("Segoe UI", 20, "bold"), "#06314a")
        else:
            p = clamp01((t - 0.56) / 0.10)
            size = 20 + int(round(2.0 * abs(math.sin(t * 22.0))))
            self._glow_text(
                width / 2, height * 0.12, "GOLDEN CRIT!",
                lerp_color("#6b3b00", "#ffe89a", p),
                ("Segoe UI", size, "bold"), "#6b3b00")

        if t >= 0.95:
            stipple = "gray50" if t < 0.98 else "gray25"
            self.canvas.create_rectangle(
                0, 0, width, height, fill="#ffffff", outline="",
                stipple=stipple, tags="scene")

    def _render_jackpot_scene(self, t, width, height, data):
        cx = width * 0.61
        ground = height * 0.77
        shake_x, shake_y = self._cinematic_shake(t, 0.62, 0.84, 20.0)
        rumble_x, rumble_y = self._cinematic_shake(t, 0.05, 0.24, 3.0)
        flags = data.setdefault("fx_flags", set())
        self._paint_sky(width, height, "#0b0209", "#4a130d", bands=32)

        # Ash stars and slow smoke bands.
        for i, s in enumerate(data.get("sparks", [])[:22]):
            sx = (s["phase"] * width + t * 13.0) % max(1, width)
            sy = height * 0.04 + (i * 29) % int(height * 0.40)
            r = 1.0 + (i % 3)
            self.canvas.create_oval(
                sx - r, sy - r, sx + r, sy + r,
                fill="#6d3b46", outline="", tags="scene")
        for i in range(5):
            bw = width * (0.42 + 0.06 * i)
            bx = ((width * (0.05 + 0.20 * i) + t * width * 0.035
                   * (1 if i % 2 else -1)) % (width + bw)) - bw * 0.5
            by = height * (0.10 + 0.07 * i)
            self.canvas.create_oval(
                bx - bw * 0.5, by - 18, bx + bw * 0.5, by + 18,
                fill="#2a0d16", outline="", stipple="gray12", tags="scene")

        # Volcano silhouette with a hot rim and lava veins.
        vx = width * 0.27 + rumble_x
        peak = height * 0.31 + rumble_y
        cone = [(vx - width * 0.27, ground),
                (vx - width * 0.11, peak + 52),
                (vx - 34, peak), (vx + 34, peak),
                (vx + width * 0.21, ground)]
        self.canvas.create_polygon(
            *[v for pt in cone for v in pt],
            fill="#5a1a12", outline="", stipple="gray25", tags="scene")
        self.canvas.create_polygon(
            *[v for pt in cone for v in pt],
            fill="#1c0a12", outline="#3d1820", width=2, tags="scene")
        self.canvas.create_polygon(
            vx - width * 0.10, ground,
            vx - width * 0.04, peak + 76,
            vx + 8, peak + 40, vx + width * 0.06, ground,
            fill="#3d1118", outline="", tags="scene")
        crater_y = peak + 8
        glow_r = 30 + 12 * math.sin(t * 18.0)
        for r, stipple in ((glow_r * 2.4, "gray12"),
                           (glow_r * 1.5, "gray25"),
                           (glow_r, "gray50")):
            self.canvas.create_oval(
                vx - r, crater_y - r, vx + r, crater_y + r,
                fill="#ff6a2a", outline="", stipple=stipple, tags="scene")
        for i in range(5):
            lx = vx - 26 + i * 15
            lava = [(lx, crater_y + 10),
                    (lx + math.sin(t * 5 + i) * 9, peak + 100),
                    (lx + math.sin(t * 4 + i) * 16, ground - 20)]
            self.canvas.create_line(
                *[v for pt in lava for v in pt], fill="#ff7a30",
                width=6, stipple="gray50", smooth=True, tags="scene")
            self.canvas.create_line(
                *[v for pt in lava for v in pt], fill="#ffd166",
                width=2, smooth=True, tags="scene")

        # Smoke plume rising from the crater.
        for i in range(10):
            sp = (t * 0.35 + i / 10.0) % 1.0
            sx = vx + math.sin(sp * 5 + i) * 26 * sp
            sy = crater_y - sp * height * 0.34
            r = 16 + 34 * sp
            self.canvas.create_oval(
                sx - r, sy - r * 0.7, sx + r, sy + r * 0.7,
                fill="#2a1018", outline="",
                stipple="gray12" if sp > 0.4 else "gray25", tags="scene")

        # Embers rise from the crater.
        for e in data.get("embers", []):
            p = (t * e["speed"] + e["phase"]) % 1.0
            ex = vx + e["x"] * 72 * (0.4 + p) + math.sin(t * 3 + e["phase"] * 9) * 12
            ey = crater_y - p * height * 0.46
            r = max(1.0, e["size"] * (1.0 - p * 0.7))
            color = lerp_color("#ffd166", "#c02312", p)
            self.canvas.create_oval(
                ex - r, ey - r, ex + r, ey + r,
                fill=color, outline="", tags="scene")

        # Foreshadowing cracks creep out from under the hero die.
        if t < 0.64:
            gp = clamp01((t - 0.08) / 0.30)
            if gp > 0:
                for i in range(5):
                    ang = math.pi * (0.15 + 0.17 * i)
                    length = 20 + 46 * gp
                    x1 = cx + math.cos(ang) * 12
                    y1 = ground - 8
                    x2 = cx + math.cos(ang) * length
                    y2 = ground - 8 + math.sin(ang) * length * 0.30
                    self.canvas.create_line(
                        x1, y1, x2, y2,
                        fill=lerp_color("#2a0a0a", "#ff6a2a", gp),
                        width=2, tags="scene")

        # Ground and crater shadow.
        self.canvas.create_rectangle(
            0, ground, width, height, fill="#180a0d", outline="", tags="scene")
        self.canvas.create_oval(
            cx - 132, ground - 24, cx + 132, ground + 48,
            fill="#0d0508", outline="", tags="scene")

        # Eruption: fire column, shock rings and lava bombs.
        if 0.24 <= t < 0.52:
            ep = clamp01((t - 0.24) / 0.18)
            col_h = height * (0.10 + 0.30 * ease_out_cubic(ep))
            col_w = 26 + 44 * ease_out_cubic(ep)
            for wd, col, stipple in ((1.6, "#7a1f0c", "gray25"),
                                     (1.0, "#ff6a2a", "gray25"),
                                     (0.45, "#ffe89a", "")):
                pts = [(vx - col_w * wd, crater_y),
                       (vx - col_w * wd * 0.55, crater_y - col_h * 0.55),
                       (vx - col_w * wd * 0.22, crater_y - col_h),
                       (vx + col_w * wd * 0.22, crater_y - col_h),
                       (vx + col_w * wd * 0.55, crater_y - col_h * 0.55),
                       (vx + col_w * wd, crater_y)]
                self.canvas.create_polygon(
                    *[v for pt in pts for v in pt], fill=col,
                    outline="", stipple=stipple, tags="scene")
            for ring in range(3):
                rr = (30 + 210 * ease_out_cubic(ep)) * (1 + ring * 0.30)
                self.canvas.create_oval(
                    vx - rr, crater_y - rr * 0.62,
                    vx + rr, crater_y + rr * 0.62,
                    outline=("#ffe89a", "#ff7a30", "#8c1b06")[ring],
                    width=max(1, 4 - ring), stipple="gray50", tags="scene")
            if ep < 0.55:
                self.canvas.create_rectangle(
                    0, 0, width, height, fill="#fff3c4", outline="",
                    stipple="gray50" if ep < 0.25 else "gray25", tags="scene")
            # Lava bombs on ballistic arcs.
            for i in range(12):
                ang = -math.pi * 0.80 + i * math.pi * 0.60 / 11
                speed = 150 + (i * 37) % 150
                bp = (t - 0.24) * 1.6
                bx = vx + math.cos(ang) * speed * bp * 0.9
                by = (crater_y + math.sin(ang) * speed * bp
                      + 210 * bp * bp)
                if by < ground + 30:
                    r = max(1.5, 6.0 - bp * 3.0)
                    self.canvas.create_line(
                        bx - math.cos(ang) * 14, by - math.sin(ang) * 14,
                        bx, by, fill="#ff7a30", width=3,
                        stipple="gray50", tags="scene")
                    self.canvas.create_oval(
                        bx - r, by - r, bx + r, by + r,
                        fill="#ffd166", outline="", tags="scene")

        if t >= 0.24 and "erupt" not in flags:
            flags.add("erupt")
            self._play_sfx("big")

        # The hero die and its warning ring.
        die_x = cx
        die_y = ground - 60 + math.sin(t * 6.0) * 3
        if t < 0.66:
            if t >= 0.30:
                wp = 0.5 + 0.5 * math.sin(t * 24.0)
                wr = 78 + 8 * wp
                self.canvas.create_oval(
                    die_x - wr, ground - 26, die_x + wr, ground + 12,
                    outline=lerp_color("#5a1a12", "#ff5a3c", wp), width=2,
                    dash=(5, 5), tags="scene")
            self._draw_die(die_x, die_y, 108, 4, data["faces"][0],
                           accent="#ffb347")

        # Meteor entry, halo and trail.
        if 0.40 <= t < 0.68:
            mp = clamp01((t - 0.40) / 0.24)
            ex = width + 110 + (cx - (width + 110)) * ease_in_cubic(mp)
            ey = -110 + (ground - 52 + 110) * ease_in_cubic(mp)
            for k in range(1, 15):
                pp = clamp01(mp - k * 0.032)
                tx = width + 110 + (cx - (width + 110)) * ease_in_cubic(pp)
                ty = -110 + (ground - 52 + 110) * ease_in_cubic(pp)
                r = max(1.6, 24 - k * 1.7)
                self.canvas.create_oval(
                    tx - r, ty - r, tx + r, ty + r,
                    fill=lerp_color("#fff1a8", "#6d1204", k / 15.0),
                    outline="", tags="scene")
            for i in range(8):
                sp = (mp * 6 + i / 8.0) % 1.0
                tx = width + 110 + (cx - (width + 110)) * ease_in_cubic(sp)
                ty = -110 + (ground - 52 + 110) * ease_in_cubic(sp)
                off = 14 + (i % 3) * 9
                self.canvas.create_oval(
                    tx + math.sin(i * 2.1 + t * 20) * off - 2,
                    ty + math.cos(i * 1.7 + t * 18) * off - 2,
                    tx + math.sin(i * 2.1 + t * 20) * off + 2,
                    ty + math.cos(i * 1.7 + t * 18) * off + 2,
                    fill="#ffd166", outline="", tags="scene")
            for r, stipple in ((58, "gray12"), (40, "gray25"), (26, "gray50")):
                self.canvas.create_oval(
                    ex - r, ey - r, ex + r, ey + r,
                    fill="#ff8a2a", outline="", stipple=stipple, tags="scene")
            self.canvas.create_oval(
                ex - 24, ey - 24, ex + 24, ey + 24,
                fill="#ffd166", outline="#fff6cf", width=2, tags="scene")
            self.canvas.create_oval(
                ex - 12, ey - 12, ex + 12, ey + 12,
                fill="#ffffff", outline="", tags="scene")
            if mp > 0.1 and "meteor" not in flags:
                flags.add("meteor")
                self._play_sfx("star")

        # Impact flash, shockwave, debris and molten cracks.
        if t >= 0.64:
            if "impact" not in flags:
                flags.add("impact")
                self._scene_freeze(0.08)
                self._play_sfx("crit")
            ip = clamp01((t - 0.64) / 0.18)
            if ip < 0.40:
                self.canvas.create_rectangle(
                    0, 0, width, height, fill="#fff3c4", outline="",
                    stipple="gray50" if ip < 0.16 else "gray25", tags="scene")
            for ring in range(3):
                rr = (30 + 260 * ease_out_cubic(ip)) * (1.0 + ring * 0.28)
                self.canvas.create_oval(
                    cx - rr, ground - 24 - rr * 0.42,
                    cx + rr, ground - 24 + rr * 0.42,
                    outline=("#ffe89a", "#ff7a30", "#8c1b06")[ring],
                    width=max(1, 4 - ring), stipple="gray50", tags="scene")
            # Dust cloud.
            for i in range(9):
                ang = -math.pi * 0.85 + i * math.pi * 0.70 / 8
                dist = (24 + 130 * ease_out_cubic(ip)) * (0.6 + (i % 3) * 0.18)
                dx = cx + math.cos(ang) * dist
                dy = ground - 12 + math.sin(ang) * dist * 0.35
                r = max(3.0, (14 + (i % 4) * 5) * (1.0 - ip * 0.4))
                self.canvas.create_oval(
                    dx - r, dy - r * 0.7, dx + r, dy + r * 0.7,
                    fill="#3a1a16", outline="", stipple="gray25",
                    tags="scene")
            # Rock debris with gravity.
            for i in range(14):
                ang = -math.pi * 0.92 + i * math.pi * 0.84 / 13
                speed = 120 + (i * 53) % 160
                bp = max(0.0, t - 0.64) * 1.4
                bx = cx + math.cos(ang) * speed * bp
                by = (ground - 28 + math.sin(ang) * speed * bp
                      + 300 * bp * bp)
                if by < ground + 36:
                    r = max(2.0, 7.0 - bp * 2.4)
                    spin = ang + bp * 5
                    pts = star_points(bx, by, r * 1.6, r * 0.55,
                                      spin, points=3)
                    self.canvas.create_polygon(
                        *[v for pt in pts for v in pt],
                        fill=("#5a2a1a", "#ff7a30", "#2a0d0d")[i % 3],
                        outline="", tags="scene")
            cp = clamp01((t - 0.66) / 0.20)
            for crack in data.get("cracks", []):
                length = 165 * crack["length"] * ease_out_cubic(cp)
                x1 = cx + math.cos(crack["ang"]) * 24
                y1 = ground - 18 + math.sin(crack["ang"]) * 10
                x2 = cx + math.cos(crack["ang"]) * length
                y2 = ground - 18 + math.sin(crack["ang"]) * length * 0.35
                self.canvas.create_line(
                    x1, y1, x2, y2, fill="#7a1f0c", width=7,
                    stipple="gray50", tags="scene")
                self.canvas.create_line(
                    x1, y1, x2, y2, fill=hsv_hex(
                        (crack["ang"] / math.tau + t * 0.9) % 1.0),
                    width=3, tags="scene")

        # Cracked, heat-scarred die driven into the ground.
        if 0.66 <= t < 0.88:
            self._draw_die(die_x, ground - 32, 108, 0, data["faces"][0],
                           accent="#ff5a3c", fill="#f0e6dc", pip="#3a1414")
            cp = clamp01((t - 0.66) / 0.16)
            for crack in data.get("cracks", []):
                length = 54 * crack["length"] * (0.4 + 0.6 * cp)
                x1 = die_x + math.cos(crack["ang"]) * 10
                y1 = ground - 32 + math.sin(crack["ang"]) * 10
                mx = die_x + math.cos(crack["ang"] + crack["bend"]) * length * 0.6
                my = ground - 32 + math.sin(crack["ang"] + crack["bend"]) * length * 0.6
                x2 = die_x + math.cos(crack["ang"]) * length
                y2 = ground - 32 + math.sin(crack["ang"]) * length
                color = hsv_hex((crack["ang"] / math.tau + t * 0.7) % 1.0)
                self.canvas.create_line(
                    x1, y1, mx, my, x2, y2, fill=color, width=4,
                    smooth=True, tags="scene")
                self.canvas.create_line(
                    x1, y1, mx, my, x2, y2, fill="#ffffff", width=1,
                    smooth=True, tags="scene")
            for i in range(3):
                sx = die_x - 30 + i * 30
                sy = ground - 60 - ((t * 70 + i * 40) % 50)
                self.canvas.create_line(
                    sx, sy, sx + math.sin(t * 4 + i) * 10, sy - 26,
                    fill="#8a6a6a", width=2, stipple="gray50",
                    smooth=True, tags="scene")

        # Rainbow die rises out of the cracked shell.
        if t >= 0.84:
            rp = clamp01((t - 0.84) / 0.16)
            ry = ground - 32 - 66 * ease_out_back(rp, 1.2)
            hue = (t * 1.4) % 1.0
            # Rainbow light column.
            beam_w = 34 + 30 * rp
            beam = [(cx - beam_w, ground), (cx - beam_w * 0.5, 0),
                    (cx + beam_w * 0.5, 0), (cx + beam_w, ground)]
            self.canvas.create_polygon(
                *[v for pt in beam for v in pt], fill="#ffffff",
                outline="", stipple="gray12", tags="scene")
            # Rotating rays.
            for i in range(14):
                ang = -math.pi * 0.9 + i * math.pi * 1.8 / 13 + t * 0.35
                reach = 90 + 70 * rp
                bx = cx + math.cos(ang) * reach
                by = ry + math.sin(ang) * reach * 0.8
                self.canvas.create_line(
                    cx, ry, bx, by, fill=hsv_hex((hue + i / 14.0) % 1.0),
                    width=5, stipple="gray50", tags="scene")
                self.canvas.create_line(
                    cx, ry, bx, by, fill=hsv_hex((hue + i / 14.0) % 1.0),
                    width=2, tags="scene")
            # Double halo.
            for ring in range(3):
                rr = 78 + ring * 22 + 4 * math.sin(t * 28 + ring)
                self.canvas.create_oval(
                    cx - rr, ry - rr, cx + rr, ry + rr,
                    outline=hsv_hex((hue + ring / 3.0) % 1.0),
                    width=3 - ring, stipple="gray50" if ring == 2 else "",
                    tags="scene")
            self._draw_die(
                cx, ry, 118, 0, data["faces"][0], accent="#ffffff",
                fill=hsv_hex(hue, 0.72, 1.0), pip="#ffffff",
                outline="#ffffff", width=3)
            # Sparkle fountain and orbiting glints.
            for s in data.get("sparks", []):
                p = (t * 2.1 + s["phase"]) % 1.0
                rad = (24 + 150 * p) * s["speed"]
                sx = cx + math.cos(s["ang"]) * rad
                sy = ry + math.sin(s["ang"]) * rad * 0.8 - p * 18
                r = max(1.0, s["size"] * (1.0 - p))
                self.canvas.create_oval(
                    sx - r, sy - r, sx + r, sy + r,
                    fill=hsv_hex((s["phase"] + t) % 1.0), outline="",
                    tags="scene")
            for i in range(7):
                ang = -t * 2.0 + i * math.tau / 7
                gx = cx + math.cos(ang) * 96
                gy = ry + math.sin(ang) * 70
                g = 3.0 + 1.5 * math.sin(t * 9 + i)
                pts = star_points(gx, gy, g * 2.0, g * 0.6, ang, points=4)
                self.canvas.create_polygon(
                    *[v for pt in pts for v in pt],
                    fill="#ffffff", outline="", tags="scene")

        # Headline text with soft fades.
        if t < 0.24:
            p = clamp01((t - 0.02) / 0.12)
            if p > 0:
                self._glow_text(
                    width / 2, height * 0.12, "THE VOLCANO STIRS",
                    lerp_color("#3d1118", "#ffb347", p),
                    ("Segoe UI", 18, "bold"), "#3d1118")
        elif t < 0.50:
            p = clamp01((t - 0.24) / 0.08)
            self._glow_text(
                width / 2, height * 0.12, "ERUPTION!",
                lerp_color("#3d1118", "#ffb347", p),
                ("Segoe UI", 20, "bold"), "#3d1118")
        elif t < 0.72:
            p = clamp01((t - 0.50) / 0.08)
            self._glow_text(
                width / 2, height * 0.12, "METEOR INCOMING",
                lerp_color("#3d1118", "#ffd166", p),
                ("Segoe UI", 20, "bold"), "#3d1118")
        else:
            p = clamp01((t - 0.72) / 0.08)
            size = 23 + int(round(2.0 * abs(math.sin(t * 24.0))))
            self._glow_text(
                width / 2, height * 0.12, "×100 JACKPOT!",
                lerp_color("#7a1f32", "#ffffff", p),
                ("Segoe UI", size, "bold"), "#7a1f32")

        if t >= 0.95:
            stipple = "gray50" if t < 0.98 else "gray25"
            self.canvas.create_rectangle(
                0, 0, width, height, fill="#ffffff", outline="",
                stipple=stipple, tags="scene")

    def _finish_scene(self):
        self._scene_job = None
        data = self._scene_data
        self._scene_data = None
        self._scene_active = False
        self.canvas.delete("scene")
        if data is not None:
            self._reveal(data["result"])
        else:
            self.roll_btn.configure(state="normal", text="🎲  ROLL")

    def _reveal(self, result):
        self._stop_idle()
        self._scene_active = False
        self._scene_job = None
        self._has_result = True
        self.canvas.delete("scene")
        self.roll_btn.configure(state="normal", text="🎲  ROLL")
        self._play_sfx("land")
        if result.get("jackpot"):
            self._play_sfx("jackpot")
        elif result.get("crit"):
            self._play_sfx("crit")

        tier = TIERS[result["tier"]]
        self._last_result = result
        self._show_result(result)

        star_wanted = self.state["star_spin"] and result["val"] >= STAR_MIN
        fast_ready = self.state["fast"] and self.state["upgrades"]["fastroll"] > 0
        star_intro = star_wanted and not fast_ready
        if star_intro:
            self._start_star_intro(result)
        else:
            if star_wanted:
                self._refresh_star()
            else:
                self._hide_star()
            self._build_name_for(result)
            if not fast_ready:
                self._begin_fly_in(result)
            else:
                self._reset_text_offset()

        if result["tier"] >= 3:
            bg = self._display_color(tier)
            self.roll_btn.configure(bg=bg, fg="#141824",
                                    activebackground=bg, activeforeground="#141824")
        else:
            self.roll_btn.configure(bg="#2b3563", fg=TEXT,
                                    activebackground="#39447c", activeforeground=TEXT)

        if not star_intro:
            now = time.perf_counter()
            if now - self._last_burst > 0.3:
                self._last_burst = now
                self._spawn_particles(tier)
            self._maybe_chime(result["tier"])

    # --------------------------------------------------------- star + names
    def _refresh_star(self):
        self._hide_star()
        result = self._last_result
        if result is None or not self.state["star_spin"] or result["val"] < STAR_MIN:
            self._result_star_visible = False
            self._layout_result()
            return
        self._star_tier = result["tier"]
        self._star_angle = 0.0
        self._star_scale = 1.0
        self._result_star_visible = True
        self._layout_result()
        self._star_step()

    def _start_star_intro(self, result):
        self._cancel_name_build()
        self._stop_text_shake()
        self._hide_star()
        self._star_tier = result["tier"]
        self._star_scale = 1.45
        self._star_angle = 0.0
        self._star_boom_fired = False
        self._star_intro_result = result
        self._set_name_text("")
        self._hide_result_items()
        self._fx_sparks = []
        for _ in range(140):
            self._fx_sparks.append({
                "ang": random.uniform(0, math.tau),
                "speed": random.uniform(0.18, 1.05),
                "size": random.uniform(2.0, 7.0),
                "star": random.random() < 0.4,
                "spin": random.uniform(0, math.tau),
                "tint": random.random(),
            })
        try:
            self.fx_canvas.place(relx=0, rely=0, relwidth=1, relheight=1)
            self.fx_canvas.delete("all")
        except tk.TclError:
            return
        self._star_intro_start = time.perf_counter()
        self._star_intro_job = self.root.after(16, self._star_intro_step)

    def _star_intro_step(self):
        try:
            t = time.perf_counter() - self._star_intro_start
            boom = 0.0
            if t < 0.62:
                # zoom out: big -> tiny
                p = t / 0.62
                scale = 1.45 - 1.29 * ease_in_out_cubic(p)
                spin = 0.14
            elif t < 0.86:
                # hold before the charge-up
                scale = 0.16
                spin = 0.08
            elif t < 1.64:
                # zoom in: tiny -> huge
                p = (t - 0.86) / 0.78
                scale = 0.16 + 1.16 * ease_out_cubic(p)
                spin = 0.20
            elif t < 2.16:
                # BOOM
                p = (t - 1.64) / 0.52
                boom = ease_out_cubic(p)
                scale = 1.32 + 0.36 * math.sin(math.pi * p)
                spin = 0.26
            else:
                scale = 1.0
                spin = 0.0
            self._star_scale = max(0.05, scale)
            self._star_angle = (self._star_angle + spin) % math.tau
            if t >= 1.64 and not self._star_boom_fired:
                self._star_boom_fired = True
                self._play_sfx("star")
            self._draw_intro_star(self._star_scale, boom)
            if t >= 2.04:
                # Wash the screen white to hide the swap to the compact star.
                fp = clamp01((t - 2.04) / 0.12)
                stipple = ("gray50" if fp < 0.45 else
                           "gray25" if fp < 0.80 else "gray12")
                fw = max(200, self.fx_canvas.winfo_width())
                fh = max(120, self.fx_canvas.winfo_height())
                self.fx_canvas.create_rectangle(
                    0, 0, fw, fh, fill="#ffffff", outline="",
                    stipple=stipple)
            if t >= 2.16:
                self._star_intro_job = None
                self._after_star_intro()
            else:
                self._star_intro_job = self.root.after(16, self._star_intro_step)
        except tk.TclError:
            return

    def _after_star_intro(self):
        self._star_scale = 1.0
        try:
            self.fx_canvas.delete("all")
            self.fx_canvas.place_forget()
        except tk.TclError:
            pass
        self._show_result_items()
        self._layout_result()
        self._refresh_star()
        result = self._star_intro_result
        if result is not None:
            self._build_name_for(result)
            tier = TIERS[result["tier"]]
            self._last_burst = time.perf_counter()
            self._spawn_particles(tier)
            self._maybe_chime(result["tier"])
            self._begin_fly_in(result)

    def _begin_fly_in(self, result=None):
        self._cancel_fly()
        self._stop_text_shake()
        if not self._result_text_base:
            return
        if result is None:
            result = self._last_result
        self._fly_tier = result["tier"] if result is not None else 0
        self._fly_landed = set()
        # Put every letter at its starting offset before the overlay appears,
        # so there is no one-frame flash at the final position.
        for i, (item, bx, by) in enumerate(self._result_text_base):
            direction = -1.0 if i % 2 == 0 else 1.0
            drift = (i % 5) - 2
            self.canvas.coords(
                item, bx + int(round(drift * 7)),
                by + int(round(direction * 118)))
        self._fly_start = time.perf_counter()
        self._fly_job = self.root.after(16, self._fly_step)

    def _fly_step(self):
        try:
            base = self._result_text_base
            if not base:
                self._fly_job = None
                return
            duration = 0.46 + 0.018 * self._fly_tier
            stagger = 0.038
            elapsed = time.perf_counter() - self._fly_start
            done = True
            for i, (item, bx, by) in enumerate(base):
                local = (elapsed - i * stagger) / duration
                if local < 1.0:
                    done = False
                p = clamp01(local)
                # Alternate above/below so the text assembles in a wave.
                direction = -1.0 if i % 2 == 0 else 1.0
                ease = ease_out_back(p, 1.35)
                yoff = int(round(direction * 118 * (1.0 - ease)))
                drift = (i % 5) - 2
                xoff = int(round(drift * 7 * (1.0 - ease)))
                self.canvas.coords(item, bx + xoff, by + yoff)
                if p >= 1.0 and i not in self._fly_landed:
                    self._fly_landed.add(i)
                    if not self._result_rainbow:
                        self.canvas.itemconfigure(item, fill="#ffffff")
                        self.root.after(70, self._restore_letter_colors)
            if done:
                for item, bx, by in base:
                    self.canvas.coords(item, bx, by)
                self._fly_job = None
                self._start_text_shake(self._last_result)
            else:
                self._fly_job = self.root.after(16, self._fly_step)
        except tk.TclError:
            return

    def _start_text_shake(self, result=None):
        self._stop_text_shake()
        if result is None or not self._result_text_base:
            return
        tier = max(0, min(int(result.get("tier", 0)), len(TIERS) - 1))
        amp = 1.0 + tier * 0.8
        if result.get("crit"):
            amp += 2.0
        self._shake_amp = min(9.0, amp)
        # Higher luck shakes harder but slower.
        self._shake_interval = int(48 + tier * 7)
        self._shake_phase = random.uniform(0, math.tau)
        self._shake_job = self.root.after(self._shake_interval, self._shake_step)

    def _shake_step(self):
        try:
            self._shake_phase += 0.7
            base = self._result_text_base
            if not base:
                self._shake_job = None
                return
            for i, (item, bx, by) in enumerate(base):
                dy = math.sin(self._shake_phase + i * 0.55) * self._shake_amp
                dx = math.cos(self._shake_phase * 0.73 + i * 0.33) * self._shake_amp * 0.5
                self.canvas.coords(item, bx + int(round(dx)), by + int(round(dy)))
            self._shake_job = self.root.after(self._shake_interval, self._shake_step)
        except tk.TclError:
            return

    def _stop_text_shake(self):
        if self._shake_job is not None:
            try:
                self.root.after_cancel(self._shake_job)
            except Exception:
                pass
            self._shake_job = None
        try:
            for item, bx, by in self._result_text_base:
                self.canvas.coords(item, bx, by)
        except tk.TclError:
            pass

    def _cancel_fly(self):
        if self._fly_job is not None:
            try:
                self.root.after_cancel(self._fly_job)
            except Exception:
                pass
            self._fly_job = None

    def _reset_text_offset(self):
        self._cancel_fly()
        self._stop_text_shake()

    def _star_step(self):
        try:
            pulse = 1.0 + 0.025 * math.sin(self._star_angle * 2.0)
            self._draw_star(pulse)
            self._star_angle = (self._star_angle + 0.075) % math.tau
            self._star_job = self.root.after(33, self._star_step)
        except tk.TclError:
            return

    def _draw_star(self, scale=1.0, boom=0.0):
        if not self._result_star_visible:
            return
        star_x, star_y = self._result_star_center
        c = _CanvasTransform(
            self.canvas, star_x - 110, star_y - 110, 220 / 170,
            tags=("result_star",))
        c.delete("all")
        if self._result_rainbow:
            color = hsv_hex((time.time() * 0.42) % 1.0)
            palette = [hsv_hex(i / 12) for i in range(12)]
        else:
            color = self._result_accent
            palette = list(self._result_palette) or [color, "#ffffff"]
        if not palette:
            palette = [color, "#ffffff"]
        cx = cy = 85
        style = getattr(self, "_star_style", "classic")

        def shape(outer, inner, rotation):
            return star_shape_points(style, cx, cy, outer, inner, rotation)

        # Soft breathing halo behind the whole silhouette.
        halo = 1.0 + 0.035 * math.sin(self._star_angle * 1.6)
        c.create_oval(cx - 80 * scale * halo, cy - 80 * scale * halo,
                      cx + 80 * scale * halo, cy + 80 * scale * halo,
                      fill=palette[0], outline="", stipple="gray12")
        c.create_oval(cx - 66 * scale * halo, cy - 66 * scale * halo,
                      cx + 66 * scale * halo, cy + 66 * scale * halo,
                      fill=color, outline="", stipple="gray25")

        # comet tail behind the whole silhouette
        if style == "comet":
            tail = [
                (cx - 8, cy - 6), (cx - 78 * scale, cy + 46 * scale),
                (cx - 58 * scale, cy + 52 * scale), (cx - 74 * scale,
                                                    cy + 68 * scale),
                (cx - 4, cy + 10),
            ]
            c.create_polygon(*[v for pt in tail for v in pt],
                             fill=palette[0], outline="",
                             stipple="gray25")

        # layered halo
        outer = shape(76 * scale, 36 * scale, -self._star_angle * 0.22)
        c.create_polygon(*[v for pt in outer for v in pt],
                         fill=palette[0], outline="", stipple="gray12")
        glow = shape(64 * scale, 29 * scale, self._star_angle * 0.4)
        c.create_polygon(*[v for pt in glow for v in pt],
                         fill=color, outline="", stipple="gray25")

        # rotating dotted orbit
        for i in range(18):
            ang = self._star_angle * 1.9 + i * math.tau / 18
            rr = (59 + 4 * math.sin(self._star_angle * 3 + i)) * scale
            x = cx + math.cos(ang) * rr
            y = cy + math.sin(ang) * rr
            dot = (2.4 if i % 2 == 0 else 1.3) * scale
            c.create_oval(x - dot, y - dot, x + dot, y + dot,
                          fill=palette[i % len(palette)], outline="")

        # alternating starburst rays
        for i in range(12):
            ang = -self._star_angle * 0.55 + i * math.tau / 12
            length = (76 if i % 2 == 0 else 56) * scale
            spread = 0.045 if i % 2 == 0 else 0.075
            tip = (cx + math.cos(ang) * length, cy + math.sin(ang) * length)
            p1 = (cx + math.cos(ang - spread) * 10 * scale,
                  cy + math.sin(ang - spread) * 10 * scale)
            p2 = (cx + math.cos(ang + spread) * 10 * scale,
                  cy + math.sin(ang + spread) * 10 * scale)
            c.create_polygon(tip[0], tip[1], p1[0], p1[1], p2[0], p2[1],
                             fill=palette[i % len(palette)] if i % 3 else color,
                             outline="", stipple="gray50")

        # secondary star behind the main one
        back = shape(56 * scale, 23 * scale,
                     -self._star_angle * 0.7 + 0.4)
        c.create_polygon(*[v for pt in back for v in pt],
                         fill=palette[0], outline=palette[-1],
                         width=1, stipple="gray50")

        # main star + inner highlight
        pts = shape(48 * scale, 20 * scale, self._star_angle)
        c.create_polygon(*[v for pt in pts for v in pt],
                         fill=color, outline="#ffffff", width=1)
        inner = shape(30 * scale, 12 * scale, -self._star_angle * 1.3)
        c.create_polygon(*[v for pt in inner for v in pt],
                         fill=palette[-1], outline="", stipple="gray25")

        # style-specific detail so each silhouette reads differently
        if style == "ring":
            for rr, col in ((61, palette[0]), (68, palette[-1])):
                c.create_oval(cx - rr * scale, cy - rr * scale,
                              cx + rr * scale, cy + rr * scale,
                              outline=col, width=2, dash=(3, 5))
        elif style == "crystal":
            for i in range(0, 12, 2):
                ang = self._star_angle + i * math.pi / 6 - math.pi / 2
                c.create_line(cx, cy,
                              cx + math.cos(ang) * 47 * scale,
                              cy + math.sin(ang) * 47 * scale,
                              fill="#ffffff", width=1, stipple="gray50")
        elif style == "gear":
            c.create_oval(cx - 22 * scale, cy - 22 * scale,
                          cx + 22 * scale, cy + 22 * scale,
                          outline=palette[0], width=3)
            c.create_oval(cx - 9 * scale, cy - 9 * scale,
                          cx + 9 * scale, cy + 9 * scale,
                          outline="#ffffff", width=1)
        elif style == "flower":
            c.create_oval(cx - 11 * scale, cy - 11 * scale,
                          cx + 11 * scale, cy + 11 * scale,
                          fill=palette[-1], outline="#ffffff", width=1)
        elif style == "sparkle":
            c.create_line(cx - 42 * scale, cy, cx + 42 * scale, cy,
                          fill="#ffffff", width=2, stipple="gray50")
            c.create_line(cx, cy - 42 * scale, cx, cy + 42 * scale,
                          fill="#ffffff", width=2, stipple="gray50")

        # core glow
        core = max(2.0, 6.5 * scale)
        c.create_oval(cx - core * 2.1, cy - core * 2.1,
                      cx + core * 2.1, cy + core * 2.1,
                      fill=palette[0], outline="", stipple="gray25")
        c.create_oval(cx - core, cy - core, cx + core, cy + core,
                      fill="#ffffff", outline="")

        # lens flare
        c.create_line(cx - 72 * scale, cy, cx + 72 * scale, cy,
                      fill=palette[0], width=1, stipple="gray50")
        c.create_line(cx, cy - 64 * scale, cx, cy + 64 * scale,
                      fill=palette[0], width=1, stipple="gray50")

        # rotating light sweep + twinkling glints
        sweep = self._star_angle * 1.15
        c.create_line(cx - math.cos(sweep) * 70 * scale,
                      cy - math.sin(sweep) * 70 * scale,
                      cx + math.cos(sweep) * 70 * scale,
                      cy + math.sin(sweep) * 70 * scale,
                      fill="#ffffff", width=2, stipple="gray50")
        for i in range(4):
            ang = self._star_angle * 0.9 + i * math.tau / 4
            rr = (70 + 5 * math.sin(self._star_angle * 2.4 + i)) * scale
            gx = cx + math.cos(ang) * rr
            gy = cy + math.sin(ang) * rr
            twinkle = 0.75 + 0.45 * abs(math.sin(self._star_angle * 3.1 + i))
            g = (3.2 if i % 2 == 0 else 2.2) * scale * twinkle
            gpts = star_points(gx, gy, g, g * 0.28, ang, points=4)
            c.create_polygon(*[v for pt in gpts for v in pt],
                             fill="#ffffff", outline="")

        # orbiting sparkles
        for i in range(6):
            ang = self._star_angle * 2.2 + i * math.tau / 6
            rr = 52 * scale
            sx = cx + math.cos(ang) * rr
            sy = cy + math.sin(ang) * rr
            sp = (3.6 if i % 2 == 0 else 2.4) * scale
            spts = star_points(sx, sy, sp, sp * 0.3, ang, points=4)
            c.create_polygon(*[v for pt in spts for v in pt],
                             fill=palette[(i + 1) % len(palette)], outline="")

        if boom > 0.0:
            # double shockwave
            for delay, col in ((0.0, "#ffffff"), (0.16, palette[0])):
                rp = min(1.0, max(0.0, (boom - delay) / (1.0 - delay)))
                if rp <= 0:
                    continue
                radius = 26 + 110 * rp * scale
                width = max(1, int(8 * (1.0 - rp)))
                c.create_oval(cx - radius, cy - radius, cx + radius, cy + radius,
                              outline=col, width=width,
                              stipple="gray50" if rp < 0.85 else "")

            # explosion spikes
            for i in range(18):
                ang = self._star_angle * 1.4 + i * math.tau / 18
                outer_r = (40 + 95 * boom) * scale
                p1 = (cx + math.cos(ang - 0.045) * 6.0,
                      cy + math.sin(ang - 0.045) * 6.0)
                p2 = (cx + math.cos(ang + 0.045) * 6.0,
                      cy + math.sin(ang + 0.045) * 6.0)
                tip = (cx + math.cos(ang) * outer_r,
                       cy + math.sin(ang) * outer_r)
                c.create_polygon(
                    tip[0], tip[1], p1[0], p1[1], p2[0], p2[1],
                    fill="#ffffff" if i % 3 else palette[i % len(palette)],
                    outline="")

            # white-core flash at the peak
            if boom > 0.55:
                fr = 85 * (boom - 0.55) / 0.45
                c.create_oval(cx - fr, cy - fr, cx + fr, cy + fr,
                              fill="#ffffff", outline="",
                              stipple="gray12" if boom < 0.95 else "")

        # Mark the freshly drawn star so result visibility toggles include it,
        # then keep the text above the star layer.
        for item in self.canvas.find_withtag("result_star"):
            self.canvas.addtag_withtag("result", item)
        self.canvas.tag_raise("result_text")
        self.canvas.tag_raise("result_name")
        self.canvas.tag_raise("result_tier")

    def _draw_intro_star(self, scale, boom=0.0):
        c = self.fx_canvas
        c.delete("all")
        width = max(200, c.winfo_width())
        height = max(120, c.winfo_height())
        cx, cy = width / 2, height / 2
        if self._result_rainbow:
            color = hsv_hex((time.time() * 0.38) % 1.0)
            palette = [hsv_hex(i / 12) for i in range(12)]
        else:
            color = self._result_accent
            palette = list(self._result_palette) + ["#ffffff"]
        base = min(width, height) * 0.34
        style = getattr(self, "_star_style", "classic")

        def shape(outer, inner, rotation):
            return star_shape_points(style, cx, cy, outer, inner, rotation)

        # Dim the stage while the star shrinks, then let the light flood back.
        if scale < 1.30:
            dim = ("gray50" if scale < 0.55 else
                   "gray25" if scale < 1.05 else "gray12")
            c.create_rectangle(0, 0, width, height, fill="#000000",
                               outline="", stipple=dim)
        if 0.24 < scale < 1.30:
            # Radial speed lines chase the growing star.
            for i in range(16):
                ang = i * math.tau / 16 + self._star_angle * 0.6
                r0 = base * scale * 1.20
                r1 = r0 + base * (0.20 + 0.18 * (i % 3))
                c.create_line(cx + math.cos(ang) * r0,
                              cy + math.sin(ang) * r0,
                              cx + math.cos(ang) * r1,
                              cy + math.sin(ang) * r1,
                              fill=color, width=2, stipple="gray50")

        # soft outer halo
        glow = shape(base * 1.42 * scale, base * 0.62 * scale,
                     self._star_angle * 0.4)
        c.create_polygon(*[v for pt in glow for v in pt],
                         fill=color, outline="", stipple="gray25")

        # long starburst rays (counter-spin)
        for i in range(10):
            ang = -self._star_angle * 0.55 + i * math.tau / 10
            tip = (cx + math.cos(ang) * base * 1.62 * scale,
                   cy + math.sin(ang) * base * 1.62 * scale)
            a1, a2 = ang + 0.05, ang - 0.05
            p1 = (cx + math.cos(a1) * base * 0.20 * scale,
                  cy + math.sin(a1) * base * 0.20 * scale)
            p2 = (cx + math.cos(a2) * base * 0.20 * scale,
                  cy + math.sin(a2) * base * 0.20 * scale)
            c.create_polygon(tip[0], tip[1], p1[0], p1[1], p2[0], p2[1],
                             fill=color, outline="", stipple="gray50")

        # main star
        pts = shape(base * scale, base * 0.42 * scale, self._star_angle)
        c.create_polygon(*[v for pt in pts for v in pt],
                         fill=color, outline="#ffffff", width=2)
        if style == "ring":
            for rr in (base * 1.05 * scale, base * 1.18 * scale):
                c.create_oval(cx - rr, cy - rr, cx + rr, cy + rr,
                              outline="#ffffff", width=2, dash=(4, 6))
        elif style == "comet":
            c.create_polygon(
                cx - base * 0.1 * scale, cy - base * 0.08 * scale,
                cx - base * 1.55 * scale, cy + base * 0.86 * scale,
                cx - base * 1.10 * scale, cy + base * 0.96 * scale,
                cx - base * 0.04 * scale, cy + base * 0.12 * scale,
                fill=color, outline="", stipple="gray25")
        elif style == "gear":
            c.create_oval(cx - base * 0.46 * scale, cy - base * 0.46 * scale,
                          cx + base * 0.46 * scale, cy + base * 0.46 * scale,
                          outline="#ffffff", width=3)
        elif style == "flower":
            c.create_oval(cx - base * 0.22 * scale, cy - base * 0.22 * scale,
                          cx + base * 0.22 * scale, cy + base * 0.22 * scale,
                          fill="#ffffff", outline="")
        # inner highlight star + orbiting glints
        inner = shape(base * 0.54 * scale, base * 0.20 * scale,
                      -self._star_angle * 1.35)
        c.create_polygon(*[v for pt in inner for v in pt],
                         fill=palette[-1], outline="", stipple="gray25")
        for i in range(14):
            ang = self._star_angle * 1.7 + i * math.tau / 14
            rr = base * (1.02 + 0.05 * math.sin(self._star_angle * 2 + i)) * scale
            ox = cx + math.cos(ang) * rr
            oy = cy + math.sin(ang) * rr
            dot = max(1.0, base * 0.018 * scale) * (1.7 if i % 2 == 0 else 1.0)
            c.create_oval(ox - dot, oy - dot, ox + dot, oy + dot,
                          fill=palette[i % len(palette)], outline="")
        core = max(2.0, base * 0.10 * scale)
        c.create_oval(cx - core, cy - core, cx + core, cy + core,
                      fill="#ffffff", outline="")

        if boom > 0.0:
            maxr = max(width, height)

            # shockwave rings racing to the screen edges
            for delay in (0.0, 0.18):
                rp = min(1.0, max(0.0, (boom - delay) / (1.0 - delay)))
                if rp <= 0:
                    continue
                radius = base * 0.35 + maxr * 0.74 * ease_out_cubic(rp)
                wdt = max(1, int(16 * (1.0 - rp)))
                c.create_oval(cx - radius, cy - radius, cx + radius, cy + radius,
                              outline="#ffffff", width=wdt,
                              stipple="gray50" if rp < 0.7 else "")

            # explosion spikes across the whole scene
            for i in range(18):
                ang = self._star_angle * 1.3 + i * math.tau / 18
                outer = maxr * (0.08 + 0.62 * boom)
                inner = base * 0.08
                spread = 0.016
                p1 = (cx + math.cos(ang - spread) * inner,
                      cy + math.sin(ang - spread) * inner)
                p2 = (cx + math.cos(ang + spread) * inner,
                      cy + math.sin(ang + spread) * inner)
                tip = (cx + math.cos(ang) * outer, cy + math.sin(ang) * outer)
                c.create_polygon(tip[0], tip[1], p1[0], p1[1], p2[0], p2[1],
                                 fill="#ffffff" if i % 3 else color, outline="")

            # full-screen spark burst
            for s in self._fx_sparks:
                dist = s["speed"] * maxr * 0.55 * (boom ** 0.7)
                x = cx + math.cos(s["ang"]) * dist
                y = cy + math.sin(s["ang"]) * dist
                size = s["size"] * (1.0 - 0.35 * boom)
                col = palette[int(s["tint"] * (len(palette) - 1))]
                if s["star"]:
                    spts = star_points(x, y, size * 1.7, size * 0.65,
                                       s["spin"] + boom * 6.0)
                    c.create_polygon(*[v for pt in spts for v in pt],
                                     fill=col, outline="")
                else:
                    c.create_oval(x - size, y - size, x + size, y + size,
                                  fill=col, outline="")

            # white flash peaking mid-boom
            flash = math.sin(math.pi * min(1.0, boom))
            if flash > 0.30:
                stipple = ("gray75" if flash < 0.50 else
                           "gray50" if flash < 0.70 else
                           "gray25" if flash < 0.88 else "")
                c.create_rectangle(0, 0, width, height, fill="#ffffff",
                                   outline="", stipple=stipple)

    def _ensure_text_frames(self):
        # Result text now lives on the scene canvas; keep it in front.
        self._show_result_items()
        self._layout_result()

    def _hide_star(self):
        intro_active = self._star_intro_job is not None
        for attr in ("_star_job", "_star_intro_job"):
            job = getattr(self, attr, None)
            if job is not None:
                try:
                    self.root.after_cancel(job)
                except Exception:
                    pass
                setattr(self, attr, None)
        self._result_star_visible = False
        try:
            self.canvas.delete("result_star")
        except tk.TclError:
            pass
        try:
            self.fx_canvas.delete("all")
            self.fx_canvas.place_forget()
        except tk.TclError:
            pass
        self._fx_sparks = []
        self._ensure_text_frames()
        if intro_active and self._star_intro_result is not None:
            self._build_name_for(self._star_intro_result)
            self._begin_fly_in()

    def _build_name_for(self, result):
        self._cancel_name_build()
        tier = TIERS[result["tier"]]
        self._name_shake_amp = min(8, 2 + result["tier"])
        self._name_shake_delay = 22 + result["tier"] * 3
        name = random.choice(LUCK_NAMES[tier["name"]])
        self._set_name_text("")
        self._set_name_color(self._result_accent)
        self._set_name_offset()
        if result["val"] < NAME_TWO:
            self._set_name_text(name)
            self._jitter_name(2)
            return
        step = 2 if result["val"] < NAME_ONE else 1
        self._name_target = name
        self._name_pos = 0
        self._name_job = self.root.after(80, lambda: self._name_tick(step, tier))

    def _name_tick(self, step, tier):
        try:
            self._name_pos = min(len(self._name_target), self._name_pos + step)
            self._set_name_text(self._name_target[:self._name_pos])
            self._jitter_name(3)
            self._set_name_color("#ffffff")
            self.root.after(70, lambda: self._flash_name(self._result_accent))
            if self._name_pos < len(self._name_target):
                self._name_job = self.root.after(85, lambda: self._name_tick(step, tier))
            else:
                self._name_job = None
        except tk.TclError:
            return

    def _flash_name(self, color):
        try:
            self._set_name_color(color)
        except tk.TclError:
            pass

    def _jitter_name(self, steps):
        try:
            if steps <= 0:
                self._set_name_offset()
                return
            amp = max(1, int(round(self._name_shake_amp)))
            self._set_name_offset(
                random.randint(-amp, amp),
                random.randint(max(-amp // 2, -4), max(amp // 2, 1)))
            self.root.after(self._name_shake_delay,
                            lambda: self._jitter_name(steps - 1))
        except tk.TclError:
            return

    def _cancel_name_build(self):
        if self._name_job is not None:
            try:
                self.root.after_cancel(self._name_job)
            except Exception:
                pass
            self._name_job = None

    # -------------------------------------------------------------- particles
    def _spawn_particles(self, tier):
        self._stop_particles()
        width = max(200, self.canvas.winfo_width())
        height = max(120, self.canvas.winfo_height())
        cx, cy = width / 2, height / 2
        palette = list(self._result_palette)
        if not palette:
            if tier["kind"] == "solid":
                palette = [tier["color"], "#ffffff"]
            else:
                palette = ["#ffffff", "#8fe6ff", "#ff8fd8"]

        base = 30 + tier["fx"] * 24
        count = int(base * random.uniform(0.9, 1.25))
        self._particles = []
        for _ in range(count):
            angle = random.uniform(0, math.tau)
            speed = random.uniform(40, 330)
            kind = random.choices(
                ("star", "dot", "streak", "heart", "diamond", "ring"),
                weights=(0.30, 0.24, 0.18, 0.10, 0.10, 0.08))[0]
            self._particles.append({
                "x": cx, "y": cy,
                "vx": math.cos(angle) * speed,
                "vy": math.sin(angle) * speed - random.uniform(20, 80),
                "r": random.uniform(1.6, 5.8),
                "color": random.choice(palette),
                "life": random.uniform(0.7, 1.4),
                "age": 0.0,
                "kind": kind,
                "spin": random.uniform(0, math.tau),
            })
        self._last_particle = time.perf_counter()
        self._particle_step()

    def _particle_step(self):
        try:
            now = time.perf_counter()
            dt = max(0.001, now - self._last_particle)
            self._last_particle = now
            self.canvas.delete("particle")
            alive = []
            for p in self._particles:
                p["age"] += dt
                if p["age"] >= p["life"]:
                    continue
                p["vy"] += 260 * dt
                p["x"] += p["vx"] * dt
                p["y"] += p["vy"] * dt
                frac = 1 - p["age"] / p["life"]
                radius = p["r"] * max(0.2, frac)
                if p["kind"] == "streak":
                    tail = 0.035
                    self.canvas.create_line(
                        p["x"], p["y"], p["x"] - p["vx"] * tail,
                        p["y"] - p["vy"] * tail,
                        fill=p["color"], width=max(1, int(radius * 0.8)),
                        tags="particle")
                elif p["kind"] == "star":
                    p["spin"] += dt * 4.5
                    pts = star_points(p["x"], p["y"], radius * 1.9,
                                      radius * 0.62, p["spin"], points=4)
                    self.canvas.create_polygon(
                        *[c for pt in pts for c in pt],
                        fill=p["color"], outline="", tags="particle")
                elif p["kind"] == "heart":
                    p["spin"] += dt * 2.2
                    pts = heart_points(p["x"], p["y"], radius * 1.8,
                                       p["spin"])
                    self.canvas.create_polygon(
                        *[c for pt in pts for c in pt],
                        fill=p["color"], outline="", tags="particle")
                elif p["kind"] == "diamond":
                    p["spin"] += dt * 3.1
                    pts = star_points(p["x"], p["y"], radius * 1.7,
                                      radius * 0.45, p["spin"], points=4)
                    self.canvas.create_polygon(
                        *[c for pt in pts for c in pt],
                        fill=p["color"], outline="", tags="particle")
                elif p["kind"] == "ring":
                    rr = radius * 1.5
                    self.canvas.create_oval(
                        p["x"] - rr, p["y"] - rr, p["x"] + rr, p["y"] + rr,
                        outline=p["color"], width=max(1, int(radius * 0.5)),
                        tags="particle")
                else:
                    self.canvas.create_oval(p["x"] - radius, p["y"] - radius,
                                            p["x"] + radius, p["y"] + radius,
                                            fill=p["color"], outline="", tags="particle")
                alive.append(p)
            self._particles = alive
            if alive:
                self._particle_job = self.root.after(30, self._particle_step)
            else:
                self._particle_job = None
        except tk.TclError:
            return

    def _stop_particles(self):
        if self._particle_job is not None:
            try:
                self.root.after_cancel(self._particle_job)
            except Exception:
                pass
            self._particle_job = None
        self._particles = []
        self.canvas.delete("particle")

    def _maybe_chime(self, tier_index):
        if not self.state.get("sound", True):
            return
        if _coerce_int(self.state.get("sfx_volume", DEFAULT_SFX_VOLUME)) <= 0:
            return
        now = time.time()
        if tier_index >= 6 and now - self._last_chime > 4.0:
            self._last_chime = now
            self._play_sfx("big" if tier_index >= 9 else "tier")

    # ------------------------------------------------------------ upgrades ui
    def _upgrade_cost(self, key, level):
        spec = UPGRADES[key]
        # A level this high is already far past the exponent cap. Short-circuit
        # before int(level) can try to materialise a mile-long integer.
        try:
            if level > 1_000_000:
                return Decimal(10) ** 1_000_000
        except (ArithmeticError, TypeError, ValueError):
            return Decimal(10) ** 1_000_000
        # Use Decimal instead of float ** level so very high levels keep
        # working instead of overflowing to infinity.
        try:
            with localcontext() as ctx:
                ctx.prec = 30
                ctx.Emax = DECIMAL_EXP_LIMIT
                ctx.Emin = -DECIMAL_EXP_LIMIT
                cost = (Decimal(spec["base"])
                        * (Decimal(str(spec["growth"])) ** int(level)))
        except (InvalidOperation, OverflowError, ValueError, TypeError):
            return Decimal(10) ** 1_000_000
        return _number_result(cost.to_integral_value())

    def _refresh_upgrade_cards(self):
        lp = self.state["lp"]
        autoroll = self.state["upgrades"]["autoroll"] > 0
        for key in UPGRADE_ORDER:
            spec = UPGRADES[key]
            level = self.state["upgrades"][key]
            level_num = self._upgrade_level(key)
            ui = self.up_buttons[key]

            if key == "luck":
                info = (f"Lv {fmt_number(level)} · luck curve "
                        f"{self._format_curve(self.luck_curve())}")
            elif key == "autoroll":
                info = ("Bought · auto rolls every "
                        f"{self._auto_interval():.1f}s") if level else "Buy once to unlock automatic rolls"
            elif key == "autospeed":
                info = (f"Lv {fmt_number(level)} · auto every "
                        f"{self._auto_interval():.1f}s") if autoroll else "Requires Auto Roller"
            elif key == "fastroll":
                info = "Owned ✓ · toggle it in Settings" if level else "Buy once to unlock the FAST toggle"
            elif key == "multi":
                info = (f"Lv {fmt_number(level)} · {fmt_number(1 + level_num)} "
                        f"result(s) per click · LP ×{self._multi_lp_mult():.2f}")
            elif key == "fortune":
                info = (f"Lv {fmt_number(level)} · "
                        f"+{fmt_number((self._fortune_mult() - 1) * 100)}% LP")
            elif key == "crit":
                info = (f"Lv {fmt_number(level)} · "
                        f"{self._crit_chance() * 100:.1f}% chance · "
                        f"crits ×{self._crit_mult():g}")
            elif key == "critpower":
                info = (f"Lv {fmt_number(level)} · crits now "
                        f"×{self._crit_mult():g} the roll")
            elif key == "multibonus":
                extra = int(MULTI_BONUS_PER_LEVEL * level_num
                            * max(0, self.state["upgrades"]["multi"]))
                info = (f"Lv {fmt_number(level)} · +{extra}% LP at the "
                        "current Multi Roll size")
            elif key == "autoluck":
                info = (f"Lv {fmt_number(level)} · auto luck curve "
                        f"{self._format_curve(self.luck_curve(auto=True))}"
                        if autoroll else "Requires Auto Roller")
            elif key == "tierfloor":
                info = (f"Lv {fmt_number(level)} · "
                        f"{self._tier_floor_chance() * 100:.2f}% chance to "
                        "floor a roll at Mythic (50K+)")
            elif key == "goldcrit":
                info = (f"Lv {fmt_number(level)} · "
                        f"+{GOLD_CRIT_PER_LEVEL * level_num * 100:.0f}% LP "
                        "from critical hits")
            elif key == "combo":
                info = (f"Lv {fmt_number(level)} · current combo "
                        f"×{self._combo_mult():.2f} "
                        f"({self._combo_count} chain)")
            elif key == "overclock":
                info = (f"Lv {fmt_number(level)} · auto every "
                        f"{self._auto_interval():.2f}s"
                        if autoroll else "Requires Auto Roller")
            elif key == "rebirthmastery":
                info = (f"Lv {fmt_number(level)} · "
                        f"+{REBIRTH_MASTERY_PER_LEVEL * level_num * 100:.0f}% "
                        "rebirth luck")
            elif key == "jackpot":
                info = (f"Lv {fmt_number(level)} · "
                        f"{self._jackpot_chance() * 100:.2f}% chance for a "
                        "×100 jackpot")
            else:
                info = (f"Lv {fmt_number(level)} · "
                        f"+{STAR_FORTUNE_PER_LEVEL * level_num * 100:.0f}% LP "
                        "on rolls of 20K+")
            ui["info"].configure(text=info)

            locked = (key in ("autospeed", "autoluck", "overclock")
                      and not autoroll)
            if locked:
                ui["btn"].configure(text="🔒 Auto Roller first", state="disabled",
                                    bg=PANEL2, fg=DIM, disabledforeground=DIM)
                continue
            if spec["max"] is not None and level >= spec["max"]:
                ui["btn"].configure(text="OWNED ✓", state="disabled", bg=PANEL2,
                                    fg=DIM, disabledforeground=DIM)
                continue
            cost = self._upgrade_cost(key, level)
            affordable = lp >= cost
            ui["btn"].configure(
                text=f"Buy · {fmt_number(cost)} LP",
                state="normal" if affordable else "disabled",
                bg="#33427a" if affordable else PANEL2,
                fg=TEXT if affordable else DIM,
                activebackground="#445399",
                disabledforeground=DIM,
            )

        can = self.state["total_lp"] >= REBIRTH_COST
        need = max(0, REBIRTH_COST - self.state["total_lp"])
        max_bulk = self._rebirths_available()
        current_bonus = self._rebirth_luck_bonus()
        try:
            next_bonus = self._rebirth_luck_bonus(
                self.state["rebirths"] + 1)
        except (ArithmeticError, TypeError, ValueError):
            next_bonus = self.LUCK_CURVE_CAP
        self.rebirth_info.configure(
            text=(f"Rebirths: {fmt_number(self.state['rebirths'])} · "
                  f"+{self._format_curve(current_bonus)} luck curve"
                  f" · {fmt_number(need)} LP to go"
                  f" · bulk max {fmt_number(max_bulk)}"
                  if not can else
                  f"Rebirths: {fmt_number(self.state['rebirths'])} · READY"
                  f" · bulk max {fmt_number(max_bulk)}"
                  f" · +{self._format_curve(next_bonus)} next")
        )
        self.rebirth_btn.configure(
            state="normal" if can else "disabled",
            bg="#5a3d78" if can else PANEL2,
            fg=TEXT if can else DIM,
            disabledforeground=DIM,
        )
        self.rebirth_bulk_btn.configure(
            state="normal" if max_bulk >= 1 else "disabled",
            bg="#4a3068" if max_bulk >= 1 else PANEL2,
            fg=TEXT if max_bulk >= 1 else DIM,
            disabledforeground=DIM,
        )
        self.rebirth_max_btn.configure(
            state="normal" if max_bulk >= 2 else "disabled",
            bg="#4a3068" if max_bulk >= 2 else PANEL2,
            fg=TEXT if max_bulk >= 2 else DIM,
            disabledforeground=DIM,
        )

    def buy_upgrade(self, key):
        spec = UPGRADES[key]
        level = self.state["upgrades"][key]
        if (key in ("autospeed", "autoluck", "overclock")
                and self.state["upgrades"]["autoroll"] == 0):
            return
        if spec["max"] is not None and level >= spec["max"]:
            return
        cost = self._upgrade_cost(key, level)
        if self.state["lp"] < cost:
            return
        self.state["lp"] -= cost
        self.state["upgrades"][key] = level + 1
        if key == "autoroll":
            self._last_auto = time.perf_counter()
            self.state["auto_on"] = True
        self._dirty = True
        self._refresh_upgrade_cards()
        self._refresh_stats()
        self._update_lp_badges()
        self._update_fast_button()
        self._update_auto_button()
        self._play_sfx("buy")
        self.save_state()

    def _rebirths_available(self):
        """How many rebirths the current total LP can buy.

        Returns a Decimal for absurd admin-set totals so we never try to build
        an int with a billion digits just to show a bulk count.
        """
        total = self.state.get("total_lp", 0)
        try:
            if isinstance(total, Decimal):
                if not total.is_finite() or total < REBIRTH_COST:
                    return 0
                scaled = total / Decimal(REBIRTH_COST)
                if scaled.adjusted() < MAX_EXACT_DIGITS:
                    return int(scaled)
                return scaled.to_integral_value(rounding=ROUND_FLOOR)
            if total < REBIRTH_COST:
                return 0
            return int(total) // REBIRTH_COST
        except (ArithmeticError, OverflowError, TypeError, ValueError):
            return 0

    def do_rebirth(self):
        self._perform_rebirth(1)

    def do_rebirth_bulk(self, maximum=False):
        available = self._rebirths_available()
        if available <= 0:
            messagebox.showinfo(
                "Rebirth",
                f"You need {fmt_number(REBIRTH_COST)} total LP for a rebirth.")
            return
        if maximum:
            count = available
        else:
            try:
                count = int(self.rebirth_bulk_entry.get().strip())
            except (AttributeError, ValueError):
                messagebox.showinfo("Rebirth", "Enter a whole number of rebirths.")
                return
            if count <= 0:
                return
            count = min(count, available)
        self._perform_rebirth(count)

    def _perform_rebirth(self, count):
        available = self._rebirths_available()
        if available <= 0:
            return
        count = max(1, min(count, available))
        cost = REBIRTH_COST * count
        new_total = self.state["rebirths"] + count
        old_bonus = self._rebirth_luck_bonus()
        try:
            new_bonus = self._rebirth_luck_bonus(new_total)
        except (ArithmeticError, TypeError, ValueError):
            new_bonus = self.LUCK_CURVE_CAP
        if not messagebox.askyesno(
            "Rebirth",
            f"Spend {fmt_number(cost)} total LP for {fmt_number(count)} rebirth(s)?\n\n"
            f"+{self._format_curve(max(0.0, new_bonus - old_bonus))} luck curve now, "
            f"+{self._format_curve(new_bonus)} total.\n\n"
            "Your Index, best roll, name and leaderboard are kept.",
        ):
            return
        self.state["total_lp"] -= cost
        if self.state["total_lp"] < 0:
            self.state["total_lp"] = 0
        self.state["rebirths"] = new_total
        self.state["lp"] = 0
        self.state["rolls"] = 0
        self.state["upgrades"] = {k: 0 for k in UPGRADES}
        self.state["auto_on"] = False
        self.earn_window.clear()
        self.feed.clear()
        self._render_feed()
        self._dirty = True
        self.save_state()
        self._refresh_all()
        self._play_sfx("rebirth")
        messagebox.showinfo(
            "Rebirth",
            f"Reborn ×{fmt_number(count)}! Luck curve is now "
            f"{self._format_curve(self.luck_curve())} 🍀")

    # -------------------------------------------------------------- index ui
    def _tier_range_text(self, tier):
        if tier["hi"] == math.inf:
            return f"1 in {fmt_number(tier['lo'])}+  (the endless tier)"
        return f"1 in {fmt_number(tier['lo'])} – {fmt_number(tier['hi'])}"

    def _refresh_index(self):
        found = 0
        total = len(TIERS)
        for tier in TIERS:
            cell = self.index_cells[tier["name"]]
            data = self.state["index"][tier["name"]]
            if data["count"] > 0:
                found += 1
                cell["frame"].configure(highlightbackground=self._display_color(tier))
                cell["name"].configure(text=tier["name"], fg=tier["name_color"])
                cell["odds"].configure(text=self._tier_range_text(tier), fg=MUTED)
                cell["info"].configure(
                    text=f"Rolled ×{fmt_number(data['count'])}   ·   Best 1 in {fmt_number(data['best'])}",
                    fg=TEXT)
            else:
                cell["frame"].configure(highlightbackground=PANEL2)
                cell["name"].configure(text="???", fg=DIM)
                cell["odds"].configure(text="Keep rolling to discover this tier.", fg=DIM)
                cell["info"].configure(text="", fg=MUTED)
        self.index_head.configure(
            text=f"📖 Discovered {found}/{total}  ({int(found / total * 100)}%)")

    def _wipe_progress(self, reset_epoch=None):
        """Erase every bit of progress while keeping identity and settings."""
        kept_name = public_safe_name(self.state.get("username", "Player"))
        kept_owner = (str(self.state.get("public_owner") or "")
                      or new_public_owner())
        kept_public = bool(self.state.get("public_on", True))
        kept_sound = bool(self.state.get("sound", True))
        kept_music = max(0, min(100, _coerce_int(
            self.state.get("music_volume", DEFAULT_MUSIC_VOLUME),
            DEFAULT_MUSIC_VOLUME)))
        kept_sfx = max(0, min(100, _coerce_int(
            self.state.get("sfx_volume", DEFAULT_SFX_VOLUME),
            DEFAULT_SFX_VOLUME)))
        kept_music_track = max(
            0, min(len(MUSIC_TRACKS) - 1,
                   _coerce_int(self.state.get("music_track", 0), 0)))
        kept_star = bool(self.state.get("star_spin", True))
        kept_star_style = str(self.state.get("star_style", "auto"))
        if kept_star_style not in ("auto",) + STAR_STYLES:
            kept_star_style = "auto"
        kept_bg_style = str(self.state.get("bg_style", "galaxy"))
        if kept_bg_style not in BACKGROUNDS:
            kept_bg_style = "galaxy"
        kept_color = str(self.state.get("color_mode", "random"))
        if kept_color not in ("random", "tier", "rainbow"):
            kept_color = "random"
        published_key = str(self.state.get("public_key")
                            or self.state.get("public_name") or "")
        # Stop every animation before wiping state, otherwise a cutscene or
        # star intro that is mid-flight would reveal the old result afterwards.
        for attr in ("_scene_job", "_star_job", "_star_intro_job", "_color_job",
                     "_particle_job", "_fly_job", "_shake_job", "_name_job",
                     "_combo_job"):
            job = getattr(self, attr, None)
            if job is not None:
                try:
                    self.root.after_cancel(job)
                except Exception:
                    pass
                setattr(self, attr, None)
        self._scene_data = None
        self._scene_active = False
        self._star_intro_result = None
        self._particles = []
        self.canvas.delete("particle")
        self._combo_count = 0
        self._last_combo_time = 0.0
        self._combo_peak = 0
        self.state = default_state()
        self.state["username"] = kept_name
        self.state["public_owner"] = kept_owner
        self.state["public_season"] = season_index()
        self.state["public_on"] = kept_public
        self.state["sound"] = kept_sound
        self.state["music_volume"] = kept_music
        self.state["sfx_volume"] = kept_sfx
        self.state["music_track"] = kept_music_track
        self.state["star_spin"] = kept_star
        self.state["star_style"] = kept_star_style
        self.state["bg_style"] = kept_bg_style
        self.state["color_mode"] = kept_color
        self._refresh_combo_ui()
        self.state["last_reset_epoch"] = int(
            reset_epoch if reset_epoch is not None else time.time())
        self.state["cloud_synced_epoch"] = 0
        self.state["cloud_local_epoch"] = 0
        if reset_epoch is not None:
            self._public_entries = []
        # Do not adopt the old cloud save while the fresh local save has not
        # been uploaded yet; a periodic fetch could otherwise undo the reset.
        self._cloud_hold_adopt = True
        self._cloud_dirty = True
        self._public_dirty = False
        self._public_name_conflict = False
        self._public_loaded = False
        self._public_error = ""
        self._public_publish_error = ""
        self._pending_public_delete = ""
        self.feed.clear()
        self._render_feed()
        self.earn_window.clear()
        self._has_result = False
        self._last_result = None
        self._force_next = None
        self._force_crit = False
        self._force_jackpot = False
        self._refresh_force_buttons()
        self.roll_btn.configure(state="normal", text="🎲  ROLL")
        self.canvas.delete("boom")
        self._hide_star()
        self._cancel_name_build()
        self._reset_text_offset()
        self._clear_result()
        self._draw_idle_scene()
        self._dirty = True
        self.save_state()
        self._refresh_all()
        if published_key:
            self._public_delete_async(published_key)
        if self._public_available():
            self.root.after(900, lambda: self._request_public_board(force=True))

    def reset_save(self):
        if not messagebox.askyesno(
            "Reset save",
            "Erase EVERYTHING — LP, upgrades, rebirths, index, leaderboard and stats?\n\nThis cannot be undone.",
        ):
            return
        self._wipe_progress()

    def owner_force_reset(self):
        """Owner reset: local progress, cloud saves and world board."""
        if not self._owner_unlocked and not self._prompt_owner_password():
            return
        name = self.state.get("username", "Player")
        if not messagebox.askyesno(
            "Owner force reset",
            f"Reset EVERYTHING for every player?\n\n"
            f"Player name kept: {name}\n"
            "LP, upgrades, rebirths, index, rolls, best and personal "
            "leaderboard are erased.\n\n"
            "⚠ Every online cloud save and the entire world leaderboard "
            "are cleared for ALL players, not just this save.\n\n"
            "This cannot be undone.",
            parent=self._admin_win or self.root,
        ):
            return
        epoch = max(int(time.time()),
                    _coerce_int(self.state.get("last_reset_epoch", 0)) + 1)
        nonce = secrets.token_hex(8)
        self._wipe_progress(reset_epoch=epoch)
        board_started = self._clear_world_board(epoch, nonce)
        cloud_started = self._cloud_reset_async(epoch, nonce)
        self._admin_refresh_status()
        self._cloud_manager_set_status(
            "Resetting everyone..." if (board_started or cloud_started)
            else "Local reset complete", MUTED)

    def _refresh_all(self):
        self._refresh_stats()
        self._refresh_upgrade_cards()
        self._refresh_index()
        self._refresh_leaderboard()
        self._refresh_username_ui()
        self._update_lp_badges()
        self._update_fast_button()
        self._update_auto_button()
        self._update_settings_buttons()

    # ------------------------------------------------------------------ admin
    def _prompt_admin_password(self):
        """Ask for the local admin key and unlock the admin tab on success."""
        candidate = simpledialog.askstring(
            "🛠 Admin password",
            "Enter the admin password.",
            show="*", parent=self.root,
        )
        if candidate is None:
            return False
        if not secrets.compare_digest(str(candidate).strip().encode("utf-8"),
                                       ADMIN_PASSWORD.encode("utf-8")):
            messagebox.showerror(
                "Wrong password",
                "That admin password is not correct.",
                parent=self.root,
            )
            return False
        self._admin_unlocked = True
        return True

    def _prompt_owner_password(self):
        """Ask for the local owner password and unlock the owner tab."""
        expected = ensure_owner_password(self._owner_password_path)
        if not expected:
            messagebox.showerror(
                "Owner password",
                "The owner password file could not be created or read:\n\n"
                f"{self._owner_password_path}",
                parent=self._admin_win or self.root,
            )
            return False
        candidate = simpledialog.askstring(
            "🔑 Owner password",
            "Enter the owner password from roll_for_luck_owner_password.txt.",
            show="*", parent=self._admin_win or self.root,
        )
        if candidate is None:
            return False
        if not owner_password_matches(candidate, self._owner_password_path):
            messagebox.showerror(
                "Wrong owner password",
                "That owner password is not correct.",
                parent=self._admin_win or self.root,
            )
            return False
        self._owner_unlocked = True
        self._show_owner_tools()
        return True

    def _show_owner_tools(self):
        """Swap the owner tab from the lock screen to the owner controls."""
        lock = getattr(self, "_owner_lock_frame", None)
        content = getattr(self, "_owner_content_frame", None)
        try:
            if lock is not None and lock.winfo_exists():
                lock.pack_forget()
            if content is not None and content.winfo_exists():
                content.pack(fill="both", expand=True)
        except tk.TclError:
            pass

    def _lock_owner_tools(self):
        """Relock the owner tab without closing the admin panel."""
        self._owner_unlocked = False
        self._cloud_close_manager()
        content = getattr(self, "_owner_content_frame", None)
        lock = getattr(self, "_owner_lock_frame", None)
        try:
            if content is not None and content.winfo_exists():
                content.pack_forget()
            if lock is not None and lock.winfo_exists():
                lock.pack(fill="both", expand=True)
        except tk.TclError:
            pass

    def close_admin(self):
        self._admin_unlocked = False
        self._owner_unlocked = False
        self._cloud_close_manager()
        if self._admin_win is not None:
            try:
                self._admin_win.destroy()
            except tk.TclError:
                pass
            self._admin_win = None
        self._owner_lock_frame = None
        self._owner_content_frame = None
        self._admin_canvas = None
        self._owner_canvas = None

    def open_admin(self, event=None):
        if not (self._admin_unlocked or self._owner_unlocked):
            if not self._prompt_admin_password():
                return
        if self._admin_win is not None and self._admin_win.winfo_exists():
            self._admin_win.lift()
            self._admin_win.focus_force()
            return
        win = tk.Toplevel(self.root)
        self._admin_win = win
        win.title("🛠 Admin Panel")
        win.configure(bg="#120d1c")
        win.geometry("620x740")
        win.minsize(560, 560)
        win.transient(self.root)

        tk.Label(win, text="🛠 ADMIN PANEL", font=("Segoe UI", 15, "bold"),
                 bg="#120d1c", fg="#ffb3f0").pack(pady=(14, 2))
        tk.Label(win,
                 text=("Ctrl+Shift+A opens this window with the admin key. "
                       "Owner tools are in the OWNER tab and need the owner password."),
                 font=("Segoe UI", 9), bg="#120d1c", fg=MUTED,
                 wraplength=540, justify="center").pack(pady=(0, 6))

        self.admin_status = tk.Label(win, text="", font=("Segoe UI", 9, "bold"),
                                     bg="#120d1c", fg=ACCENT, wraplength=550,
                                     justify="center")
        self.admin_status.pack(pady=(0, 8))

        style = ttk.Style(win)
        style.configure("Admin.TNotebook", background="#120d1c", borderwidth=0)
        style.configure("Admin.TNotebook.Tab", background="#241a36",
                        foreground=MUTED, padding=(18, 8),
                        font=("Segoe UI", 9, "bold"))
        style.map("Admin.TNotebook.Tab",
                  background=[("selected", "#3a2b52")],
                  foreground=[("selected", "#ffb3f0")])
        notebook = ttk.Notebook(win, style="Admin.TNotebook")
        notebook.pack(fill="both", expand=True, padx=10, pady=(0, 8))
        admin_tab = tk.Frame(notebook, bg="#120d1c")
        owner_tab = tk.Frame(notebook, bg="#120d1c")
        notebook.add(admin_tab, text=" ADMIN ")
        notebook.add(owner_tab, text=" OWNER ")

        def make_scroll(parent):
            wrap = tk.Frame(parent, bg="#120d1c")
            wrap.pack(fill="both", expand=True, padx=4, pady=4)
            canvas = tk.Canvas(wrap, bg="#120d1c", highlightthickness=0)
            scrollbar = ttk.Scrollbar(wrap, orient="vertical",
                                      command=canvas.yview)
            body = tk.Frame(canvas, bg="#120d1c")
            body_id = canvas.create_window((0, 0), window=body, anchor="nw")
            canvas.configure(yscrollcommand=scrollbar.set)
            canvas.pack(side="left", fill="both", expand=True)
            scrollbar.pack(side="right", fill="y")
            body.bind(
                "<Configure>",
                lambda e: canvas.configure(scrollregion=canvas.bbox("all")))
            canvas.bind(
                "<Configure>",
                lambda e: canvas.itemconfigure(body_id, width=e.width))
            return body, canvas

        body, admin_canvas = make_scroll(admin_tab)
        self._admin_canvas = admin_canvas

        def on_wheel(event):
            try:
                current = notebook.index(notebook.select())
            except tk.TclError:
                return
            canvas = (getattr(self, "_owner_canvas", None)
                      if current == 1 else admin_canvas)
            if canvas is not None:
                try:
                    canvas.yview_scroll(int(-event.delta / 120), "units")
                except tk.TclError:
                    pass

        win.bind("<MouseWheel>", on_wheel)

        def btn(parent, text, cmd, width=10):
            return tk.Button(parent, text=text, font=("Segoe UI", 9, "bold"), bd=0,
                             padx=8, pady=6, bg="#3a2b52", fg=TEXT, cursor="hand2",
                             activebackground="#4d3a6e", activeforeground=TEXT,
                             command=cmd, width=width)

        def section(text):
            tk.Label(body, text=text, font=("Segoe UI", 9, "bold"),
                     bg="#120d1c", fg="#ff8fd8", anchor="w").pack(
                fill="x", pady=(10, 2))

        def field_row(label, attr, button_text, command, default=""):
            row = tk.Frame(body, bg="#120d1c")
            row.pack(fill="x", pady=(2, 2))
            tk.Label(row, text=label, font=("Segoe UI", 9),
                     bg="#120d1c", fg=MUTED, width=12, anchor="w").pack(side="left")
            entry = tk.Entry(row, font=("Segoe UI", 10), bg=PANEL, fg=TEXT,
                             insertbackground=TEXT, bd=0, relief="flat")
            entry.pack(side="left", fill="x", expand=True, ipady=5, padx=(0, 6))
            if default:
                entry.insert(0, default)
            setattr(self, attr, entry)
            btn(row, button_text, command, 13).pack(side="left")
            return entry

        section("LUCK POINTS")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(2, 2))
        for amount, label in ((1_000, "+1K"), (1_000_000, "+1M"),
                              (1_000_000_000, "+1B"), (10 ** 12, "+1T")):
            btn(row, label, lambda a=amount: self.admin_lp(a), 8).pack(
                side="left", padx=(0, 5))
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(2, 2))
        for amount, label in ((10 ** 100, "+1e100"), (10 ** 1_000, "+1e1K")):
            btn(row, label, lambda a=amount: self.admin_lp(a), 10).pack(
                side="left", padx=(0, 5))
        field_row("Set LP", "admin_lp_entry", "SET", self.admin_set_lp)
        field_row("Set total LP", "admin_total_entry", "SET", self.admin_set_total_lp)

        section("LUCK & STATS")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(2, 2))
        btn(row, "+1 Luck Lv", lambda: self.admin_luck(1), 10).pack(
            side="left", padx=(0, 5))
        btn(row, "+10 Luck", lambda: self.admin_luck(10), 9).pack(
            side="left", padx=(0, 5))
        btn(row, "+100 Luck", lambda: self.admin_luck(100), 10).pack(side="left")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(2, 2))
        btn(row, "+1 Rebirth", lambda: self.admin_rebirth(1), 10).pack(
            side="left", padx=(0, 5))
        btn(row, "+10 Rebirth", lambda: self.admin_rebirth(10), 10).pack(
            side="left", padx=(0, 5))
        btn(row, "+100 Rebirth", lambda: self.admin_rebirth(100), 11).pack(side="left")
        field_row("Set luck Lv", "admin_luck_entry", "SET", self.admin_set_luck)
        field_row("Set rebirths", "admin_rebirth_entry", "SET", self.admin_set_rebirths)
        field_row("Set rolls", "admin_rolls_entry", "SET", self.admin_set_rolls)
        field_row("Set best roll", "admin_best_entry", "SET", self.admin_set_best)
        field_row("All upgrades", "admin_upgrades_entry", "SET",
                  self.admin_set_all_upgrades)
        btn(body, "Unlock Fast + Auto", self.admin_unlock, 26).pack(
            fill="x", pady=(5, 2))
        btn(body, "DISCOVER ALL TIERS", self.admin_discover_all, 26).pack(
            fill="x", pady=(2, 2))

        section("PLAYER & LEADERBOARD")
        field_row("Name", "admin_name_entry", "SAVE", self.admin_set_username,
                  self.state.get("username", "Player"))
        btn(body, "CLEAR LEADERBOARD", self.admin_clear_leaderboard, 26).pack(
            fill="x", pady=(3, 2))

        section("WORLD BOARD & SEASON")
        tk.Label(body, text=season_banner(), font=("Segoe UI", 8, "bold"),
                 bg="#120d1c", fg=ACCENT, anchor="w").pack(fill="x")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(3, 2))
        btn(row, "REFRESH", self.admin_refresh_world, 8).pack(
            side="left", padx=(0, 5))
        btn(row, "PUBLIC ON/OFF", self.admin_toggle_public, 13).pack(
            side="left", padx=(0, 5))
        btn(row, "REMOVE MY ENTRY", self.admin_remove_world_entry, 15).pack(
            side="left")
        btn(body, "REPUBLISH BEST", self.admin_republish_best, 26).pack(
            fill="x", pady=(2, 2))
        tk.Label(
            body,
            text=("Global cloud saves and every-player resets are owner tools. "
                  "Open the OWNER tab and enter the owner password."),
            font=("Segoe UI", 8), bg="#120d1c", fg=MUTED, anchor="w",
            justify="left", wraplength=480,
        ).pack(fill="x", pady=(0, 2))

        section("TOOLS")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(2, 2))
        btn(row, "SAVE NOW", self.admin_save_now, 11).pack(
            side="left", padx=(0, 5))
        btn(row, "BACKUP SAVE", self.admin_backup_save, 12).pack(
            side="left", padx=(0, 5))
        btn(row, "OPEN FOLDER", self.admin_open_folder, 12).pack(side="left")
        btn(body, "CLEAR RECENT FEED", self.admin_clear_feed, 26).pack(
            fill="x", pady=(2, 2))

        section("FORCE NEXT ROLL")
        tk.Label(body, text="Accepts 22000000000000000000, 22Qi, 1.5Qa or 1e10000",
                 font=("Segoe UI", 8), bg="#120d1c", fg=MUTED,
                 anchor="w").pack(fill="x")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(3, 3))
        self.admin_force_entry = tk.Entry(row, font=("Segoe UI", 10), bg=PANEL,
                                          fg=TEXT, insertbackground=TEXT,
                                          width=16, bd=0, relief="flat")
        self.admin_force_entry.pack(side="left", fill="x", expand=True,
                                    ipady=5, padx=(0, 6))
        btn(row, "FORCE", self.admin_force, 9).pack(side="left", padx=(0, 5))
        btn(row, "CLEAR", self.admin_clear_force, 9).pack(side="left")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(0, 3))
        for exponent, label in ((12, "1e12"), (100, "1e100"),
                                (1_000, "1e1K"), (10_000, "1e10K")):
            btn(row, label,
                lambda power=exponent: self.admin_force_preset(power), 7).pack(
                side="left", padx=(0, 5))

        section("FORCE NEXT ROLL EFFECTS")
        tk.Label(
            body,
            text=("Arm a cinematic critical hit or a ×100 jackpot for the next "
                  "roll. Effects disarm automatically after that roll."),
            font=("Segoe UI", 8), bg="#120d1c", fg=MUTED, anchor="w",
            justify="left", wraplength=480).pack(fill="x")
        row = tk.Frame(body, bg="#120d1c")
        row.pack(fill="x", pady=(3, 3))
        self.admin_force_crit_btn = btn(
            row, "FORCE CRIT", self.admin_toggle_force_crit, 14)
        self.admin_force_crit_btn.pack(side="left", padx=(0, 5))
        self.admin_force_jackpot_btn = btn(
            row, "FORCE JACKPOT", self.admin_toggle_force_jackpot, 15)
        self.admin_force_jackpot_btn.pack(side="left")
        self._refresh_force_buttons()

        btn(body, "MAX ALL UPGRADES", self.admin_max_all, 26).pack(
            fill="x", pady=(16, 5))

        # Owner tools live in a separate tab. The admin key never unlocks them.
        owner_lock = tk.Frame(owner_tab, bg="#120d1c")
        owner_content = tk.Frame(owner_tab, bg="#120d1c")
        self._owner_lock_frame = owner_lock
        self._owner_content_frame = owner_content

        lock_inner = tk.Frame(owner_lock, bg="#120d1c")
        lock_inner.pack(fill="both", expand=True, padx=28, pady=28)
        tk.Label(lock_inner, text="🔒 OWNER TOOLS LOCKED",
                 font=("Segoe UI", 14, "bold"), bg="#120d1c",
                 fg="#ffb3c1").pack(pady=(10, 8))
        tk.Label(
            lock_inner,
            text=("The OWNER tab contains the cloud save manager and every "
                  "global reset. Enter the owner password from\n"
                  "roll_for_luck_owner_password.txt to unlock it."),
            font=("Segoe UI", 9), bg="#120d1c", fg=MUTED,
            wraplength=460, justify="center").pack(pady=(0, 16))
        tk.Button(
            lock_inner, text="🔑 UNLOCK OWNER TOOLS",
            font=("Segoe UI", 10, "bold"), bd=0, padx=14, pady=9,
            bg="#7a5a12", fg="#ffe89a", cursor="hand2",
            activebackground="#9c7718", activeforeground="#ffffff",
            command=self._prompt_owner_password).pack()

        owner_body, owner_canvas = make_scroll(owner_content)
        self._owner_canvas = owner_canvas

        def owner_section(text):
            tk.Label(owner_body, text=text, font=("Segoe UI", 9, "bold"),
                     bg="#120d1c", fg="#ff8fd8", anchor="w").pack(
                fill="x", pady=(10, 2))

        owner_section("OWNER TOOLS")
        tk.Label(
            owner_body,
            text=("These controls affect every player. They are available only "
                  "after the local owner password is entered."),
            font=("Segoe UI", 8), bg="#120d1c", fg=MUTED, anchor="w",
            justify="left", wraplength=480,
        ).pack(fill="x")

        owner_section("PRIVATE CLOUD SAVES")
        tk.Label(
            owner_body,
            text=(self._cloud_status or "Full saves sync automatically."),
            font=("Segoe UI", 8), bg="#120d1c", fg=MUTED, anchor="w",
            justify="left", wraplength=480).pack(fill="x", pady=(1, 2))
        btn(owner_body, "MANAGE CLOUD SAVES", self._cloud_open_manager, 26).pack(
            fill="x", pady=(2, 2))
        tk.Label(
            owner_body,
            text=("View every player's JSON, edit or delete a save, and sync "
                  "your own save immediately. Cloud records are private and "
                  "never appear on the public board."),
            font=("Segoe UI", 8), bg="#120d1c", fg=MUTED, anchor="w",
            justify="left", wraplength=480,
        ).pack(fill="x", pady=(0, 2))

        owner_section("DANGER ZONE")
        clear_all = tk.Button(
            owner_body, text="☠ RESET ALL PLAYERS — EVERYWHERE",
            font=("Segoe UI", 9, "bold"), bd=0, padx=8, pady=7,
            bg="#5a2436", fg="#ffb3c1", cursor="hand2",
            activebackground="#7a3048", activeforeground="#ffffff",
            command=self.admin_reset_all_players)
        clear_all.pack(fill="x", pady=(2, 3))
        tk.Label(
            owner_body,
            text=("Wipes local progress, every online cloud save and the "
                  "world board. Names are kept. Other players reset when "
                  "they next sync."),
            font=("Segoe UI", 8), bg="#120d1c", fg=MUTED, anchor="w",
            justify="left", wraplength=480,
        ).pack(fill="x", pady=(0, 4))

        force = tk.Button(
            owner_body, text="☠ FORCE RESET (KEEP NAME)",
            font=("Segoe UI", 10, "bold"), bd=0, padx=10, pady=9,
            bg="#7a1f32", fg="#ffd9e2", cursor="hand2",
            activebackground="#a12b45", activeforeground="#ffffff",
            command=self.owner_force_reset,
        )
        force.pack(fill="x", pady=(5, 4))
        tk.Label(
            owner_body,
            text=("Returns LP, upgrades, rebirths, index, rolls, best and the "
                  "personal board to zero. The player name is kept."),
            font=("Segoe UI", 8), bg="#120d1c", fg=MUTED, anchor="w",
            justify="left", wraplength=480,
        ).pack(fill="x", pady=(0, 4))

        btn(owner_body, "LOCK OWNER TOOLS", self._lock_owner_tools, 26).pack(
            fill="x", pady=(8, 4))

        footer = tk.Frame(win, bg="#120d1c")
        footer.pack(fill="x", padx=14, pady=(0, 10))
        tk.Button(
            footer, text="CLOSE", font=("Segoe UI", 10, "bold"), bd=0,
            padx=10, pady=8, bg="#3a2b52", fg=TEXT, cursor="hand2",
            activebackground="#4d3a6e", activeforeground=TEXT,
            command=self.close_admin).pack(fill="x")

        if self._owner_unlocked:
            owner_content.pack(fill="both", expand=True)
        else:
            owner_lock.pack(fill="both", expand=True)

        win.protocol("WM_DELETE_WINDOW", self.close_admin)
        self._admin_refresh_status()

    def _admin_refresh_status(self):
        if self._admin_win is None:
            return
        try:
            if not self._admin_win.winfo_exists():
                return
            forced = (fmt_number(self._force_next)
                      if self._force_next is not None else "random")
            effects = []
            if self._force_crit:
                effects.append("CRIT")
            if self._force_jackpot:
                effects.append("×100")
            effect_text = ("  ·  " + " + ".join(effects)) if effects else ""
            flag = "  ·  🚫 DISQUALIFIED" if self.state.get("admin_used") else ""
            self.admin_status.configure(
                text=(f"LP {fmt_number(self.state['lp'])}   ·   luck curve "
                      f"{self.luck_curve():.2f}   ·   rebirths "
                      f"{fmt_number(self.state['rebirths'])}   ·   next roll: "
                      f"{forced}{effect_text}{flag}"))
        except tk.TclError:
            pass

    def _admin_apply(self, disqualify=True):
        if disqualify:
            if not self.state.get("admin_used"):
                key = (self.state.get("public_key")
                       or self.state.get("public_name") or "")
                if key:
                    self._public_delete_async(key)
                self.state["public_best"] = 0
                self.state["public_name"] = ""
                self.state["public_key"] = ""
                self._public_name_conflict = False
                self._public_dirty = False
            self.state["admin_used"] = True
        self._dirty = True
        self._refresh_all()
        self._admin_refresh_status()
        self.save_state()

    def _admin_entry_number(self, entry, label="number"):
        try:
            return parse_number(entry.get())
        except (AttributeError, ValueError):
            messagebox.showinfo(
                "Admin", f"Enter a whole {label}, e.g. 1500000, 1.5M or 22Qi.")
            return None

    def admin_lp(self, amount):
        self.state["lp"] += int(amount)
        self._admin_apply()

    def admin_set_lp(self):
        value = self._admin_entry_number(self.admin_lp_entry, "LP amount")
        if value is None:
            return
        self.state["lp"] = max(0, value)
        self._admin_apply()

    def admin_set_total_lp(self):
        value = self._admin_entry_number(self.admin_total_entry, "total LP amount")
        if value is None:
            return
        self.state["total_lp"] = max(0, value)
        self._admin_apply()

    def admin_luck(self, amount):
        self.state["upgrades"]["luck"] += int(amount)
        self._admin_apply()

    def admin_set_luck(self):
        value = self._admin_entry_number(self.admin_luck_entry, "luck level")
        if value is None:
            return
        self.state["upgrades"]["luck"] = max(0, value)
        self._admin_apply()

    def admin_rebirth(self, amount):
        self.state["rebirths"] += int(amount)
        self._admin_apply()

    def admin_set_rebirths(self):
        value = self._admin_entry_number(self.admin_rebirth_entry, "rebirth count")
        if value is None:
            return
        self.state["rebirths"] = max(0, value)
        self._admin_apply()

    def admin_set_rolls(self):
        value = self._admin_entry_number(self.admin_rolls_entry, "roll count")
        if value is None:
            return
        self.state["rolls"] = max(0, value)
        self._admin_apply()

    def admin_set_best(self):
        value = self._admin_entry_number(self.admin_best_entry, "best roll")
        if value is None:
            return
        self.state["best"] = max(0, value)
        self._admin_apply()

    def admin_set_username(self):
        try:
            raw = self.admin_name_entry.get()
        except (AttributeError, tk.TclError):
            return
        name = public_safe_name(raw)
        old_name = self.state.get("username", "Player")
        if name != old_name:
            if self._public_name_is_taken(name):
                messagebox.showerror(
                    "Name already taken",
                    f"“{name}” is already on the world leaderboard.\n\n"
                    "Choose a unique player name.",
                    parent=self._admin_win or self.root,
                )
                return
            published_key = (self.state.get("public_key")
                             or self.state.get("public_name") or "")
            if published_key:
                self._public_delete_async(published_key)
            self.state["public_best"] = 0
            self.state["public_name"] = ""
            self.state["public_key"] = ""
            self._public_name_conflict = False
            self._public_mark_dirty()
        self.state["username"] = name
        self._admin_apply(disqualify=False)

    def admin_clear_leaderboard(self):
        self.state["leaderboard"] = []
        self._admin_apply(disqualify=False)

    def admin_set_all_upgrades(self):
        value = self._admin_entry_number(self.admin_upgrades_entry,
                                         "upgrade level")
        if value is None:
            return
        value = max(0, int(value))
        for key in UPGRADE_ORDER:
            cap = UPGRADES[key].get("max")
            self.state["upgrades"][key] = (value if cap is None
                                           else min(value, int(cap)))
        self._admin_apply()

    def admin_discover_all(self):
        for tier in TIERS:
            cell = self.state["index"].setdefault(
                tier["name"], {"count": 0, "best": 0})
            cell["count"] = max(1, _coerce_int(cell.get("count", 0)))
            best = _coerce_number(cell.get("best", 0))
            cell["best"] = max(best, tier["lo"])
        self._admin_apply()

    def admin_clear_feed(self):
        self.feed.clear()
        self._render_feed()
        self._dirty = True
        self.save_state()
        self._admin_refresh_status()

    def admin_toggle_public(self):
        self.state["public_on"] = not bool(self.state.get("public_on", True))
        if self.state["public_on"]:
            self._public_mark_dirty()
            self._request_public_board(force=True)
        else:
            self._public_dirty = False
        self._admin_apply(disqualify=False)

    def admin_remove_world_entry(self):
        key = str(self.state.get("public_key")
                  or self.state.get("public_name") or "")
        if key:
            self._public_delete_async(key)
        self.state["public_best"] = 0
        self.state["public_name"] = ""
        self.state["public_key"] = ""
        self.state["public_on"] = False
        self._public_name_conflict = False
        self._public_dirty = False
        self._public_publish_error = ""
        self._admin_apply(disqualify=False)

    def admin_republish_best(self):
        if self.state.get("admin_used"):
            messagebox.showinfo(
                "World board",
                "This save is disqualified because admin cheats were used.\n\n"
                "Use a clean save to appear on the world board.",
                parent=self._admin_win or self.root)
            return
        if _coerce_number(self.state.get("best", 0)) <= 0:
            messagebox.showinfo(
                "World board",
                "Roll at least once before publishing.",
                parent=self._admin_win or self.root)
            return
        old_key = str(self.state.get("public_key")
                      or self.state.get("public_name") or "")
        if old_key:
            self._public_delete_async(old_key)
        self.state["public_on"] = True
        self.state["public_best"] = 0
        self.state["public_name"] = ""
        self.state["public_key"] = ""
        self._public_name_conflict = False
        self._public_dirty = True
        self._public_last_fetch = 0.0
        self._request_public_board(force=True)
        self._admin_apply(disqualify=False)

    def admin_reset_all_players(self):
        """Owner reset: local, cloud and world progress for every player."""
        if self._applying_global_reset:
            return
        if not self._owner_unlocked and not self._prompt_owner_password():
            return
        if not PUBLIC_BOARD_ENABLED and not self._cloud_available():
            messagebox.showinfo(
                "Reset all players",
                "Online boards and cloud saves are disabled in this build.",
                parent=self._admin_win or self.root)
            return
        if not messagebox.askyesno(
                "Reset all players",
                "Reset EVERY player's progress everywhere?\n\n"
                "Your local save, every online cloud save, and the entire "
                "world leaderboard will be wiped. Names are kept.\n\n"
                "Other players reset automatically when they next sync. "
                "This cannot be undone.",
                parent=self._admin_win or self.root):
            return
        epoch = max(int(time.time()),
                    _coerce_int(self.state.get("last_reset_epoch", 0)) + 1)
        nonce = secrets.token_hex(8)
        self._wipe_progress(reset_epoch=epoch)
        board_started = self._clear_world_board(epoch, nonce)
        cloud_started = self._cloud_reset_async(epoch, nonce)
        self._admin_refresh_status()
        self._cloud_manager_set_status(
            "Resetting everyone..." if (board_started or cloud_started)
            else "Local reset complete", MUTED)

    def admin_refresh_board(self):
        self._public_last_fetch = 0.0
        self._request_public_board(force=True)
        self._admin_refresh_status()

    def admin_refresh_world(self):
        self.admin_refresh_board()

    def admin_save_now(self):
        self.save_state()
        self._admin_refresh_status()

    def admin_backup_save(self):
        folder = os.path.dirname(os.path.abspath(SAVE_PATH))
        stamp = time.strftime("%Y%m%d-%H%M%S")
        target = os.path.join(folder, f"roll_for_luck_save_backup_{stamp}.json")
        try:
            with open(SAVE_PATH, "rb") as src:
                payload = src.read()
            with open(target, "wb") as dst:
                dst.write(payload)
        except OSError as exc:
            messagebox.showerror("Backup save", str(exc)[:300],
                                 parent=self._admin_win or self.root)
            return
        messagebox.showinfo("Backup save",
                            "Backup created:\n\n" + target,
                            parent=self._admin_win or self.root)

    def admin_open_folder(self):
        folder = os.path.dirname(os.path.abspath(SAVE_PATH))
        try:
            if os.name == "nt":
                os.startfile(folder)
            else:
                subprocess.Popen(["xdg-open", folder])
        except Exception as exc:
            messagebox.showerror("Save folder", str(exc)[:300],
                                 parent=self._admin_win or self.root)

    def admin_unlock(self):
        self.state["upgrades"]["fastroll"] = 1
        self.state["upgrades"]["autoroll"] = 1
        self.state["upgrades"]["autospeed"] = max(5, self.state["upgrades"]["autospeed"])
        self.state["auto_on"] = True
        self._admin_apply()

    def admin_max_all(self):
        for key in UPGRADE_ORDER:
            spec = UPGRADES[key]
            if spec["max"] is not None:
                self.state["upgrades"][key] = spec["max"]
            else:
                self.state["upgrades"][key] = max(15, self.state["upgrades"][key])
        self._admin_apply()

    def admin_force(self):
        try:
            value = parse_number(self.admin_force_entry.get())
        except ValueError:
            messagebox.showinfo(
                "Admin", "Enter a whole number, e.g. 22000000000000000000 or 22Qi.")
            return
        self._force_next = max(1, value)
        self._admin_apply()

    def admin_force_preset(self, exponent):
        try:
            self._force_next = parse_number(f"1e{exponent}")
        except ValueError:
            return
        self._admin_apply()

    def admin_clear_force(self):
        self._force_next = None
        self._force_crit = False
        self._force_jackpot = False
        self._refresh_force_buttons()
        self._admin_refresh_status()

    def admin_toggle_force_crit(self):
        self._force_crit = not self._force_crit
        if self._force_crit:
            self._force_jackpot = False
            self._play_sfx("tier")
        self._refresh_force_buttons()
        self._admin_apply()

    def admin_toggle_force_jackpot(self):
        self._force_jackpot = not self._force_jackpot
        if self._force_jackpot:
            self._force_crit = False
            self._play_sfx("jackpot")
        self._refresh_force_buttons()
        self._admin_apply()

    def _refresh_force_buttons(self):
        crit = getattr(self, "admin_force_crit_btn", None)
        jack = getattr(self, "admin_force_jackpot_btn", None)
        try:
            if crit is not None and crit.winfo_exists():
                crit.configure(
                    text="CRIT ARMED ✓" if self._force_crit else "FORCE CRIT",
                    bg="#7a5a12" if self._force_crit else "#3a2b52",
                    fg="#ffe89a" if self._force_crit else TEXT,
                    activebackground="#9c7718" if self._force_crit else "#4d3a6e")
            if jack is not None and jack.winfo_exists():
                jack.configure(
                    text="×100 ARMED ✓" if self._force_jackpot else "FORCE JACKPOT",
                    bg="#7a1f32" if self._force_jackpot else "#3a2b52",
                    fg="#ffd9e2" if self._force_jackpot else TEXT,
                    activebackground="#a12b45" if self._force_jackpot else "#4d3a6e")
        except tk.TclError:
            pass

    # ---------------------------------------------------------------- looping
    def toggle_fast(self):
        if self.state["upgrades"]["fastroll"] <= 0:
            messagebox.showinfo(
                "Fast Roll locked",
                "Buy the ⚡ Fast Roll upgrade in the Upgrades tab to unlock fast rolls.",
            )
            return
        self.state["fast"] = not self.state["fast"]
        self._dirty = True
        self._update_fast_button()
        self._update_settings_buttons()

    def _update_fast_button(self):
        unlocked = self.state["upgrades"]["fastroll"] > 0
        on = unlocked and self.state["fast"]
        if not unlocked:
            self.fast_btn.configure(text="🔒 FAST", fg=DIM, bg=PANEL)
        else:
            self.fast_btn.configure(
                text="⚡ FAST: ON" if on else "⚡ FAST: OFF",
                fg=ACCENT if on else MUTED,
                bg="#2c2f1e" if on else PANEL,
            )

    def toggle_auto(self):
        if self.state["upgrades"]["autoroll"] <= 0:
            messagebox.showinfo(
                "Auto Roller locked",
                "Buy the ⚡ Auto Roller upgrade in the Upgrades tab to unlock auto rolls.",
            )
            return
        self.state["auto_on"] = not self.state["auto_on"]
        self._last_auto = time.perf_counter()
        self._dirty = True
        self._update_auto_button()

    def _update_auto_button(self):
        unlocked = self.state["upgrades"]["autoroll"] > 0
        on = unlocked and self.state["auto_on"]
        if not unlocked:
            self.auto_btn.configure(text="🔒 AUTO", fg=DIM, bg=PANEL)
        else:
            self.auto_btn.configure(
                text="⚡ AUTO: ON" if on else "⚡ AUTO: OFF",
                fg=ACCENT if on else MUTED,
                bg="#2c2f1e" if on else PANEL,
            )

    def _auto_tick(self):
        try:
            interval = self._auto_interval()
            now = time.perf_counter()
            if (interval is not None and self.state["auto_on"]
                    and not self._scene_active
                    and self._star_intro_job is None
                    and now >= self._suppress_auto_until):
                if now - self._last_auto >= interval:
                    self._last_auto = now
                    self._auto_roll()
        except tk.TclError:
            return
        try:
            self.root.after(150, self._auto_tick)
        except tk.TclError:
            pass

    def _auto_roll(self):
        self._play_sfx(random.choice(("roll", "roll2", "roll3")))
        self._bump_combo()
        forced_effect = self._force_crit or self._force_jackpot
        count = 1 if self._force_next is not None else 1 + self.state["upgrades"]["multi"]
        results = [self._roll_one(auto=True) for _ in range(count)]
        self._clear_forced_effects()
        self._apply_results(results)
        best = max(results, key=lambda r: (r["val"], bool(r.get("jackpot")),
                                           r["crit"]))
        fast_ready = (self.state["fast"] and self.state["upgrades"]["fastroll"] > 0
                      and not forced_effect)
        if fast_ready:
            self._reveal(best)
        else:
            self._start_scene(best, results)

    def _tick(self):
        try:
            self._drain_net_queue()
            self._refresh_stats()
            self._update_lp_badges()
            self._sync_music_track()
            if self._chosen_tab == "upgrades":
                self._refresh_upgrade_cards()
            now = time.time()
            self._public_tick(now)
            self._cloud_tick(now)
            self._update_tick(now)
            if self._dirty and now - self._last_save > 1.5:
                self.save_state()
        except tk.TclError:
            return
        except Exception:
            # A single bad frame must never stop the heartbeat: leaderboard
            # refresh, auto-roll and autosave all depend on it rescheduling.
            pass
        finally:
            try:
                self.root.after(400, self._tick)
            except tk.TclError:
                pass

    def on_close(self):
        self._audio_closing = True
        self.save_state()
        if getattr(self, "_audio", None) is not None:
            try:
                self._audio.close()
            except Exception:
                pass
        self.root.destroy()


def _relaunch_without_console():
    """On Windows, restart under pythonw.exe so no console window stays open."""
    if sys.platform != "win32" or os.environ.get("RFL_RELAUNCHED") == "1":
        return False
    if not sys.executable.lower().endswith("python.exe"):
        return False
    pythonw = os.path.join(os.path.dirname(sys.executable), "pythonw.exe")
    if not os.path.exists(pythonw):
        return False
    env = dict(os.environ)
    env["RFL_RELAUNCHED"] = "1"
    flags = getattr(subprocess, "CREATE_NO_WINDOW", 0)
    try:
        subprocess.Popen([pythonw, os.path.abspath(__file__)], env=env,
                         creationflags=flags, close_fds=True)
    except OSError:
        return False
    return True


def main():
    if _relaunch_without_console():
        return
    root = tk.Tk()
    RollForLuck(root)
    root.mainloop()


if __name__ == "__main__":
    main()
