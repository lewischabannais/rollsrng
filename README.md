# Roll for Luck

Version **0.2.8** — a single-file dice clicker game for Windows, built with
Python's standard library and Tkinter. Roll for absurd numbers, buy upgrades,
rebirth, fill the index, and climb the worldwide leaderboard.

## Run

```powershell
python roll_for_luck.py
```

On Windows the game relaunches itself under `pythonw.exe`, so no console
window stays open. There are no third-party dependencies.

Progress is stored next to the game in `roll_for_luck_save.json` and mirrored
to a private online save vault. Player names are preserved by every reset,
including the owner force reset, and duplicate names are refused while the
shared board is active. The owner can open the cloud manager to inspect every
player's full JSON save, edit or delete one, and reset every player at once.

## Features

- Rolls go from 1 to effectively infinite values; huge results switch to
  scientific notation and never clamp.
- Multi Roll shows every die side by side and keeps every result in the
  newest-first recent feed. Jackpot dice cycle through a rainbow body, crit
  dice use the Golden Crit gold body, and every Multi Roll level now adds
  +10% LP (1.10x at level 1, +0.10x per upgrade) on top of the extra die.
  Multi Roll costs more to compensate.
- A living start screen: the idle die bobs and tilts, background stars twinkle,
  and the occasional shooting star crosses the sky.
- Dimensional dice with drop shadows, beveled side faces, glossy sheen, and
  squash-and-stretch landings; every die is drawn with a rounded, physical body.
- Animated result text that flies in one letter at a time with alternating
  springy arcs, a landing flash, shaking that scales with rarity, star reveals,
  critical rolls, particles, and an optional Fast mode. The result number,
  star, name, and rarity label are painted directly over the live backdrop, so
  no dark plate covers the scene. Eight star silhouettes
  (classic, sparkle, sunburst, flower, gear, crystal, ringed, comet) can be
  picked by hand or left on AUTO.
- Cinematic critical hits: lightning and rain over a storm sea, a layered
  curling tsunami that smashes the dice, then a golden die descends through a
  pillar of light with god rays and a water-level shockwave. Cinematic ×100
  jackpots: a rumbling volcano erupts with lava bombs, a meteor slams the die
  into the ground with debris and a hit-stop, and the cracked shell rises as a
  rainbow die in a spinning prism of light.
- 821 generated gradient palettes with three color modes:
  - **RANDOM** picks a fresh palette for every roll.
  - **TIER** keeps each rarity's signature colors.
  - **RAINBOW** animates the full spectrum.
- Hard Mode economy: tier rewards are lower, upgrade and rebirth costs are
  much steeper, luck grows more slowly, and crits and jackpots are rarer.
  Combo chains use diminishing returns and cap at +75% LP instead of +200%,
  with a shorter 4-second chain window. A fresh run is a long climb instead
  of a quick sprint.
- 17 permanent upgrades across Core Luck, Automation, Multi & Combo, and
  Prestige. Combo chains, tier floors, critical power, golden crits, jackpots,
  overclocked auto rolls, and rebirth mastery turn a lucky run into a build.
  Costs scale hard and rebirths cost 15M total LP, so progress is a long climb.
- Bulk rebirths, a permanent roll index, and a personal leaderboard.
  Rebirth luck has diminishing returns, so a huge bulk rebirth cannot turn
  normal progress into an instant thousand-digit score.
- Twelve original 44.1 kHz stereo tracks, including four lofi pieces with vinyl
  crackle and rain textures, plus a separate SFX slider, volume mixing, skip,
  and pause controls. Dice rattles, landings, crits, jackpots, rebirths, star
  bursts, and combo ticks all have their own generated sounds. The soundtrack
  is generated locally on first launch and cached in `roll_for_luck_audio/`.
- Shared world leaderboard with five-week seasons and a visible next-reset
  date. Scores published after using admin cheats are disqualified locally,
  while reading the world board remains available.
- Unique player names per season. A name already claimed by another player is
  refused before it can be published.
- Private cloud saves: full save JSONs sync automatically, are never shown on
  the public board, and can be viewed, edited, deleted or globally reset from
  the owner tab of the admin panel.
- Automatic updates from GitHub with a built-in version check. Outdated copies
  can still read the world board, but all world-leaderboard uploads are paused
  until the update is installed. The game warns before downloading, keeps the
  save untouched, and saves a `roll_for_luck.py.bak` backup.
- Six selectable full-canvas backdrops — galaxy, nebula, aurora, starfield,
  retro grid, and deep void — with a galaxy default. Change them any time from
  Settings without touching your save.
- Settings for public sharing, star animation, star style, background, music/SFX
  volume, Fast mode, and more. A combo meter, mini music visualizer, and richer
  particle shapes keep the screen alive between rolls.

## Controls

| Input | Action |
| --- | --- |
| Click **ROLL** | Roll the dice |
| Enter | Roll (while not editing a text field) |
| `Ctrl+Shift+A` | Open the admin panel |

## Admin panel

The admin panel opens with a simple local admin key: `notmypassword123`.
Press `Ctrl+Shift+A` and enter the key. Admin tools include LP presets, stat
editors, bulk upgrades, tier discovery, name and leaderboard tools, world-board
controls, save backups, save-folder shortcuts, and **Force Crit** / **Force
Jackpot** cinematic rolls. The effect disarms automatically after that roll.

The panel has two tabs. **ADMIN** holds the stat and save tools. **OWNER** is
locked until you enter the owner password stored in
`roll_for_luck_owner_password.txt` (generated next to the game on first launch).
The admin key never unlocks owner tools.

Owner tools include the **Manage Cloud Saves** window and every global reset.
The cloud manager lists every player's save by name, shows the full JSON in an
editor, and supports saving changes, deleting a save, syncing your own save
immediately, and resetting all players everywhere. The force reset keeps the
player's name but clears local progress, the entire shared world board, and
every online cloud save. A cloud edit is applied the next time that player
launches the game. A global reset also leaves a reset marker, so running games
wipe their local progress when they next sync.

Cheats mark the save as `admin_used`, which disables future world-board
publishing from that save. Clear, rule-abiding progress is required to appear
on the shared board.

## Leaderboard seasons

Seasons are derived from a fixed UTC anchor, so every copy of the game agrees
on the current season without a server clock. Each season lasts 35 days
(5 weeks); the leaderboard and admin panel show the next reset date.

## Publishing the game

The live repository is
[github.com/lewischabannais/rollsrng](https://github.com/lewischabannais/rollsrng).
To upload the latest changes, run:

```powershell
.\publish.ps1
```

The script tracks `roll_for_luck.py`, `version.json`, `README.md`,
`.gitignore`, and itself. It refuses to publish the save file. Bump
`GAME_VERSION` in the game and `version` in `version.json`
together when publishing an update; the game reads the manifest from `main`. Every update is
committed and pushed to the `main` branch. Routine updates only require Git and
the saved Windows Git credential; GitHub CLI (`gh`) is needed only when the
repository has to be created from scratch.
