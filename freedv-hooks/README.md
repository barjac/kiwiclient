# kiwipanadapter with freedv-rade-setup

These two hooks start kiwipanadapter together with FreeDV when FreeDV is
started from a radio's icon (or start script) made by
[freedv-rade-setup](https://github.com/barjac/freedv-rade-build), and stop
it when FreeDV closes.

## Install

Link all three into the radio's hooks folder (RADIO is the radio's folder name
under `~/.config/freedv-rade-setup/`, e.g. `ts-450s`):

    mkdir -p ~/.config/freedv-rade-setup/RADIO/hooks
    ln -s ~/GIT/kiwiclient/freedv-hooks/before-freedv ~/.config/freedv-rade-setup/RADIO/hooks/
    ln -s ~/GIT/kiwiclient/freedv-hooks/after-freedv  ~/.config/freedv-rade-setup/RADIO/hooks/
    ln -s ~/GIT/kiwiclient/freedv-hooks/env           ~/.config/freedv-rade-setup/RADIO/hooks/

Use links, not copies: the hooks find the kiwiclient folder through them,
and a `git pull` here then updates them.

## What they do

- `before-freedv` makes the extra `FDV_PAN` box (the panadapter's own
  audio), then starts `kiwipanadapter.py`. It tells the panadapter the
  radio's RX node (whatever the radio's `links` file feeds into
  `FDV_RX_in`, normally `radio-rx:capture_MONO`) and reads the headset from
  the same file, so `panadapter.conf` needs no sound device names. Its
  output is added to `kiwipanadapter.log` in the radio's folder, under a
  dated header for each start (past about 1 MB the old log moves to
  `kiwipanadapter.log.1`). A panadapter still running is closed first,
  the same way as its close button. The Auto
  passband preset follows the FreeDV build: FDV2 for a RADE V2 build, FDV1
  otherwise (needs freedv-rade-setup from 17 Oct 2026 or later, whose start
  script sets `FREEDV_RADE`; with an older one the saved choice is used).
  Likewise the panadapter follows FreeDV's own rig control setting: when
  FreeDV uses a rigctl server ("Hamlib NET rigctl", here or on another
  computer, any port), the panadapter uses the same address (the start
  script names FreeDV's settings file in `FREEDV_CONF`). When FreeDV drives
  the radio itself, `panadapter.conf`'s `rigctl_host`/`rigctl_port` are used.
- `after-freedv` stops it.
- `restart-panadapter` starts or restarts the panadapter. While FreeDV is
  running it uses the settings the start script gave it: it reads
  `FREEDV_CONF` and `FREEDV_RADE` from the running FreeDV and runs the
  radio's `hooks/before-freedv` again. Without FreeDV it starts the
  panadapter for the radio whose hooks are set up (a list to pick from if
  there are several), with `panadapter.conf`'s own settings (rig control,
  SPK): in Auto if the rig answers on `rigctl_host`/`rigctl_port` (a
  rigctld running by itself and the radio on), so it still follows the
  radio, e.g. on SSB; otherwise in Manual. It isn't snapped below the
  Reporter then: it has a normal title bar, to move it and change its
  height (the width stays full screen), and these are remembered for next
  time. Starting FreeDV later replaces it with one
  in Auto as usual. It isn't linked into the hooks folder. For a "Start panadapter"
  icon on the desktop and in the menu, run once:

      ~/GIT/kiwiclient/freedv-hooks/restart-panadapter --install-icon

  Start the panadapter this way rather than running `kiwipanadapter.py`
  by hand: a hand start doesn't get the radio's RX node, so its RX/SDR
  switch can't select RX unless `panadapter.conf` names that node
  (`radio_capture_device radio-rx:capture_MONO`).
- `env` runs FreeDV under X11 (`GDK_BACKEND=x11`): the panadapter finds the
  Reporter window (`snap_below_title`) with X11 tools, which can't see a
  native Wayland window. Needs freedv-rade-setup from 12 Oct 2026 or later
  (the start script reads `hooks/env`).

## Note

The panadapter's RX/SDR switch moves `FDV_RX_in` between the radio and
`FDV_PAN`. If you save the links in freedv-rade-setup, do it in **RX**
mode, or the saved list loses the radio -> `FDV_RX_in` link.
