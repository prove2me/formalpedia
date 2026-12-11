-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.regime3_g_increasing_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:13:52.810391+00:00
-- url     : https://prove2.me/submissions/50b304be-474e-4cf0-a856-a8902cc5e2b6

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    (50000000 : Int) < 8246 * 8246 := by
  decide
