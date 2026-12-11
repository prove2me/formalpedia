-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.regime3_f_increasing_threshold
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:13:36.133563+00:00
-- url     : https://prove2.me/submissions/a7c0f492-7b66-4e71-9874-822c0989bd24

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    let a : Int := 196349
    let S : Int := 1000000
    let y2 : Int := 8246 * 8246
    let Y : Int := 100000000
    (4 * a * S * y2 * Y + 3 * a * a * Y * Y) < (4 * S * S - 4 * a * S + a * a) * y2 * y2 := by
  decide
