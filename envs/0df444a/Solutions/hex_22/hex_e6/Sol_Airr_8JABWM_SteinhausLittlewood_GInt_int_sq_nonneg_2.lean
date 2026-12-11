-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.GInt.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:12:40.836215+00:00
-- url     : https://prove2.me/submissions/3c15e98d-c857-4660-a91e-261f107389a4

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution (x : Int) : 0 ≤ x * x := mul_self_nonneg x
