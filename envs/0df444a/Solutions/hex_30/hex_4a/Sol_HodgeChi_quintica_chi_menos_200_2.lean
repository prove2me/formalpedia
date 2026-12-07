-- Prove2me | solution 2 for HodgeChi.quintica_chi_menos_200
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:06:04.497528+00:00
-- url     : https://prove2.me/submissions/7802a77d-eeac-47ba-adf8-9ef638722eb6

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution :
    (10 * 5 - 10 * 5 ^ 2 + 5 * 5 ^ 3 - 5 ^ 4 : ℤ) = -200 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
