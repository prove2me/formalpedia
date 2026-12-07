-- Prove2me | solution 2 for HodgeChi.genero_quintica
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:04:06.420483+00:00
-- url     : https://prove2.me/submissions/a9f96262-56eb-4d33-a0fe-065747bc645b

import Mathlib.Tactic
import Definitions.hex_8b.hex_5f.Def_HodgeMathlib
set_option autoImplicit true
open HodgeChi
theorem solution : pg 4 1 = 6 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
