-- Prove2me | solution 2 for N4Code.colVal_col3
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:08:56.146685+00:00
-- url     : https://prove2.me/submissions/71aba7b1-fd8c-4462-a653-6f729021e829

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
theorem solution : colVal col3 = 3 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
