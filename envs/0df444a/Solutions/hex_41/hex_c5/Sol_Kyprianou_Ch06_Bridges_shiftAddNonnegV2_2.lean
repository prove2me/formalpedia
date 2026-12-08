-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftAddNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:39.231227+00:00
-- url     : https://prove2.me/submissions/614acef6-62e2-4240-89d4-8de0ce2ebebc

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b : NNReal) : 0 ≤ a + b := by 
  first | exact le_rfl | exact bot_le | exact le_top
