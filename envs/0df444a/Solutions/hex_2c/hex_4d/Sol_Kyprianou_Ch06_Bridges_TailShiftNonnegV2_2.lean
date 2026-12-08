-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailShiftNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:39.300595+00:00
-- url     : https://prove2.me/submissions/823bf87e-6bf2-4652-a954-48f626361d29

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a s : NNReal) : 0 ≤ a - s := by 
  first | exact le_rfl | exact bot_le | exact le_top
