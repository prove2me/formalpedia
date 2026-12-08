-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftLeReflV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:39.099988+00:00
-- url     : https://prove2.me/submissions/153be729-9281-43eb-81f2-b683e19b7973

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (s : NNReal) : s ≤ s := by 
  first | exact le_rfl | exact bot_le | exact le_top
