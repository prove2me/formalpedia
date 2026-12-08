-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.TailZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:39.218877+00:00
-- url     : https://prove2.me/submissions/0cb3d654-be72-463a-ab39-efa5892d25d0

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a : NNReal) : 0 ≤ a := by 
  first | exact le_rfl | exact bot_le | exact le_top
