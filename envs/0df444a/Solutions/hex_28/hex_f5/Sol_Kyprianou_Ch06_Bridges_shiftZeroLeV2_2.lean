-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.shiftZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T02:02:38.958583+00:00
-- url     : https://prove2.me/submissions/824f0e86-1b69-43df-89c0-681b6057da11

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : 0 ≤ a := by 
  first | exact le_rfl | exact bot_le | exact le_top
