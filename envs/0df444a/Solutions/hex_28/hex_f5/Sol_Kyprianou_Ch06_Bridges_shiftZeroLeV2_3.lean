-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:45.740777+00:00
-- url     : https://prove2.me/submissions/0a32289a-a8ef-4edf-80d2-fcf388d995b2

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a : NNReal) : 0 ≤ a := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
