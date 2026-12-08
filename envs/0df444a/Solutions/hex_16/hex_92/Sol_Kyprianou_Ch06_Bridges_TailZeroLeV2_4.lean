-- Prove2me | solution 4 for Kyprianou.Ch06.Bridges.TailZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.235157+00:00
-- url     : https://prove2.me/submissions/0012247d-0f98-44a9-bce6-456d63ee6497

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false
theorem solution
    (a : NNReal) : 0 ≤ a := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
