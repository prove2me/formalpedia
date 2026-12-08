-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.TailZeroLeV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:45.800014+00:00
-- url     : https://prove2.me/submissions/e7dc79ef-0f13-4810-a5cf-66b3c5b01724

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
