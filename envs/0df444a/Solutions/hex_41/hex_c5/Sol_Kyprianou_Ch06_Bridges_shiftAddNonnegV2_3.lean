-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.shiftAddNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:45.951177+00:00
-- url     : https://prove2.me/submissions/3644acd3-ac63-45a1-9f87-27bfd1667d6e

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution (a b : NNReal) : 0 ≤ a + b := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
