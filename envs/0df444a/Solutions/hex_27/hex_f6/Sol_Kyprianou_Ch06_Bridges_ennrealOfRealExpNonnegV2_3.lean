-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ennrealOfRealExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:26.354613+00:00
-- url     : https://prove2.me/submissions/f8810921-c45f-49f5-a9f1-b82c01c694b8

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false
open scoped NNReal ENNReal
theorem solution (x : Real) : 0 ≤ ENNReal.ofReal (Real.exp x) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
