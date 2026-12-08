-- Prove2me | solution 4 for Kyprianou.Ch06.Bridges.ennrealOfRealExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.768659+00:00
-- url     : https://prove2.me/submissions/2a5586af-0a96-49a5-b540-e0e5902a687c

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
