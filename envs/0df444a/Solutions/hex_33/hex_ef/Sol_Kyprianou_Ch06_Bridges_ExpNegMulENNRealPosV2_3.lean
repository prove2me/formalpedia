-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ExpNegMulENNRealPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:02.741374+00:00
-- url     : https://prove2.me/submissions/7d271216-1f67-4fea-b65e-488c9d98689d

import Mathlib.Analysis.Complex.Exponential
open ENNReal
set_option autoImplicit false
theorem solution
    (q t : Real) : 0 < ENNReal.ofReal (Real.exp (-(q * t))) := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
