-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ExpNegMulENNRealPosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:04:46.139694+00:00
-- url     : https://prove2.me/submissions/afcd9caa-4e61-4477-a429-09662dfea89f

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
