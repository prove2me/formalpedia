-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ExpNegMulMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:46:44.311159+00:00
-- url     : https://prove2.me/submissions/c7dd8c96-b3da-4d3c-933e-c0c1a9cfe271

import Mathlib.Analysis.Complex.Exponential
set_option autoImplicit false

theorem solution (q s t : Real) (hq : 0 ≤ q) (hst : s ≤ t) :
    Real.exp (-(q * t)) ≤ Real.exp (-(q * s)) := by
  apply Real.exp_le_exp.mpr
  have h : q * s ≤ q * t := mul_le_mul_of_nonneg_left hst hq
  linarith
