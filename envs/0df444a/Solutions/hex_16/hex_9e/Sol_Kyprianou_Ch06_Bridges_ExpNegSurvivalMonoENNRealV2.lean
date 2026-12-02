-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ExpNegSurvivalMonoENNRealV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:49:30.648302+00:00
-- url     : https://prove2.me/submissions/7a0bd4f1-ca41-434c-be65-64cfb36dec35

import Mathlib.Analysis.Complex.Exponential
open ENNReal
set_option autoImplicit false

theorem solution (q s t : Real) (hq : 0 <= q) (hst : s <= t) :
    ENNReal.ofReal (Real.exp (-(q * t))) <= ENNReal.ofReal (Real.exp (-(q * s))) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  have h : q * s <= q * t := mul_le_mul_of_nonneg_left hst hq
  linarith
