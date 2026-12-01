-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.excursionSurvivalAtZeroV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T02:35:16.668036+00:00
-- url     : https://prove2.me/submissions/a5e18329-303a-4b0a-a607-9adb78234105

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.SetSemiring
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (q : Real) : ENNReal.ofReal (Real.exp (-q * ((0 : NNReal) : Real))) = 1 := by
  have h0 : ((0 : NNReal) : Real) = 0 := NNReal.coe_zero
  rw [h0, mul_zero, Real.exp_zero]
  exact ENNReal.ofReal_one
