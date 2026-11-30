-- Prove2me | solution 1 for Kyprianou.Ch05.zeroWeightedJumpOfConcentratedFibreV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:37:41.998695+00:00
-- url     : https://prove2.me/submissions/ad249d8d-9f32-4350-8d51-26f39aaa571c

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Probability.ConditionalProbability
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Classical
set_option autoImplicit false

theorem solution
    {E : Type} [MeasurableSpace E] (μ : Measure (ℝ × E)) (q : E → ℝ)
    (t : ℝ) (e : E) (hzero : q e = 0)
    (hsupport : μ ({t} ×ˢ {y : E | 0 < q y}) = 0)
    (f : NNReal → ℝ) (ht : 0 < t)
    (hjump : f t.toNNReal - Function.leftLim f t.toNNReal =
      (∫⁻ z in {t} ×ˢ {y : E | 0 < q y}, ENNReal.ofReal (q z.2) ∂μ).toReal) :
    f t.toNNReal = Function.leftLim f t.toNNReal := by
  rw [Measure.restrict_eq_zero.mpr hsupport,lintegral_zero_measure,ENNReal.toReal_zero] at hjump
  exact sub_eq_zero.mp hjump

