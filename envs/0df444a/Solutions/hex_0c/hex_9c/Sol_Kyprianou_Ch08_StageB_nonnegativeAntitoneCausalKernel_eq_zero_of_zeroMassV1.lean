-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegativeAntitoneCausalKernel_eq_zero_of_zeroMassV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:44:03.341704+00:00
-- url     : https://prove2.me/submissions/21839b94-dba6-4e57-81ec-ba564c950c62

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open MeasureTheory Filter Set intervalIntegral ProbabilityTheory Topology
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

theorem solution (K : ℝ → ℝ)
    (hK : Integrable K volume) (hN : ∀ x, 0 ≤ K x)
    (hZ : ∀ x ≤ 0, K x = 0) (hA : AntitoneOn K (Ioi (0 : ℝ)))
    (h0 : (∫ x : ℝ, K x) = 0) :
    K = 0 := by
  funext x
  change K x = 0
  by_cases hx : 0 < x
  · by_contra hne
    have hp : 0 < K x := lt_of_le_of_ne (hN x) (Ne.symm hne)
    have hle : (∫ _ in Ioo (0 : ℝ) x, K x) ≤ ∫ y in Ioo (0 : ℝ) x, K y := by
      refine integral_mono_ae (integrable_const _) hK.integrableOn ?_
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
      exact hA hy.1 hx hy.2.le
    have hu : (∫ y in Ioo (0 : ℝ) x, K y) ≤ ∫ y : ℝ, K y :=
      setIntegral_le_integral hK (Eventually.of_forall hN)
    have hc : (∫ _ in Ioo (0 : ℝ) x, K x) = x * K x := by
      simp [MeasureTheory.integral_const, hx.le]
    rw [h0] at hu
    rw [hc] at hle
    exact (not_lt_of_ge (hle.trans hu)) (mul_pos hx hp)
  · exact hZ x (le_of_not_gt hx)
