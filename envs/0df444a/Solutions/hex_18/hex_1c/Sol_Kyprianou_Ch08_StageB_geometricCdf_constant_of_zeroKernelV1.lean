-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.geometricCdf_constant_of_zeroKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:39:29.251354+00:00
-- url     : https://prove2.me/submissions/22d59639-30ce-4ea8-bbf4-01d1a84100ac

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

theorem solution
    (κ U : ℝ → ℝ) (m : Measure ℝ) (M : ℕ → Measure ℝ)
    (hκ : κ = 0) (hm : m = Measure.sum M)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n, M (n+1) = (volume.withDensity (fun x => ENNReal.ofReal (κ x))).conv (M n))
    (hU : ∀ x ≥ 0, U x = (m (Iic x)).toReal) :
    ∀ x ≥ 0, U x = 1 := by
  have hν0 : volume.withDensity (fun x => ENNReal.ofReal (κ x)) = 0 := by
    rw [hκ]
    simp only [Pi.zero_apply, ENNReal.ofReal_zero]
    exact withDensity_zero
  have hs (n : ℕ) : M (n+1) = 0 := by
    rw [hMrec, hν0]
    simp
  have hsum : Measure.sum M = M 0 := by
    ext s hs'
    rw [Measure.sum_apply _ hs', tsum_eq_zero_add' ENNReal.summable]
    simp [hs]
  intro x hx
  rw [hU x hx, hm, hsum, hM0, Measure.dirac_apply' _ measurableSet_Iic]
  simp [hx]
