-- Prove2me | solution 1 for Hadamard.cauchy_estimate_iteratedDeriv_at_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T13:21:54.939338+00:00
-- url     : https://prove2.me/submissions/4e145ed0-da1a-479a-a586-0b4d237fe35b

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution
    (g : ℂ → ℂ) {R M : ℝ}
    (hR : 0 < R)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 R))
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖g z‖ ≤ M) :
    ∀ n : ℕ, ‖iteratedDeriv n g 0‖ ≤ (n.factorial : ℝ) * M / R^n := by
  classical
  intro n
  -- Put `R` into `ℝ≥0` to use the standard Cauchy power series on a ball.
  let R' : NNReal := ⟨R, hR.le⟩
  have hg' : DiffContOnCl ℂ g (Metric.ball (0 : ℂ) (R' : ℝ)) := hg
  have hps : HasFPowerSeriesOnBall g (cauchyPowerSeries g 0 (R' : ℝ)) (0 : ℂ) (R' : ENNReal) := by
    simpa [R'] using
      (hg'.hasFPowerSeriesOnBall (c := (0 : ℂ)) (R := R')
        (show (0 : NNReal) < R' from by exact_mod_cast hR))
  -- Relate the power series coefficient to the iterated derivative at `0`.
  have hderiv :
      n.factorial • (cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ)))
        = iteratedDeriv n g 0 := by
    simpa [iteratedDeriv_eq_iteratedFDeriv] using (hps.factorial_smul (y := (1 : ℂ)) n)
  -- Bound the coefficient using `norm_cauchyPowerSeries_le` and the circle bound `hM`.
  have hcoef_le_op :
      ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖
        ≤ ‖cauchyPowerSeries g 0 (R' : ℝ) n‖ := by
    calc
      ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖
          ≤ ‖cauchyPowerSeries g 0 (R' : ℝ) n‖ * ∏ _ : Fin n, ‖(1 : ℂ)‖ :=
        ContinuousMultilinearMap.le_opNorm
          (cauchyPowerSeries g 0 (R' : ℝ) n) fun _ : Fin n => (1 : ℂ)
      _ = ‖cauchyPowerSeries g 0 (R' : ℝ) n‖ := by simp
  have hcont_g : Continuous fun θ : ℝ => g (circleMap (0 : ℂ) R θ) := by
    have hgcont : ContinuousOn g (Metric.closedBall (0 : ℂ) R) := hg.continuousOn_ball
    have hmem : ∀ θ : ℝ, circleMap (0 : ℂ) R θ ∈ Metric.closedBall (0 : ℂ) R := by
      intro θ
      exact circleMap_mem_closedBall (0 : ℂ) hR.le θ
    exact hgcont.comp_continuous (continuous_circleMap (0 : ℂ) R) hmem
  have hcont_norm : Continuous fun θ : ℝ => ‖g (circleMap (0 : ℂ) R θ)‖ := hcont_g.norm
  have hint :
      IntervalIntegrable (fun θ : ℝ => ‖g (circleMap (0 : ℂ) R θ)‖) volume 0 (2 * π) :=
    hcont_norm.intervalIntegrable 0 (2 * π)
  have hconst : IntervalIntegrable (fun _ : ℝ => M) volume 0 (2 * π) := by
    exact intervalIntegrable_const
  have hpoint : (fun θ : ℝ => ‖g (circleMap (0 : ℂ) R θ)‖) ≤ fun _ : ℝ => M := by
    intro θ
    have : circleMap (0 : ℂ) R θ ∈ Metric.sphere (0 : ℂ) R := by
      simpa using (circleMap_mem_sphere (0 : ℂ) hR.le θ)
    exact hM _ this
  have hint_le :
      (∫ θ : ℝ in 0..2 * π, ‖g (circleMap (0 : ℂ) R θ)‖) ≤ ∫ _ : ℝ in 0..2 * π, M := by
    exact intervalIntegral.integral_mono (μ := volume) Real.two_pi_pos.le hint hconst hpoint
  have havg_le : ((2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖g (circleMap (0 : ℂ) R θ)‖) ≤ M := by
    have hmul_le :
        (2 * π)⁻¹ *
            (∫ θ : ℝ in 0..2 * π, ‖g (circleMap (0 : ℂ) R θ)‖) ≤
          (2 * π)⁻¹ * (∫ _ : ℝ in 0..2 * π, M) :=
      mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 Real.two_pi_pos.le)
    have hconst_avg : (2 * π)⁻¹ * (∫ _ : ℝ in 0..2 * π, M) = M := by
      simp [intervalIntegral.integral_const]
      field_simp [Real.two_pi_pos.ne']
    exact hmul_le.trans_eq hconst_avg
  have hpow : |R|⁻¹ ^ n = 1 / R ^ n := by
    simp [abs_of_pos hR, div_eq_mul_inv]
  have hnorm_cps :
      ‖cauchyPowerSeries g 0 R n‖ ≤
        ((2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖g (circleMap (0 : ℂ) R θ)‖) * |R|⁻¹ ^ n := by
    exact norm_cauchyPowerSeries_le g 0 R n
  have hcoef_le : ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖ ≤ M / R ^ n := by
    have hmul :
        ((2 * π)⁻¹ * ∫ θ : ℝ in 0..2 * π, ‖g (circleMap (0 : ℂ) R θ)‖) * |R|⁻¹ ^ n ≤
          M * |R|⁻¹ ^ n :=
      mul_le_mul_of_nonneg_right havg_le (pow_nonneg (inv_nonneg.2 (abs_nonneg R)) _)
    have hstep : ‖cauchyPowerSeries g 0 R n‖ ≤ M * (|R|⁻¹ ^ n) :=
      (hnorm_cps.trans hmul)
    have hdiag :
        ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖ ≤
          ‖cauchyPowerSeries g 0 R n‖ := by
      -- `(R' : ℝ) = R` definitionally.
      change
        ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖ ≤
          ‖cauchyPowerSeries g 0 (R' : ℝ) n‖
      exact hcoef_le_op
    have hfinal :
        ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖ ≤
          M * (|R|⁻¹ ^ n) :=
      hdiag.trans hstep
    calc
      ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖ ≤ M * (|R|⁻¹ ^ n) := hfinal
      _ = M / R ^ n := by simp [hpow, div_eq_mul_inv]
  -- Combine the derivative/coefficient relation with the coefficient bound.
  have hmain :
      ‖iteratedDeriv n g 0‖ ≤
        (n.factorial : ℝ) * ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖ := by
    have : iteratedDeriv n g 0 =
        n.factorial • cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ)) := by
      simpa using hderiv.symm
    rw [this]
    exact
      norm_nsmul_le
        (a := cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))) (n := n.factorial)
  calc
    ‖iteratedDeriv n g 0‖
        ≤ (n.factorial : ℝ) * ‖cauchyPowerSeries g 0 (R' : ℝ) n (fun _ : Fin n => (1 : ℂ))‖ :=
      hmain
    _ ≤ (n.factorial : ℝ) * (M / R ^ n) := by
      exact mul_le_mul_of_nonneg_left hcoef_le (Nat.cast_nonneg _)
    _ = (n.factorial : ℝ) * M / R ^ n := by
      simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
end Hadamard
