-- Prove2me | Definitions.hex_d5.hex_b0.Def_Chemotaxis_PDE_Interval_IntervalRestartDerivJointContinuity
-- name    : Chemotaxis_PDE_Interval_IntervalRestartDerivJointContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:20.225561+00:00
-- url     : https://prove2.me/theorems/d5b052ed-2da9-5e21-b8a0-3ba3476c9d6d
-- title:
--   Joint continuity of the restarted Neumann time derivative
-- statement:
--   Let $\lambda_n=(n\pi)^2$ and suppose that the real initial coefficients $a_{0,n}$ satisfy $|a_{0,n}|\le M$ for every $n\ge0$, with $M\ge0$. Consider real source coefficients $a_n(\tau)$ under the stated modal $C^1$ time regularity hypothesis. Write $b_n(\tau)=\int_0^\tau e^{-(\tau-s)\lambda_n}a_n(s)\,ds$ for the Duhamel coefficients and $c_n(\tau)=e^{-\tau\lambda_n}a_{0,n}+b_n(\tau)$ for the restarted coefficients. The auxiliary estimates and continuity facts are that $\sum_{n\ge0}\lambda_n e^{-\tau\lambda_n}<\infty$ for every $\tau>0$ and that each Duhamel and homogeneous derivative summand is jointly continuous. The Duhamel derivative series with summands $(a_n(\tau)-\lambda_n b_n(\tau))\cos(n\pi x)$ is jointly continuous on $[0,\infty)\times\mathbb R$. The homogeneous derivative series with summands $-\lambda_n e^{-\tau\lambda_n}a_{0,n}\cos(n\pi x)$ is jointly continuous on $[\varepsilon,\infty)\times\mathbb R$ for every $\varepsilon>0$, and on $(0,\infty)\times\mathbb R$. At every positive time and real $x$, their sum equals the restarted time-derivative field
--   $$
--   \partial_\tau u(\tau,x)=\sum_{n\ge0}\bigl(a_n(\tau)-\lambda_n c_n(\tau)\bigr)\cos(n\pi x).
--   $$
--
--   The decomposition gives joint continuity of the restarted time derivative on $(0,\infty)\times\mathbb R$. Continuity at the restart time is asserted for the Duhamel contribution only.
-- source:
--   Chemotaxis/PDE/Interval/IntervalRestartDerivJointContinuity.lean, lines 34-290, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_d8.hex_cd.Def_Chemotaxis_PDE_Interval_IntervalSourceCoefficientTimeC1
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory Set
open scoped Topology
namespace Chemotaxis.IntervalRestartDerivJointContinuity
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalSourceCoefficientTimeC1
open Chemotaxis.IntervalDomainRegularityBootstrap (reciprocalSquareTerm reciprocalSquareTerm_summable)
open Chemotaxis.HeatKernelGradientEstimates (unitIntervalCosineHeatTrace_single_exp_summable)
/-- `∑ₙ λₙ e^{−τλₙ} < ∞` for `τ > 0`. -/
theorem eigenvalue_mul_exp_summable {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun n : ℕ =>
      unitIntervalCosineEigenvalue n *
        Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by
  have hc : 0 < τ * Real.pi ^ 2 := by positivity
  have hbase := (Real.summable_pow_mul_exp_neg_nat_mul 2 hc).mul_left
    (Real.pi ^ 2)
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (by unfold unitIntervalCosineEigenvalue; positivity)
      (Real.exp_nonneg _)) (fun n => ?_) hbase
  simp only [unitIntervalCosineEigenvalue]
  calc ((n : ℝ) * Real.pi) ^ 2 *
        Real.exp (-τ * ((n : ℝ) * Real.pi) ^ 2)
      = (n : ℝ) ^ 2 * Real.pi ^ 2 *
          Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ) ^ 2) := by ring_nf
    _ ≤ (n : ℝ) ^ 2 * Real.pi ^ 2 *
          Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp_of_le
        have : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · simp [h]
          · exact le_self_pow₀ (Nat.one_le_cast.2 h) (by norm_num)
        nlinarith
    _ = Real.pi ^ 2 * ((n : ℝ) ^ 2 *
          Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ))) := by ring
/-- Each summand `(a(τ,n) − λₙ bₙ(τ)) cos(nπx)` is jointly continuous. -/
 theorem duhamelDerivSummand_continuous
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ =>
      (a p.1 n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a p.1 n) * cosineMode n p.2) := by
  apply Continuous.mul
  · exact (duhamelSpectralCoeff_deriv_continuous src n).comp continuous_fst
  · change Continuous (fun p : ℝ × ℝ => Real.cos ((n : ℝ) * Real.pi * p.2))
    exact Real.continuous_cos.comp (continuous_const.mul continuous_snd)
/-- **Part 1.** The Duhamel derivative series is ContinuousOn on `Ici 0 ×ˢ univ`. -/
theorem duhamelDerivSeries_continuousOn
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ∑' n, (a p.1 n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a p.1 n) * cosineMode n p.2)
      (Ici (0 : ℝ) ×ˢ univ) := by
  apply continuousOn_tsum
    (fun n => (duhamelDerivSummand_continuous src n).continuousOn)
    (src.henv_summable.add (reciprocalSquareTerm_summable.mul_left src.derivBound))
  intro n p hp
  rw [Real.norm_eq_abs, abs_mul]
  have hcos : |cosineMode n p.2| ≤ 1 := by
    unfold cosineMode; exact Real.abs_cos_le_one _
  have ht : 0 ≤ p.1 := (mem_prod.1 hp).1
  have hcoeff := duhamelSpectralCoeff_deriv_summable_uniform_bound src ht n
  have hnn : 0 ≤ src.envelope n + src.derivBound * reciprocalSquareTerm n := by
    apply add_nonneg
    · exact le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl n)
    · apply mul_nonneg
      · exact le_trans (abs_nonneg _) (src.hderivBound 0 le_rfl 0)
      · exact div_nonneg zero_le_one (sq_nonneg _)
  calc _ ≤ _ * 1 := mul_le_mul hcoeff hcos (abs_nonneg _) hnn
    _ = _ := mul_one _
/-- Each summand `(-λₙ e^{−τλₙ} a₀ₙ) cos(nπx)` is jointly continuous. -/
 theorem homDerivSummand_continuous
    (a₀ : ℕ → ℝ) (n : ℕ) :
    Continuous (fun p : ℝ × ℝ =>
      -(unitIntervalCosineEigenvalue n *
        Real.exp (-p.1 * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n p.2) := by
  apply Continuous.mul
  · apply Continuous.mul
    · apply Continuous.neg
      exact continuous_const.mul
        (Real.continuous_exp.comp
          (continuous_fst.neg.mul continuous_const))
    · exact continuous_const
  · change Continuous (fun p : ℝ × ℝ => Real.cos ((n : ℝ) * Real.pi * p.2))
    exact Real.continuous_cos.comp (continuous_const.mul continuous_snd)
/-- **Part 2 (local).** The homogeneous derivative series is ContinuousOn on
`Ici ε ×ˢ univ` for each `ε > 0`. -/
theorem homDerivSeries_continuousOn_ici
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M)
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ∑' n, -(unitIntervalCosineEigenvalue n *
        Real.exp (-p.1 * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n p.2)
      (Ici ε ×ˢ univ) := by
  apply continuousOn_tsum
    (fun n => (homDerivSummand_continuous a₀ n).continuousOn)
    ((eigenvalue_mul_exp_summable hε).mul_right M)
  intro n p hp
  have hτ : ε ≤ p.1 := (mem_prod.1 hp).1
  have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
    unfold unitIntervalCosineEigenvalue; positivity
  rw [Real.norm_eq_abs,
    show -(unitIntervalCosineEigenvalue n *
        Real.exp (-p.1 * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n p.2 =
      -(unitIntervalCosineEigenvalue n *
        Real.exp (-p.1 * unitIntervalCosineEigenvalue n) *
          a₀ n * cosineMode n p.2) from by ring,
    abs_neg, abs_mul, abs_mul, abs_mul,
    abs_of_nonneg hlam_nn, abs_of_nonneg (Real.exp_nonneg _)]
  have hcos : |cosineMode n p.2| ≤ 1 := by
    unfold cosineMode; exact Real.abs_cos_le_one _
  have hexp_mono : Real.exp (-p.1 * unitIntervalCosineEigenvalue n) ≤
      Real.exp (-ε * unitIntervalCosineEigenvalue n) :=
    Real.exp_le_exp_of_le (by nlinarith)
  calc unitIntervalCosineEigenvalue n *
        Real.exp (-p.1 * unitIntervalCosineEigenvalue n) *
          |a₀ n| * |cosineMode n p.2|
      ≤ unitIntervalCosineEigenvalue n *
          Real.exp (-ε * unitIntervalCosineEigenvalue n) * M * 1 := by
        apply mul_le_mul (mul_le_mul ?_ (ha₀ n) (abs_nonneg _) (by positivity))
          (hcos) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left hexp_mono hlam_nn
    _ = unitIntervalCosineEigenvalue n *
          Real.exp (-ε * unitIntervalCosineEigenvalue n) * M := mul_one _
/-- **Part 2.** The homogeneous derivative series is ContinuousOn on
`Ioi 0 ×ˢ univ`. -/
theorem homDerivSeries_continuousOn
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M) :
    ContinuousOn (fun p : ℝ × ℝ =>
      ∑' n, -(unitIntervalCosineEigenvalue n *
        Real.exp (-p.1 * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  rw [(isOpen_Ioi.prod isOpen_univ).continuousOn_iff]
  intro ⟨τ₀, x₀⟩ hp
  have hτ₀ : 0 < τ₀ := (mem_prod.1 hp).1
  have hci := homDerivSeries_continuousOn_ici hM ha₀ (half_pos hτ₀)
  apply hci.continuousAt
  apply mem_nhds_iff.2
  refine ⟨Ioi (τ₀ / 2) ×ˢ univ, ?_, isOpen_Ioi.prod isOpen_univ, ?_⟩
  · exact prod_mono_left Ioi_subset_Ici_self
  · exact mem_prod.2 ⟨mem_Ioi.2 (by linarith), mem_univ _⟩
/-- The restart derivative decomposes as Duhamel part + homogeneous part. -/
 theorem restartDeriv_eq_sum
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M)
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a)
    {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    (∑' n, (a τ n - unitIntervalCosineEigenvalue n *
      localRestartCoeff a₀ a τ n) * cosineMode n x) =
    (∑' n, (a τ n - unitIntervalCosineEigenvalue n *
      duhamelSpectralCoeff a τ n) * cosineMode n x) +
    (∑' n, -(unitIntervalCosineEigenvalue n *
      Real.exp (-τ * unitIntervalCosineEigenvalue n)) *
        a₀ n * cosineMode n x) := by
  have hfun : (fun n => (a τ n - unitIntervalCosineEigenvalue n *
      localRestartCoeff a₀ a τ n) * cosineMode n x) =
    fun n => ((a τ n - unitIntervalCosineEigenvalue n *
        duhamelSpectralCoeff a τ n) * cosineMode n x +
      -(unitIntervalCosineEigenvalue n *
        Real.exp (-τ * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x) := by
    ext n; simp only [localRestartCoeff]; ring
  rw [hfun]
  have hcos_le : ∀ n, |cosineMode n x| ≤ 1 := fun n => by
    unfold cosineMode; exact Real.abs_cos_le_one _
  have hs1 : Summable (fun n => (a τ n - unitIntervalCosineEigenvalue n *
      duhamelSpectralCoeff a τ n) * cosineMode n x) := by
    apply Summable.of_norm
    refine (src.henv_summable.add
      (reciprocalSquareTerm_summable.mul_left src.derivBound)).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have hnn : 0 ≤ src.envelope n + src.derivBound * reciprocalSquareTerm n := by
      apply add_nonneg
      · exact le_trans (abs_nonneg _) (src.henv_bound 0 le_rfl n)
      · exact mul_nonneg (le_trans (abs_nonneg _) (src.hderivBound 0 le_rfl 0))
          (div_nonneg zero_le_one (sq_nonneg _))
    calc _ ≤ _ * 1 := mul_le_mul
          (duhamelSpectralCoeff_deriv_summable_uniform_bound src hτ.le n)
          (hcos_le n) (abs_nonneg _) hnn
      _ = _ := mul_one _
  have hs2 : Summable (fun n =>
      -(unitIntervalCosineEigenvalue n *
        Real.exp (-τ * unitIntervalCosineEigenvalue n)) *
          a₀ n * cosineMode n x) := by
    apply Summable.of_norm
    have ht2 : 0 < τ / 2 := by linarith
    refine ((eigenvalue_mul_exp_summable ht2).mul_right M).of_nonneg_of_le
      (fun _ => norm_nonneg _) (fun n => ?_)
    have hlam_nn : (0 : ℝ) ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    rw [Real.norm_eq_abs,
      show -(unitIntervalCosineEigenvalue n *
          Real.exp (-τ * unitIntervalCosineEigenvalue n)) *
            a₀ n * cosineMode n x =
        -(unitIntervalCosineEigenvalue n *
          Real.exp (-τ * unitIntervalCosineEigenvalue n) *
            a₀ n * cosineMode n x) from by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg hlam_nn,
      abs_of_nonneg (Real.exp_nonneg _)]
    have hexp_mono : Real.exp (-τ * unitIntervalCosineEigenvalue n) ≤
        Real.exp (-(τ / 2) * unitIntervalCosineEigenvalue n) :=
      Real.exp_le_exp_of_le (by nlinarith)
    calc unitIntervalCosineEigenvalue n *
          Real.exp (-τ * unitIntervalCosineEigenvalue n) *
            |a₀ n| * |cosineMode n x|
        ≤ unitIntervalCosineEigenvalue n *
            Real.exp (-(τ / 2) * unitIntervalCosineEigenvalue n) * M * 1 := by
          apply mul_le_mul (mul_le_mul ?_ (ha₀ n) (abs_nonneg _) (by positivity))
            (hcos_le n) (abs_nonneg _) (by positivity)
          exact mul_le_mul_of_nonneg_left hexp_mono hlam_nn
      _ = unitIntervalCosineEigenvalue n *
            Real.exp (-(τ / 2) * unitIntervalCosineEigenvalue n) * M := mul_one _
  exact hs1.tsum_add hs2
/-- **Main theorem: Joint (τ,x) continuity of the restart time-derivative field.**

The time derivative `∂_τ u(τ,x) = ∑' n, (a(τ,n) − λₙ cₙ(τ)) cos(nπx)` is
jointly continuous on `Ioi 0 ×ˢ univ`. -/
theorem restartDerivField_continuousOn_joint
    {a₀ : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (ha₀ : ∀ n, |a₀ n| ≤ M)
    {a : ℝ → ℕ → ℝ} (src : DuhamelSourceTimeC1 a) :
    ContinuousOn
      (fun p : ℝ × ℝ =>
        ∑' n, (a p.1 n - unitIntervalCosineEigenvalue n *
          localRestartCoeff a₀ a p.1 n) * cosineMode n p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  intro ⟨τ₀, x₀⟩ hp
  have hτ₀ : 0 < τ₀ := (mem_prod.1 hp).1
  set f1 : ℝ × ℝ → ℝ := fun p =>
    ∑' n, (a p.1 n - unitIntervalCosineEigenvalue n *
      duhamelSpectralCoeff a p.1 n) * cosineMode n p.2
  set f2 : ℝ × ℝ → ℝ := fun p =>
    ∑' n, -(unitIntervalCosineEigenvalue n *
      Real.exp (-p.1 * unitIntervalCosineEigenvalue n)) *
        a₀ n * cosineMode n p.2
  have heq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ),
      (fun p : ℝ × ℝ =>
        ∑' n, (a p.1 n - unitIntervalCosineEigenvalue n *
          localRestartCoeff a₀ a p.1 n) * cosineMode n p.2) p =
      f1 p + f2 p := by
    intro ⟨τ, x⟩ hp'
    exact restartDeriv_eq_sum hM ha₀ src (mem_prod.1 hp').1 x
  apply ContinuousWithinAt.congr _ (fun p hp' => heq p hp')
    (heq ⟨τ₀, x₀⟩ hp)
  have hf1 : ContinuousOn f1 (Ioi (0 : ℝ) ×ˢ univ) :=
    (duhamelDerivSeries_continuousOn src).mono
      (Set.prod_mono_left Ioi_subset_Ici_self)
  have hf2 : ContinuousOn f2 (Ioi (0 : ℝ) ×ˢ univ) :=
    homDerivSeries_continuousOn hM ha₀
  exact (hf1.add hf2).continuousWithinAt hp
end Chemotaxis.IntervalRestartDerivJointContinuity
end


