-- Prove2me | Definitions.hex_48.hex_af.Def_Chemotaxis_PDE_Interval_IntervalSemigroupComposition
-- name    : Chemotaxis_PDE_Interval_IntervalSemigroupComposition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:34:40.508882+00:00
-- url     : https://prove2.me/theorems/48af8b85-d649-5a2e-ac28-b840b533538c
-- title:
--   Spectral composition of the Neumann heat propagator
-- statement:
--   On $[0,1]$ let $S(t)$ be the Neumann heat propagator and let $\lambda_n=(n\pi)^2$ for $n\in\mathbb N$. The weights $e^{-t\lambda_n}$ are summable for every $t>0$. For any real sequence $(a_n)$ with $|a_k|\le M$ for every $k$ and some real $M$, the heat series $\sum_{k=0}^{\infty}e^{-t\lambda_k}a_k\cos(k\pi x)$ has $n$th cosine coefficient $e^{-t\lambda_n}a_n$ for every $n$ when $t>0$. In particular, for continuous $f$ on $\mathbb R$ with $|\widehat f_n|\le M$ for every $n$, the $n$th coefficient of $S(t)f$ is $e^{-t\lambda_n}\widehat f_n$ and has absolute value at most $M$. The spectral identity equating evaluation at time $s$ with coefficients damped by $e^{-t\lambda_n}$ to evaluation at time $s+t$ is stated for all real $s,t,x$ and all real coefficient sequences.
--
--   For $s,t>0$ and such continuous $f$ with uniformly bounded cosine coefficients, the propagator satisfies
--   $$
--   S(s)(S(t)f)(x)=S(s+t)f(x),\qquad x\in[0,1].
--   $$
--
--   This identity permits two successive positive time steps to be replaced by one step of their combined duration.
-- source:
--   Chemotaxis/PDE/Interval/IntervalSemigroupComposition.lean, lines 42-289, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1c.hex_d3.Def_Chemotaxis_PDE_Interval_FullKernelCosineExpansion
import Definitions.hex_f8.hex_cd.Def_Chemotaxis_Paper2_IntervalMildPicardRegularity
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.FullKernelCosineExpansion
open Chemotaxis.IntervalMildPicardRegularity (cosineCoeffs_eq_factor_mul_integral)
open Chemotaxis.Paper2 (cosineCoeffs_congr_on_Icc)
noncomputable section
namespace Chemotaxis.IntervalSemigroupComposition
/-- Summability over `ℕ` of the spectral heat weights `e^{−t(nπ)²}`. -/
theorem expEigSummable {t : ℝ} (ht : 0 < t) :
    Summable (fun n : ℕ => Real.exp (-t * unitIntervalCosineEigenvalue n)) := by
  have hr0 : (0 : ℝ) ≤ Real.exp (-(t * Real.pi ^ 2)) := (Real.exp_pos _).le
  have hr1 : Real.exp (-(t * Real.pi ^ 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have : 0 < t * Real.pi ^ 2 := by positivity
    linarith
  refine Summable.of_nonneg_of_le (fun n => (Real.exp_pos _).le) ?_
    (summable_geometric_of_lt_one hr0 hr1)
  intro n
  rw [← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  unfold unitIntervalCosineEigenvalue
  have hn2 : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      nlinarith
  have hπ : (0 : ℝ) < Real.pi ^ 2 := by positivity
  calc -t * ((n : ℝ) * Real.pi) ^ 2 = -(t * Real.pi ^ 2) * (n : ℝ) ^ 2 := by ring
    _ ≤ -(t * Real.pi ^ 2) * (n : ℝ) := by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left hn2 (by positivity)
    _ = (n : ℝ) * -(t * Real.pi ^ 2) := by ring
/-- **Coefficient extraction**: the cosine coefficients of the spectral
heat value `x ↦ ∑'ₖ e^{−tλₖ} aₖ cos(kπx)` are exactly `e^{−tλₙ} aₙ`,
for `t > 0` and uniformly bounded coefficients `a`. -/
theorem cosineCoeffs_unitIntervalCosineHeatValue
    {t : ℝ} (ht : 0 < t) {a : ℕ → ℝ} {M : ℝ}
    (hM : ∀ k, |a k| ≤ M) (n : ℕ) :
    cosineCoeffs (fun x => unitIntervalCosineHeatValue t a x) n
      = Real.exp (-t * unitIntervalCosineEigenvalue n) * a n := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  rw [cosineCoeffs_eq_factor_mul_integral]
  -- The summand family.
  set F : ℕ → ℝ → ℝ := fun k x =>
    Real.cos ((n : ℝ) * Real.pi * x) *
      (unitIntervalCosineHeatPointWeight t x k * a k) with hF
  -- Pointwise: cos(nπx)·heatValue(x) = ∑'ₖ F k x.
  have hpt : ∀ x : ℝ,
      Real.cos ((n : ℝ) * Real.pi * x) * unitIntervalCosineHeatValue t a x
        = ∑' k, F k x := by
    intro x
    unfold unitIntervalCosineHeatValue
    rw [← tsum_mul_left]
  -- Each summand is continuous, hence integrable on (0,1].
  have hF_cont : ∀ k, Continuous (F k) := by
    intro k
    simp only [hF]
    unfold unitIntervalCosineHeatPointWeight unitIntervalCosineMode
    fun_prop
  have hF_int : ∀ k,
      Integrable (F k) (volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    intro k
    exact ((hF_cont k).integrableOn_Icc (μ := volume)).mono_set
      Set.Ioc_subset_Icc_self
  -- Uniform bounds: ‖F k x‖ ≤ e^{−tλₖ}·M.
  have hF_bound : ∀ k x, ‖F k x‖
      ≤ Real.exp (-t * unitIntervalCosineEigenvalue k) * M := by
    intro k x
    simp only [hF, Real.norm_eq_abs]
    unfold unitIntervalCosineHeatPointWeight unitIntervalCosineMode
    calc |Real.cos ((n : ℝ) * Real.pi * x) *
          (Real.exp (-t * unitIntervalCosineEigenvalue k) *
            Real.cos ((k : ℝ) * Real.pi * x) * a k)|
        = |Real.cos ((n : ℝ) * Real.pi * x)| *
          (Real.exp (-t * unitIntervalCosineEigenvalue k) *
            (|Real.cos ((k : ℝ) * Real.pi * x)| * |a k|)) := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_pos (Real.exp_pos _)]
          ring
      _ ≤ 1 * (Real.exp (-t * unitIntervalCosineEigenvalue k) * (1 * M)) := by
          refine mul_le_mul (Real.abs_cos_le_one _) ?_ ?_ zero_le_one
          · exact mul_le_mul_of_nonneg_left
              (mul_le_mul (Real.abs_cos_le_one _) (hM k)
                (abs_nonneg _) zero_le_one)
              (Real.exp_pos _).le
          · positivity
      _ = Real.exp (-t * unitIntervalCosineEigenvalue k) * M := by ring
  -- Summability of the integral norms.
  have hF_sum : Summable (fun k =>
      ∫ x, ‖F k x‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
    refine Summable.of_nonneg_of_le
      (fun k => integral_nonneg fun x => norm_nonneg _) ?_
      ((expEigSummable ht).mul_right M)
    intro k
    calc (∫ x, ‖F k x‖ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
        ≤ ∫ _x, Real.exp (-t * unitIntervalCosineEigenvalue k) * M
            ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
          apply integral_mono_of_nonneg
            (Filter.Eventually.of_forall fun x => norm_nonneg _)
            (integrable_const _)
          exact Filter.Eventually.of_forall fun x => hF_bound k x
      _ = (Real.exp (-t * unitIntervalCosineEigenvalue k) * M) *
            (volume.restrict (Set.Ioc (0 : ℝ) 1) Set.univ).toReal := by
          rw [integral_const, smul_eq_mul, MeasureTheory.measureReal_def]
          ring
      _ = Real.exp (-t * unitIntervalCosineEigenvalue k) * M := by
          rw [Measure.restrict_apply_univ, Real.volume_Ioc]
          norm_num
  -- The ∫/∑' interchange.
  have hswap :=
    MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  -- Rewrite the interval integral through the interchange.
  have hIoc : (∫ x in (0 : ℝ)..1,
        Real.cos ((n : ℝ) * Real.pi * x) * unitIntervalCosineHeatValue t a x)
      = ∑' k, ∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h1 : (∫ x in Set.Ioc (0:ℝ) 1,
          Real.cos ((n : ℝ) * Real.pi * x) *
            unitIntervalCosineHeatValue t a x ∂volume)
        = ∫ x, (∑' k, F k x) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      integral_congr_ae (Filter.Eventually.of_forall fun x => hpt x)
    rw [h1, ← hswap]
  rw [hIoc]
  -- Each term is a scaled orthogonality integral.
  have hterm : ∀ k, (∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
      = (Real.exp (-t * unitIntervalCosineEigenvalue k) * a k) *
        ∫ x in (0 : ℝ)..1,
          Chemotaxis.CosineSpectrum.cosineMode n x *
            Chemotaxis.CosineSpectrum.cosineMode k x := by
    intro k
    rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro x _hx
    simp only [hF, Chemotaxis.CosineSpectrum.cosineMode]
    unfold unitIntervalCosineHeatPointWeight unitIntervalCosineMode
    ring
  -- Only the k = n term survives.
  have hsingle : (∑' k, ∫ x, F k x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)))
      = ∫ x, F n x ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)) := by
    apply tsum_eq_single
    intro k hk
    rw [hterm k, Chemotaxis.CosineSpectrum.cosineMode_orthogonal
      (Ne.symm hk), mul_zero]
  rw [hsingle, hterm n]
  -- Evaluate the self-integral and the normalisation factor.
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Chemotaxis.CosineSpectrum.cosineMode_self_integral_zero]
    norm_num
  · have hne : n ≠ 0 := Nat.pos_iff_ne_zero.mp hn
    rw [Chemotaxis.CosineSpectrum.cosineMode_self_integral_of_ne_zero hne,
      if_neg hne]
    ring
/-- **Spectral action of the propagator on cosine coefficients**:
`(S(t)f)^ₙ = e^{−tλₙ}·f̂ₙ` for continuous `f` with bounded coefficients. -/
theorem cosineCoeffs_semigroup
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs f n| ≤ M) (n : ℕ) :
    cosineCoeffs (fun y => intervalFullSemigroupOperator t f y) n
      = Real.exp (-t * unitIntervalCosineEigenvalue n) * cosineCoeffs f n := by
  have hcongr : cosineCoeffs (fun y => intervalFullSemigroupOperator t f y) n
      = cosineCoeffs
          (fun y => unitIntervalCosineHeatValue t (cosineCoeffs f) y) n :=
    cosineCoeffs_congr_on_Icc
      (fun y hy => intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
        ht hf hM hy) n
  rw [hcongr]
  exact cosineCoeffs_unitIntervalCosineHeatValue ht hM n
/-- The propagated coefficients keep the same uniform bound. -/
theorem cosineCoeffs_semigroup_abs_le
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs f n| ≤ M) (n : ℕ) :
    |cosineCoeffs (fun y => intervalFullSemigroupOperator t f y) n| ≤ M := by
  rw [cosineCoeffs_semigroup ht hf hM n, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hexp : Real.exp (-t * unitIntervalCosineEigenvalue n) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    have h1 : 0 ≤ unitIntervalCosineEigenvalue n := by
      unfold unitIntervalCosineEigenvalue; positivity
    have h2 : 0 ≤ t * unitIntervalCosineEigenvalue n := mul_nonneg ht.le h1
    linarith
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0)
  calc Real.exp (-t * unitIntervalCosineEigenvalue n) * |cosineCoeffs f n|
      ≤ 1 * M := mul_le_mul hexp (hM n) (abs_nonneg _) zero_le_one
    _ = M := one_mul M
/-- Heat flow at time `s` applied to `e^{−tλ}`-damped coefficients is heat
flow at time `s + t`. -/
theorem unitIntervalCosineHeatValue_exp_damped (s t : ℝ) (a : ℕ → ℝ) (x : ℝ) :
    unitIntervalCosineHeatValue s
        (fun n => Real.exp (-t * unitIntervalCosineEigenvalue n) * a n) x
      = unitIntervalCosineHeatValue (s + t) a x := by
  unfold unitIntervalCosineHeatValue unitIntervalCosineHeatPointWeight
  apply tsum_congr
  intro n
  have hexp : Real.exp (-s * unitIntervalCosineEigenvalue n) *
      Real.exp (-t * unitIntervalCosineEigenvalue n)
      = Real.exp (-(s + t) * unitIntervalCosineEigenvalue n) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-s * unitIntervalCosineEigenvalue n) *
        unitIntervalCosineMode n x *
        (Real.exp (-t * unitIntervalCosineEigenvalue n) * a n)
      = (Real.exp (-s * unitIntervalCosineEigenvalue n) *
          Real.exp (-t * unitIntervalCosineEigenvalue n)) *
        (unitIntervalCosineMode n x * a n) := by ring
    _ = Real.exp (-(s + t) * unitIntervalCosineEigenvalue n) *
        (unitIntervalCosineMode n x * a n) := by rw [hexp]
    _ = Real.exp (-(s + t) * unitIntervalCosineEigenvalue n) *
        unitIntervalCosineMode n x * a n := by ring
/-- **Chapman–Kolmogorov composition for the full Neumann propagator**:
`S(s)(S(t)f)(x) = S(s+t)f(x)` on `[0,1]`, for `s, t > 0` and continuous
`f` with bounded cosine coefficients. -/
theorem intervalFullSemigroupOperator_comp
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    {f : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ n, |cosineCoeffs f n| ≤ M)
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    intervalFullSemigroupOperator s
        (fun y => intervalFullSemigroupOperator t f y) x
      = intervalFullSemigroupOperator (s + t) f x := by
  have hg_cont : Continuous (fun y => intervalFullSemigroupOperator t f y) :=
    (intervalFullSemigroupOperator_contDiff_two_of_bounded_coefficients ht hf hM).continuous
  have hg_bound : ∀ n,
      |cosineCoeffs (fun y => intervalFullSemigroupOperator t f y) n| ≤ M :=
    cosineCoeffs_semigroup_abs_le ht hf hM
  calc intervalFullSemigroupOperator s
        (fun y => intervalFullSemigroupOperator t f y) x
      = unitIntervalCosineHeatValue s
          (cosineCoeffs (fun y => intervalFullSemigroupOperator t f y)) x :=
        intervalFullSemigroupOperator_eq_cosineHeatValue_Icc hs hg_cont
          hg_bound hx
    _ = unitIntervalCosineHeatValue s
          (fun n => Real.exp (-t * unitIntervalCosineEigenvalue n) *
            cosineCoeffs f n) x := by
        unfold unitIntervalCosineHeatValue
        apply tsum_congr
        intro n
        rw [cosineCoeffs_semigroup ht hf hM n]
    _ = unitIntervalCosineHeatValue (s + t) (cosineCoeffs f) x :=
        unitIntervalCosineHeatValue_exp_damped s t (cosineCoeffs f) x
    _ = intervalFullSemigroupOperator (s + t) f x :=
        (intervalFullSemigroupOperator_eq_cosineHeatValue_Icc
          (by linarith) hf hM hx).symm
end Chemotaxis.IntervalSemigroupComposition
end
end


