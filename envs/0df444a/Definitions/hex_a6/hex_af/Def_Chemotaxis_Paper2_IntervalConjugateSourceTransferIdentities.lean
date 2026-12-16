-- Prove2me | Definitions.hex_a6.hex_af.Def_Chemotaxis_Paper2_IntervalConjugateSourceTransferIdentities
-- name    : Chemotaxis_Paper2_IntervalConjugateSourceTransferIdentities
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:49:38.268082+00:00
-- url     : https://prove2.me/theorems/a6af75fa-38f6-5543-8d16-42399156a59b
-- title:
--   Zero-lag conventions and summability of conjugate modes
-- statement:
--   The free-space heat kernel and the periodized Neumann heat kernel vanish for every nonpositive lag and all real spatial arguments. The conjugate operator and the full Neumann propagator also vanish at such lags for every input function and real evaluation point. All cosine coefficients of the zero function vanish. If $g$ is continuous on $\mathbb R$ and $|g(x)|\le C$ for $x\in[0,1]$, with $C\ge0$, its sine pairings $b_n(g)=2\int_0^1 g(y)\sin(n\pi y)\,dy$ satisfy $|b_n(g)|\le2C$ for every $n\ge0$. For every continuous $g$ and every $\tau>0$,
--   $$
--   \sum_{n=0}^{\infty}\left|e^{-\tau(n\pi)^2}n\pi\,b_n(g)\right|<\infty.
--   $$
--
--   These auxiliary facts specify the nonpositive-lag convention and provide absolute summability for the positive-lag conjugate cosine expansion.
-- source:
--   Chemotaxis/Paper2/IntervalConjugateSourceTransferIdentities.lean, lines 75-182, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c6.hex_df.Def_Chemotaxis_Paper2_IntervalConjugateCosineSeries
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
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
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
noncomputable section
namespace Chemotaxis.Paper2.IntervalConjugateSourceTransfer
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs intervalFullSemigroupOperator)
open Chemotaxis.IntervalConjugateDuhamelMap
open Chemotaxis.IntervalGradientDuhamelMap (chemFluxLifted logisticLifted)
open Chemotaxis.IntervalConjugateCosineSeries (intervalConjugateKernelOperator_cosineSeries intervalSineInner)
open Chemotaxis.CosineSpectrum (cosineMode)
open Real
/-- The free-space heat kernel vanishes for non-positive time (`√` of a
non-positive argument is `0`). -/
theorem heatKernel_nonpos {τ : ℝ} (hτ : τ ≤ 0) (x : ℝ) : heatKernel τ x = 0 := by
  unfold heatKernel
  have : Real.sqrt (4 * Real.pi * τ) = 0 :=
    Real.sqrt_eq_zero_of_nonpos (by nlinarith [Real.pi_pos])
  rw [this]; simp
/-- The periodised Neumann kernel vanishes for non-positive time. -/
theorem intervalNeumannFullKernel_nonpos {τ : ℝ} (hτ : τ ≤ 0) (x y : ℝ) :
    Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y = 0 := by
  unfold Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel
  simp [heatKernel_nonpos hτ]
/-- The B-kernel chemotaxis operator vanishes for non-positive time. -/
theorem intervalConjugateKernelOperator_nonpos {τ : ℝ} (hτ : τ ≤ 0)
    (g : ℝ → ℝ) (x : ℝ) : intervalConjugateKernelOperator τ g x = 0 := by
  unfold intervalConjugateKernelOperator
  have h : ∀ y : ℝ, deriv (fun y' : ℝ =>
      Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y') y * g y = 0 := by
    intro y
    have hk : (fun y' : ℝ =>
        Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y') = fun _ => 0 :=
      funext fun y' => intervalNeumannFullKernel_nonpos hτ x y'
    rw [hk]; simp
  simp only [h]; simp
/-- The full semigroup propagator vanishes for non-positive time. -/
theorem intervalFullSemigroupOperator_nonpos {τ : ℝ} (hτ : τ ≤ 0)
    (f : ℝ → ℝ) (x : ℝ) : intervalFullSemigroupOperator τ f x = 0 := by
  unfold intervalFullSemigroupOperator
  have h : ∀ y : ℝ,
      Chemotaxis.IntervalNeumannFullKernel.intervalNeumannFullKernel τ x y * f y = 0 := by
    intro y; rw [intervalNeumannFullKernel_nonpos hτ x y]; simp
  simp only [h]; simp
/-- `cosineCoeffs` of the zero function vanishes. -/
theorem cosineCoeffs_zero_fun (k : ℕ) : cosineCoeffs (fun _ : ℝ => (0 : ℝ)) k = 0 := by
  rw [Chemotaxis.IntervalMildPicardRegularity.cosineCoeffs_eq_factor_mul_integral]; simp
/-- Uniform `2C` bound on the sine pairing of a function bounded by `C` on `[0,1]`. -/
theorem intervalSineInner_abs_le {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ}
    (hC : ∀ x ∈ Set.Icc (0 : ℝ) 1, ‖g x‖ ≤ C) (hC0 : 0 ≤ C) (n : ℕ) :
    |intervalSineInner g n| ≤ 2 * C := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp only [intervalSineInner, if_pos hn, abs_zero]; positivity
  · rw [intervalSineInner, if_neg hn.ne', abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    calc |∫ y in (0 : ℝ)..1, Real.sin ((n : ℝ)*Real.pi*y) * g y|
        ≤ ∫ y in (0 : ℝ)..1, |Real.sin ((n : ℝ)*Real.pi*y) * g y| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num)
      _ ≤ ∫ _y in (0 : ℝ)..1, C := by
          apply intervalIntegral.integral_mono_on (by norm_num)
          · exact ((Real.continuous_sin.comp (by fun_prop)).mul
              hg).abs.intervalIntegrable 0 1
          · exact intervalIntegrable_const
          · intro y hy
            rw [abs_mul]
            calc |Real.sin ((n : ℝ)*Real.pi*y)| * |g y| ≤ 1 * C :=
                  mul_le_mul (Real.abs_sin_le_one _) (hC y hy) (abs_nonneg _) zero_le_one
              _ = C := one_mul C
      _ = C := by simp
/-- Summability of the B-kernel cosine-series coefficients (positive time). -/
theorem conjugateKernel_coeff_summable {τ : ℝ} (hτ : 0 < τ) {g : ℝ → ℝ}
    (hg : Continuous g) :
    Summable (fun n : ℕ => |Real.exp (-τ * unitIntervalCosineEigenvalue n) *
        (((n : ℝ) * Real.pi) * intervalSineInner g n)|) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hg.continuousOn (s := Set.Icc (0 : ℝ) 1))
  have hC0 : 0 ≤ C := le_trans (norm_nonneg (g 0)) (hC 0 ⟨le_refl 0, by norm_num⟩)
  have hsi := intervalSineInner_abs_le hg hC hC0
  have hmaj : Summable (fun n : ℕ => (2 * C) * (((n : ℝ) * Real.pi) *
      Real.exp (-τ * unitIntervalCosineEigenvalue n))) := by
    have hbase : Summable (fun n : ℕ =>
        Real.pi * ((n : ℝ) ^ 1 * Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ)))) :=
      (Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity)).mul_left Real.pi
    have hkey : Summable (fun n : ℕ =>
        ((n : ℝ) * Real.pi) * Real.exp (-τ * unitIntervalCosineEigenvalue n)) := by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
      have hnle : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
        rcases Nat.eq_zero_or_pos n with hn | hn
        · simp [hn]
        · exact le_self_pow₀ (Nat.one_le_cast.2 hn) (by norm_num)
      calc ((n : ℝ) * Real.pi) * Real.exp (-τ * unitIntervalCosineEigenvalue n)
          = Real.pi * ((n : ℝ) ^ 1 *
              Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ) ^ 2)) := by
              simp only [unitIntervalCosineEigenvalue]; ring_nf
        _ ≤ Real.pi * ((n : ℝ) ^ 1 *
              Real.exp (-(τ * Real.pi ^ 2) * (n : ℝ))) := by
              apply mul_le_mul_of_nonneg_left _ Real.pi_pos.le
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              apply Real.exp_le_exp_of_le
              nlinarith [mul_le_mul_of_nonneg_left hnle
                (by positivity : (0 : ℝ) ≤ τ * Real.pi ^ 2)]
    exact hkey.mul_left (2 * C)
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hmaj
  rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _), abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) * Real.pi),
    show (2 * C) * (((n : ℝ) * Real.pi) *
      Real.exp (-τ * unitIntervalCosineEigenvalue n))
      = Real.exp (-τ * unitIntervalCosineEigenvalue n) *
        (((n : ℝ) * Real.pi) * (2 * C)) by ring]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact mul_le_mul_of_nonneg_left (hsi n) (by positivity)
end Chemotaxis.Paper2.IntervalConjugateSourceTransfer
end
end


