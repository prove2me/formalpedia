-- Prove2me | Definitions.hex_c0.hex_fa.Def_Chemotaxis_Paper2_IntervalBFormNegativePartSquareDerivative
-- name    : Chemotaxis_Paper2_IntervalBFormNegativePartSquareDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:57:54.080702+00:00
-- url     : https://prove2.me/theorems/c0fa234b-5034-52b1-9e1d-78680c976db1
-- title:
--   Scalar negative-part identities and estimates for the tested flux and source
-- statement:
--   On $I=[0,1]$ with Lebesgue measure, let $v_t$ be the zero extension of the spatial slice $u(t,\cdot)$ and let $\psi_t$ be its negative-part test. The scalar function $r_-=\max\{-r,0\}$ is continuous and satisfies $|r_-|\le |r|$ and $|r_-^2|\le |r^2|$. Its square is differentiable at every $r\in\mathbb R$ with derivative $-2r_-$, which is zero at $r=0$. Write $J_t$ and $F_t$ for the lifted truncated chemotactic flux and logistic source. If $\partial_x(v_t)_-=0$ for almost every $x\in I$ at which $v_t(x)>0$, then the tested chemotactic flux vanishes. The logistic estimate holds pointwise for every $t,x\in\mathbb R$ and in integral form when both $F_t\psi_t$ and $(v_t)_-^2$ are integrable on $I$.
--   $$
--   \int_I J_t\,\partial_x\psi_t\,dx=0,\qquad F_t(x)\psi_t(x)\le a(v_t(x))_-^2,\qquad \int_I F_t\psi_t\,dx\le a\int_I(v_t)_-^2\,dx.
--   $$
--
--   The scalar identities give the derivative of the squared negative part. The flux identity removes the chemotactic contribution under the stated almost-everywhere condition, and the logistic estimate bounds the source contribution by the squared negative part.
-- source:
--   Chemotaxis/Paper2/IntervalBFormNegativePartSquareDerivative.lean, lines 15-123, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_37.Def_Chemotaxis_Paper2_IntervalBFormNegativePartEnergy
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology Set MeasureTheory
open scoped Topology
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint intervalMeasure)
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
lemma negativePart_abs_le_abs (r : ℝ) : |negativePart r| ≤ |r| := by
  by_cases hr : 0 ≤ r
  · simp [negativePart_eq_zero_of_nonneg hr]
  · have hrle : r ≤ 0 := le_of_lt (lt_of_not_ge hr)
    simp [negativePart_eq_neg_of_nonpos hrle, abs_neg]
lemma negativePart_sq_abs_le_sq_abs (r : ℝ) :
    |(negativePart r)^2| ≤ |r^2| := by
  have hsq : |negativePart r| ^ 2 ≤ |r| ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (negativePart_abs_le_abs r) 2
  simpa [abs_pow] using hsq
lemma negativePart_sq_hasDerivAt_zero :
    HasDerivAt (fun r : ℝ => (negativePart r)^2) 0 0 := by
  refine HasDerivAt.of_isLittleO ?_
  have hO :
      (fun r : ℝ => (negativePart r)^2) =O[𝓝 (0 : ℝ)]
        fun r : ℝ => r ^ 2 := by
    refine Asymptotics.IsBigO.of_bound 1 ?_
    filter_upwards [] with r
    simpa [one_mul, Real.norm_eq_abs] using negativePart_sq_abs_le_sq_abs r
  have ho : (fun r : ℝ => r ^ 2) =o[𝓝 (0 : ℝ)] fun r : ℝ => r := by
    simpa using
      (Asymptotics.isLittleO_pow_id (𝕜 := ℝ) (by norm_num : 1 < 2))
  simpa [negativePart_eq_zero_of_nonneg (le_refl (0 : ℝ))]
    using hO.trans_isLittleO ho
theorem negativePart_sq_hasDerivAt (r : ℝ) :
    HasDerivAt (fun y : ℝ => (negativePart y)^2)
      (-2 * negativePart r) r := by
  rcases lt_trichotomy r 0 with hneg | hzero | hpos
  · have hnhds : Set.Iio (0 : ℝ) ∈ 𝓝 r := isOpen_Iio.mem_nhds hneg
    have hev :
        (fun y : ℝ => (negativePart y)^2) =ᶠ[𝓝 r]
          (fun y : ℝ => y^2) := by
      filter_upwards [hnhds] with y hy
      simp [negativePart_eq_neg_of_nonpos (le_of_lt hy)]
    have hsq : HasDerivAt (fun y : ℝ => y^2) (2 * r) r := by
      simpa using (hasDerivAt_pow (2 : ℕ) r)
    have hder : (2 * r : ℝ) = -2 * negativePart r := by
      rw [negativePart_eq_neg_of_nonpos (le_of_lt hneg)]
      ring
    exact (hsq.congr_of_eventuallyEq hev).congr_deriv hder
  · subst r
    simpa [negativePart_eq_zero_of_nonneg (le_refl (0 : ℝ))]
      using negativePart_sq_hasDerivAt_zero
  · have hnhds : Set.Ioi (0 : ℝ) ∈ 𝓝 r := isOpen_Ioi.mem_nhds hpos
    have hev :
        (fun y : ℝ => (negativePart y)^2) =ᶠ[𝓝 r]
          (fun _ : ℝ => (0 : ℝ)) := by
      filter_upwards [hnhds] with y hy
      simp [negativePart_eq_zero_of_nonneg hy.le]
    simpa [negativePart_eq_zero_of_nonneg hpos.le] using
      (hasDerivAt_const (x := r) (c := (0 : ℝ))).congr_of_eventuallyEq hev
theorem negativePart_sq_deriv :
    deriv (fun y : ℝ => (negativePart y)^2)
      = fun r : ℝ => -2 * negativePart r :=
  deriv_eq negativePart_sq_hasDerivAt
lemma negativePart_continuous : Continuous fun r : ℝ => negativePart r := by
  simpa [negativePart] using (continuous_id.neg.max continuous_const)
theorem negativePart_chemFlux_test_integral_eq_zero_regular
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ)
    (hdu_zero_on_pos :
      ∀ᵐ x ∂intervalMeasure 1,
        0 < intervalDomainLift (u t) x →
          deriv (negativePartLift (u t)) x = 0) :
    (∫ x, truncatedChemFluxLifted p (u t) x * deriv (negativePartTest u t) x
        ∂ intervalMeasure 1) = 0 := by
  refine truncatedChemFluxLifted_mul_negDeriv_integral_eq_zero
    (p := p) (w := u t)
    (duNeg := fun x => deriv (negativePartTest u t) x) ?_
  filter_upwards [hdu_zero_on_pos] with x hx hpos
  change deriv (-negativePartLift (u t)) x = 0
  rw [deriv.neg]
  simp [hx hpos]
lemma truncatedLogistic_negativePartTest_le_pointwise
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) :
    truncatedLogisticLifted p (u t) x * negativePartTest u t x
      ≤ p.a * (negativePartLift (u t) x)^2 := by
  simpa [truncatedLogisticLifted, negativePartLift, negativePartTest] using
    truncatedLogisticLocal_mul_neg_negativePart_le p
      (intervalDomainLift (u t) x)
theorem truncatedLogistic_negativePartTest_integral_le
    (p : CM2Params) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ)
    (hleft : Integrable
      (fun x => truncatedLogisticLifted p (u t) x * negativePartTest u t x)
      (intervalMeasure 1))
    (hE : Integrable (fun x => (negativePartLift (u t) x) ^ 2)
      (intervalMeasure 1)) :
    (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
        ∂ intervalMeasure 1)
      ≤ p.a * negativePartEnergy u t := by
  have hright : Integrable (fun x => p.a * (negativePartLift (u t) x)^2)
      (intervalMeasure 1) := hE.const_mul p.a
  calc
    (∫ x, truncatedLogisticLifted p (u t) x * negativePartTest u t x
        ∂ intervalMeasure 1)
        ≤ ∫ x, p.a * (negativePartLift (u t) x)^2
            ∂ intervalMeasure 1 := by
          exact MeasureTheory.integral_mono hleft hright
            (fun x => truncatedLogistic_negativePartTest_le_pointwise p u t x)
    _ = p.a * negativePartEnergy u t := by
          rw [MeasureTheory.integral_const_mul]
          rfl
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


