-- Prove2me | Definitions.hex_f6.hex_ec.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityDuhamel
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:00:45.697567+00:00
-- url     : https://prove2.me/theorems/f6ece4cc-df3c-57ed-a147-f5d9deae50b4
-- title:
--   Canonical whole-line $L^2$ realization and heat Duhamel kernel
-- statement:
--   For every almost everywhere strongly measurable $f\colon\mathbb R\to\mathbb R$ with $f^2$ Lebesgue integrable, the canonical class $[f]\in L^2(\mathbb R)$ agrees with $f$ almost everywhere and satisfies
--   $$
--   \|[f]\|_{L^2(\mathbb R)}^2=\int_{\mathbb R}f(x)^2\,dx.
--   $$
--   The auxiliary kernel $s\mapsto(t-s)^{-1/2}$ is interval integrable from $0$ to $t$ for every $t\in\mathbb R$, with the real-power value zero when $s>t$ and the value at $s=t$ immaterial. For $t>0$ its mass is
--   $$
--   \int_0^t(t-s)^{-1/2}\,ds=2\sqrt t.
--   $$
--
--   The canonical realization identifies the Hilbert-space norm with the square integral of the representative. The auxiliary facts give the integrability and exact forward-time mass of the spatial heat-gradient kernel in the Duhamel term.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityDuhamel.lean, lines 24-112, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter MeasureTheory Set
open scoped Interval
noncomputable section
namespace Chemotaxis.Paper1
/-- The canonical `L²(ℝ)` class of a measurable square-integrable real
function. -/
def wholeLineRealL2OfSqIntegrable
    (f : ℝ → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x => f x ^ 2) volume) : WholeLineRealL2 :=
  (MeasureTheory.memLp_two_iff_integrable_sq hf_meas).2 hf_sq |>.toLp f
/-- The canonical lift agrees almost everywhere with its representative. -/
theorem wholeLineRealL2OfSqIntegrable_coe_ae
    (f : ℝ → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x => f x ^ 2) volume) :
    ((wholeLineRealL2OfSqIntegrable f hf_meas hf_sq : WholeLineRealL2) :
        ℝ → ℝ) =ᵐ[volume] f := by
  exact MeasureTheory.MemLp.coeFn_toLp
    ((MeasureTheory.memLp_two_iff_integrable_sq hf_meas).2 hf_sq)
/-- The squared Hilbert norm of the canonical lift is the concrete square
integral of its representative. -/
theorem wholeLineRealL2OfSqIntegrable_norm_sq
    (f : ℝ → ℝ) (hf_meas : AEStronglyMeasurable f volume)
    (hf_sq : Integrable (fun x => f x ^ 2) volume) :
    ‖wholeLineRealL2OfSqIntegrable f hf_meas hf_sq‖ ^ 2 =
      ∫ x : ℝ, f x ^ 2 := by
  let Z : WholeLineRealL2 :=
    wholeLineRealL2OfSqIntegrable f hf_meas hf_sq
  have hrep : (Z : ℝ → ℝ) =ᵐ[volume] f :=
    wholeLineRealL2OfSqIntegrable_coe_ae f hf_meas hf_sq
  have hinner := wholeLineIntegral_mul_eq_inner_of_aeEq Z Z hrep hrep
  rw [real_inner_self_eq_norm_sq] at hinner
  simpa [Z, pow_two] using hinner.symm
/-- The locally integrable singular kernel occurring in the spatial
gradient of the heat Duhamel term. -/
theorem intervalIntegrable_invSqrt_sub
    {t : ℝ} :
    IntervalIntegrable
      (fun s : ℝ => (t - s) ^ (-(1 / 2 : ℝ))) volume 0 t := by
  have hbase : IntervalIntegrable
      (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) volume 0 t :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hcomp := hbase.comp_sub_left t
  simpa using hcomp.symm
/-- Exact mass of the heat-gradient singular kernel on a forward time
interval. -/
theorem intervalIntegral_invSqrt_sub_eq_two_sqrt
    {t : ℝ} (_ht : 0 < t) :
    ∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ)) =
      2 * Real.sqrt t := by
  have hcomp :
      (∫ s in (0 : ℝ)..t, (t - s) ^ (-(1 / 2 : ℝ))) =
        ∫ r in (t - t)..(t - 0), r ^ (-(1 / 2 : ℝ)) := by
    rw [intervalIntegral.integral_comp_sub_left
      (fun r : ℝ => r ^ (-(1 / 2 : ℝ))) t]
  rw [hcomp]
  norm_num
  have hrpow := integral_rpow
    (a := (0 : ℝ)) (b := t) (r := -(1 / 2 : ℝ))
    (Or.inl (by norm_num))
  rw [hrpow]
  have hzero : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 :=
    Real.zero_rpow (by norm_num)
  rw [show (-(1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) by ring,
    hzero, sub_zero, show t ^ (1 / 2 : ℝ) = Real.sqrt t by
      exact (Real.sqrt_eq_rpow t).symm]
  ring
end Chemotaxis.Paper1
end
end


