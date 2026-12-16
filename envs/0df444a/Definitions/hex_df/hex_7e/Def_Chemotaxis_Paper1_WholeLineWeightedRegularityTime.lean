-- Prove2me | Definitions.hex_df.hex_7e.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityTime
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityTime
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:23.400642+00:00
-- url     : https://prove2.me/theorems/df7ef153-2f4b-5d61-8eab-b816e395a958
-- title:
--   Whole-line Hilbert pairing and pointwise representatives
-- statement:
--   The underlying Hilbert space is the real $L^2(\mathbb R)$ space for Lebesgue measure. The auxiliary pairing identity states that if $\phi$ and $\psi$ agree almost everywhere with the respective representatives of $Z,\widetilde Z\in L^2(\mathbb R)$, then
--   $$
--   \int_{\mathbb R}\phi(x)\psi(x)\,dx=\langle Z,\widetilde Z\rangle_{L^2(\mathbb R)}.
--   $$
--
--   The identity expresses the Hilbert pairing as a spatial product integral independently of the chosen almost-everywhere representatives.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityTime.lean, lines 20-58, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Filter MeasureTheory Topology
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Chemotaxis.Paper1
/-- The concrete real `L²` space on the whole line. -/
abbrev WholeLineRealL2 := MeasureTheory.Lp ℝ 2 (volume : Measure ℝ)
/-- The real `L²` inner product is the integral of the product of any two
chosen pointwise representatives. -/
theorem wholeLineIntegral_mul_eq_inner_of_aeEq
    {phi psi : ℝ → ℝ} (Z Zt : WholeLineRealL2)
    (hrep : (Z : ℝ → ℝ) =ᵐ[volume] phi)
    (htrep : (Zt : ℝ → ℝ) =ᵐ[volume] psi) :
    (∫ x : ℝ, phi x * psi x) = ⟪Z, Zt⟫ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hrep, htrep] with x hx htx
  rw [hx, htx]
  symm
  calc
    ⟪phi x, psi x⟫ =
        ⟪phi x • (1 : ℝ), psi x • (1 : ℝ)⟫ := by simp
    _ = phi x * psi x * ⟪(1 : ℝ), (1 : ℝ)⟫ := by
      rw [real_inner_smul_left, real_inner_smul_right]
      ring
    _ = phi x * psi x := by
      rw [real_inner_self_eq_norm_sq]
      norm_num
end Chemotaxis.Paper1
end
end


