-- Prove2me | Definitions.hex_92.hex_cb.Def_Chemotaxis_Paper1_Theorem12Section5Budgets
-- name    : Chemotaxis_Paper1_Theorem12Section5Budgets
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:32.25679+00:00
-- url     : https://prove2.me/theorems/92cbffb5-b21c-5964-b832-9a5b5a52ad09
-- title:
--   Fixed weight exponent and first chemotactic coefficient bound
-- statement:
--   The weight exponent $\sigma$ and the scalar bound $B_1$ for the first chemotactic coefficient are defined by
--   $$
--   \sigma=\frac16,\qquad B_1=mM^{m+\gamma-1}.
--   $$
--   An auxiliary fact states that $B_1\ge0$ whenever $M\ge0$.
--
--   The exponent fixes the fractional power in the weight cap, while $B_1$ supplies the bound associated with the first chemotactic coefficient in the scalar energy budget.
-- source:
--   Chemotaxis/Paper1/Theorem12Section5Budgets.lean, lines 17-36, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ae.hex_7d.Def_Chemotaxis_Paper1_TravelingWaveDefinitions
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
noncomputable section
namespace Chemotaxis.Paper1
def waveSigma : ℝ := 1 / 6
/-- The `b₁` bound displayed in (5.20). -/
def fluxB1Cap (p : CMParams) (M : ℝ) : ℝ :=
  p.m * M ^ (p.m + p.γ - 1)
theorem fluxB1Cap_nonneg (p : CMParams) {M : ℝ} (hM : 0 ≤ M) :
    0 ≤ fluxB1Cap p M := by
  unfold fluxB1Cap
  exact mul_nonneg (le_trans zero_le_one p.hm) (Real.rpow_nonneg hM _)
end Chemotaxis.Paper1
end
end


