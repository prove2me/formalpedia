-- Prove2me | Definitions.hex_ab.hex_b3.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityLinearSource
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityLinearSource
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:40.025416+00:00
-- url     : https://prove2.me/theorems/abb3fbfb-65eb-517b-ba51-66a30e668aab
-- title:
--   Lower-order source in the corrected weighted perturbation equation
-- statement:
--   For time-dependent fields $u$ and $v$, reference profile $U$, weight exponent $\eta$, and speed $c$, the definition collects the lower-order terms acting on four spatial inputs $W$, $W_x$, $Z$, and $Z_x$. With $a$ the corrected coefficient of $W$ and $b_1$, $b_3$, and $b_4$ the lower-order coefficient functions, the source has the form
--   $$
--   a(t,x)W(x)-\chi b_1(t,x)W_x(x)-\chi b_3(x)Z_x(x)+\chi\bigl(\eta b_3(x)-b_4(x)\bigr)Z(x).
--   $$
--   Here $a$ depends on the model parameters, $\eta$, $c$, and the fields $u$, $v$, and $U$. The coefficient $b_1$ depends on $u$ and $v$, and $b_3$ depends on $U$.
--
--   This source groups the value and first-derivative terms in the nondivergence form of the corrected weighted perturbation equation.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityLinearSource.lean, lines 25-34, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ce.hex_76.Def_Chemotaxis_Paper1_Theorem12WeightedEnergy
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
open Chemotaxis.Paper1
open MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
/-- The complete nondivergence-form lower-order source in the corrected
weighted perturbation equation. -/
def weightedLowerOrderSource
    (p : CMParams) (eta c : ℝ)
    (u v : ℝ → ℝ → ℝ) (U : ℝ → ℝ)
    (W Wx Z Zx : ℝ → ℝ) (t x : ℝ) : ℝ :=
  correctedJ2Coefficient p eta c u v U t x * W x -
    p.χ * fluxB1 p u v t x * Wx x -
    p.χ * fluxB3 p U x * Zx x +
    p.χ * (eta * fluxB3 p U x - fluxB4 p U x) * Z x
end Chemotaxis.Paper1
end
end


