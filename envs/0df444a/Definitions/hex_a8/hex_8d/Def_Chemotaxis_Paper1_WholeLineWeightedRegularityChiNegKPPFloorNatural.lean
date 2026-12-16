-- Prove2me | Definitions.hex_a8.hex_8d.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiNegKPPFloorNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityChiNegKPPFloorNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:21.462835+00:00
-- url     : https://prove2.me/theorems/a88d0b7b-ba6a-5d21-8ef0-44329181b687
-- title:
--   Relaxation rate with a reserved reaction defect
-- statement:
--   For real $\alpha,C,L,H$, define the candidate relaxation rate
--   $$
--   \lambda=\frac{C(1-L^\alpha)-H}{L-C+1}.
--   $$
--
--   The formula assigns the rate used in the lower-barrier construction for negative chemotactic sensitivity. Its numerator is the reaction allowance remaining after reserving the fixed defect $H$.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiNegKPPFloorNatural.lean, lines 19-22, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Positive relaxation rate after reserving a fixed defect `H` from the
logistic reaction budget. -/
def chiNegKPPFloorRate (alpha C L H : ℝ) : ℝ :=
  (C * (1 - L ^ alpha) - H) / (L - C + 1)
end Chemotaxis.Paper1
end
end


