-- Prove2me | Definitions.hex_3f.hex_e0.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityChiZeroKPPFloorNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:22.095624+00:00
-- url     : https://prove2.me/theorems/3fe0507d-252c-5152-83fa-32fa1bc4694b
-- title:
--   Exponential logistic floor without chemotactic drift
-- statement:
--   For real $C,L,\lambda,t$, define the exponential floor $b(t)$ and, for real $\alpha,C,L$, define a specific candidate rate $\lambda_0$ by
--   $$
--   b(t)=L-(L-C)e^{-\lambda t},\qquad \lambda_0=\frac{C(1-L^\alpha)}{L-C+1}.
--   $$
--
--   The profile starts at $C$ and relaxes toward the prescribed target $L$ when the rate is positive. The rate formula supplies the choice used in the logistic subsolution condition for zero chemotactic sensitivity.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityChiZeroKPPFloorNatural.lean, lines 19-109, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
/-- Exponentially relaxing floor from `C` toward the prescribed target `L`. -/
def chiZeroKPPFloor (C L lam t : ℝ) : ℝ :=
  L - (L - C) * Real.exp (-lam * t)
@[simp] theorem chiZeroKPPFloor_zero (C L lam : ℝ) :
    chiZeroKPPFloor C L lam 0 = C := by
  simp [chiZeroKPPFloor]
/-- A concrete positive rate satisfying the preceding subsolution condition. -/
def chiZeroKPPFloorRate (alpha C L : ℝ) : ℝ :=
  C * (1 - L ^ alpha) / (L - C + 1)
end Chemotaxis.Paper1
end
end


