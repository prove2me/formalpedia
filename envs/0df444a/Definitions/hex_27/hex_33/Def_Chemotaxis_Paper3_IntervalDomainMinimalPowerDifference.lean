-- Prove2me | Definitions.hex_27.hex_33.Def_Chemotaxis_Paper3_IntervalDomainMinimalPowerDifference
-- name    : Chemotaxis_Paper3_IntervalDomainMinimalPowerDifference
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:58:16.730949+00:00
-- url     : https://prove2.me/theorems/2733d0aa-ba70-5161-bf2e-9633f1983824
-- title:
--   Power difference slope for the minimal entropy estimate
-- statement:
--   For equilibrium density $u_*$, upper density bound $\bar u$, and power exponent $\gamma$, define the slope
--   $$
--   S_\gamma(u_*,\bar u)=\begin{cases}
--   u_*^{\gamma-1} & \text{if }\gamma\le1,\\
--   \gamma\bar u^{\gamma-1} & \text{if }\gamma>1.
--   \end{cases}
--   $$
--
--   This slope is the coefficient used to control the pointwise difference of the density power from its equilibrium value in the minimal entropy estimate.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMinimalPowerDifference.lean, lines 18-20, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped Interval
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
/-- The pointwise Lipschitz slope used in Section 8.1. -/
def minimalPowerSlope (p : CM2Params) (uStar uBar : ℝ) : ℝ :=
  if p.γ ≤ 1 then uStar ^ (p.γ - 1) else p.γ * uBar ^ (p.γ - 1)
end
end Chemotaxis.Paper3
end


