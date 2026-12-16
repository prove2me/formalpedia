-- Prove2me | Definitions.hex_40.hex_53.Def_Chemotaxis_Paper3_IntervalDomainUniformHeatKernelFloor
-- name    : Chemotaxis_Paper3_IntervalDomainUniformHeatKernelFloor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:41.889487+00:00
-- url     : https://prove2.me/theorems/405310e4-698d-52e9-aebe-d1f109eca20c
-- title:
--   Positive Gaussian lower bound on the unit time window
-- statement:
--   For the Neumann heat kernel on $[0,1]$, define the constant
--   $$
--   c=\frac{e^{-1/4}}{\sqrt{8\pi}}.
--   $$
--   The accompanying auxiliary fact is $c>0$.
--
--   The constant is designated as a common lower bound for the direct Gaussian image when the elapsed time lies in $[1,2]$ and both spatial points lie in $[0,1]$. The accompanying assertion concerns positivity of the constant.
-- source:
--   Chemotaxis/Paper3/IntervalDomainUniformHeatKernelFloor.lean, lines 25-32, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
noncomputable section
namespace Chemotaxis.Paper3
/-- A concrete positive floor for the direct Gaussian image on the unit
positive-time window. -/
def unitWindowHeatKernelFloor : ℝ :=
  1 / Real.sqrt (8 * Real.pi) * Real.exp (-(1 : ℝ) / 4)
theorem unitWindowHeatKernelFloor_pos : 0 < unitWindowHeatKernelFloor := by
  unfold unitWindowHeatKernelFloor
  positivity
end Chemotaxis.Paper3
end
end


