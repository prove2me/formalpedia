-- Prove2me | Definitions.hex_e7.hex_11.Def_Chemotaxis_Paper3_IntervalDomainPositiveTimeHeatKernelFloor
-- name    : Chemotaxis_Paper3_IntervalDomainPositiveTimeHeatKernelFloor
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:41.066542+00:00
-- url     : https://prove2.me/theorems/e711b7d0-3916-5814-981f-a50c3fdf04dd
-- title:
--   Heat Kernel Floor for a Positive Time Window
-- statement:
--   For a real window parameter $\tau$, define
--   $$
--   h(\tau)=\frac{1}{\sqrt{8\pi\tau}}\exp\left(-\frac{1}{4\tau}\right).
--   $$
--
--   This scalar is the designated heat kernel floor for a positive time window. The definition itself does not assert a kernel inequality.
-- source:
--   Chemotaxis/Paper3/IntervalDomainPositiveTimeHeatKernelFloor.lean, lines 20-21, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
def positiveTimeWindowHeatKernelFloor (τ : ℝ) : ℝ :=
  1 / Real.sqrt (8 * Real.pi * τ) * Real.exp (-(1 : ℝ) / (4 * τ))
end Chemotaxis.Paper3
end
end


