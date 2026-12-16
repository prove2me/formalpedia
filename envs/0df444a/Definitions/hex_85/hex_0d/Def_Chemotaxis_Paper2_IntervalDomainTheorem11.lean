-- Prove2me | Definitions.hex_85.hex_0d.Def_Chemotaxis_Paper2_IntervalDomainTheorem11
-- name    : Chemotaxis_Paper2_IntervalDomainTheorem11
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:26.311523+00:00
-- url     : https://prove2.me/theorems/850da9b7-4d3e-5564-a331-875f9f8d7c11
-- title:
--   Positive constants in solution-slice mass-gradient interpolation
-- statement:
--   This property is defined for the classical Neumann system on $[0,1]$. For each lifespan $T$ and each classical solution on that lifespan, the required mass-gradient interpolation estimate for its time slices has the quantifier order
--   $$
--   \forall\varepsilon>0\quad\forall q>1\quad\exists C_\varepsilon>0.
--   $$
--   The coefficient is chosen for the interpolation estimate, rather than separately at each time slice. The excerpt does not display the detailed interpolation inequality.
--
--   The property isolates the interpolation input with a strictly positive constant relating the spatial power integral to mass and gradient control.
-- source:
--   Chemotaxis/Paper2/IntervalDomainTheorem11.lean, lines 39-46, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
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
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainTheorem11Composite
/-- Solution-slice mass-gradient interpolation frontier with the positive
constant required by the paper-level Lemma 4.1 statement. -/
abbrev IntervalDomainClassicalSolutionPositiveInterpolation
    (p : CM2Params) : Prop :=
  ∀ {T : ℝ} {u v : ℝ → intervalDomain.Point → ℝ},
    IsPaper2ClassicalSolution intervalDomain p T u v →
      ∀ eps, 0 < eps → ∀ q, 1 < q → ∃ Ceps > 0,
        LpMassGradientInterpolationEstimate intervalDomain q eps Ceps T u
end Chemotaxis.Paper2.IntervalDomainTheorem11Composite
end
end


