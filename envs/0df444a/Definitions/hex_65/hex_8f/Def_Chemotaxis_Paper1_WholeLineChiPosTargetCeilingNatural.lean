-- Prove2me | Definitions.hex_65.hex_8f.Def_Chemotaxis_Paper1_WholeLineChiPosTargetCeilingNatural
-- name    : Chemotaxis_Paper1_WholeLineChiPosTargetCeilingNatural
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:20.30598+00:00
-- url     : https://prove2.me/theorems/658f23ab-759a-5fc7-871c-ff4115faa8ef
-- title:
--   Exponentially relaxing target ceiling
-- statement:
--   For real parameters $\widehat A$, $D$, and $\lambda$ and real time $t$, define the ceiling by
--   $$
--   C(t)=\widehat A+(D-\widehat A)e^{-\lambda t}.
--   $$
--
--   This function gives a time-dependent ceiling with initial value $D$ and with the displacement from the prescribed target $\widehat A$ multiplied by $e^{-\lambda t}$.
-- source:
--   Chemotaxis/Paper1/WholeLineChiPosTargetCeilingNatural.lean, lines 17-20, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
/-- Exponentially relaxing ceiling from `D` toward the prescribed target
`Ahat`. -/
def chiPosTargetCeiling (Ahat D lam t : ℝ) : ℝ :=
  Ahat + (D - Ahat) * Real.exp (-lam * t)
end Chemotaxis.Paper1
end
end


