-- Prove2me | Definitions.hex_aa.hex_14.Def_Chemotaxis_Paper3_IntervalDomainMEntropyTimeDerivative
-- name    : Chemotaxis_Paper3_IntervalDomainMEntropyTimeDerivative
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:29:09.597894+00:00
-- url     : https://prove2.me/theorems/aa144ce7-0b93-5d3b-a0d4-94278019d665
-- title:
--   Entropy density and time derivative integrand
-- statement:
--   For general $m$, let $U(s,y)$ denote the density represented in the real spatial coordinate at time $s$. With $\eta_m$ denoting the entropy density and $q_m$ its entropy multiplier at reference density $u_*$, the two integrands are defined by
--   $$
--   \eta_m(u_*,U(s,y)),\qquad q_m(u_*,U(s,y))\,\partial_s U(s,y).
--   $$
--   The second expression uses the density time derivative field that enters the mass balance.
--
--   These definitions specify the integrands for the entropy integral on $[0,1]$ and for its time derivative in the interval Leibniz formula.
-- source:
--   Chemotaxis/Paper3/IntervalDomainMEntropyTimeDerivative.lean, lines 33-42, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_6a.hex_e0.Def_Chemotaxis_Paper2_IntervalDomainMass
import Definitions.hex_f8.hex_76.Def_Chemotaxis_Paper3_LyapunovFunction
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
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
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
import Mathlib.Analysis.SpecificLimits.Basic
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
open Chemotaxis.IntervalDomain MeasureTheory
open scoped Topology Interval
namespace Chemotaxis.Paper3
noncomputable section
/-- Lifted general-`m` entropy density used by the interval Leibniz argument. -/
def intervalDomainMEntropyLiftIntegrand
    (m : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (uStar s y : ℝ) : ℝ :=
  chemotaxisEntropyDensity m uStar (intervalDomainLift (u s) y)
/-- Lifted derivative field for the general-`m` entropy. -/
def intervalDomainMEntropyTimeDerivIntegrand
    (m : ℝ) (u : ℝ → intervalDomain.Point → ℝ) (uStar s y : ℝ) : ℝ :=
  chemotaxisEntropyIntegrand m uStar (intervalDomainLift (u s) y) *
    Chemotaxis.Paper2.intervalDomainMassTimeDerivIntegrand u s y
end
end Chemotaxis.Paper3
end


