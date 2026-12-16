-- Prove2me | Definitions.hex_8c.hex_f5.Def_Chemotaxis_Paper2_IntervalChiNegH1EnergyIdentity
-- name    : Chemotaxis_Paper2_IntervalChiNegH1EnergyIdentity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:14:06.364868+00:00
-- url     : https://prove2.me/theorems/8cf5a488-916c-54e7-acd2-12e254e9043e
-- title:
--   Time and second spatial derivatives of the extended density
-- statement:
--   For an interval density $u$, let $\widetilde u$ denote its real-line extension. The two derivative fields are defined by differentiating in space at fixed time and in time at fixed position, respectively.
--
--   $$
--   (t,x)\longmapsto \partial_x^2\widetilde u(t,x),\qquad (t,x)\longmapsto \partial_t\widetilde u(t,x).
--   $$
--
--   These definitions specify the diffusion and time-derivative quantities used in the interval $H^1$ energy identity.
-- source:
--   Chemotaxis/Paper2/IntervalChiNegH1EnergyIdentity.lean, lines 64-73, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
noncomputable section
open scoped BigOperators Topology
open MeasureTheory Set Filter
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint intervalDomain)
namespace Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
/-- Shorthand for the second spatial derivative of the lift. -/
abbrev liftDeriv2 (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : ℝ) : ℝ :=
  deriv (fun y => deriv (intervalDomainLift (u t)) y) x
/-- Shorthand for the time derivative of the lift at fixed x. -/
abbrev liftTimeDeriv (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (x : ℝ) : ℝ :=
  deriv (fun s => intervalDomainLift (u s) x) t
end Chemotaxis.Paper2.IntervalChiNegH1EnergyIdentity
end
end


