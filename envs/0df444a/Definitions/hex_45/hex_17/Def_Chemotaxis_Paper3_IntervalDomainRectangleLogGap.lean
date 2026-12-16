-- Prove2me | Definitions.hex_45.hex_17.Def_Chemotaxis_Paper3_IntervalDomainRectangleLogGap
-- name    : Chemotaxis_Paper3_IntervalDomainRectangleLogGap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:00:47.919419+00:00
-- url     : https://prove2.me/theorems/4517db79-528b-53c1-af14-b9fbd3df820a
-- title:
--   Clamped Logarithmic Oscillation and Rectangle Vector Fields
-- statement:
--   An envelope choice selects either the equilibrium level $u_*$ or a point $x\in[0,1]$. It has value $u_*$ and slope $0$ in the first case, and value $u(t,x)$ and slope $\partial_tu(t,x)$ in the second. Ordered pairs select the upper and lower entries. A compact metrizable parameter space for these pairs is the square of $\{0,1\}\times[0,1]$, with the spatial coordinate ignored whenever the equilibrium is selected. The logarithmic gap for a pair is the first logarithmic value minus the second, and its slope is the first slope divided by its value minus the second slope divided by its value. The clamped envelopes and their gap are
--   $$
--   U=\max\{u_*,\sup_{x\in[0,1]}u(t,x)\},\qquad L=\min\{u_*,\inf_{x\in[0,1]}u(t,x)\},\qquad \log U-\log L.
--   $$
--   For a common sensitivity weight bound $q$, let $J=\chi_0q\nu(U^\gamma-L^\gamma)$. The upper and lower logarithmic comparison fields are $a-bU^\alpha+J$ and $a-bL^\alpha-J$, respectively. The logarithmic gap field is the upper field minus the lower field.
--
--   These definitions place the time-dependent gap in a compact family of paired choices and specify the comparison fields for its upper and lower envelopes.
-- source:
--   Chemotaxis/Paper3/IntervalDomainRectangleLogGap.lean, lines 27-147, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_39.hex_b9.Def_Chemotaxis_Paper3_IntervalDomainResolverOscillation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
namespace Chemotaxis.Paper3
noncomputable section
/-- One clamped-envelope choice: the equilibrium or a physical interval point. -/
abbrev intervalRectangleEnvelopeChoice := Unit ⊕ intervalDomainPoint
/-- The compact pair selecting the upper and lower clamped envelopes. -/
abbrev intervalRectangleGapChoice :=
  intervalRectangleEnvelopeChoice × intervalRectangleEnvelopeChoice
/-- A compact metrizable parameter for an envelope choice.  The spatial
coordinate is ignored when the Boolean flag selects the equilibrium. -/
abbrev intervalRectangleEnvelopeParameter := Bool × intervalDomainPoint
/-- The compact metrizable parameter space used by the Danskin argument. -/
abbrev intervalRectangleGapParameter :=
  intervalRectangleEnvelopeParameter × intervalRectangleEnvelopeParameter
/-- Decode a metrizable envelope parameter into its semantic choice. -/
def intervalRectangleEnvelopeParameterChoice
    (q : intervalRectangleEnvelopeParameter) : intervalRectangleEnvelopeChoice :=
  if q.1 = true then Sum.inl () else Sum.inr q.2
/-- Decode a pair of metrizable parameters simultaneously. -/
def intervalRectangleGapParameterChoice
    (q : intervalRectangleGapParameter) : intervalRectangleGapChoice :=
  (intervalRectangleEnvelopeParameterChoice q.1,
    intervalRectangleEnvelopeParameterChoice q.2)
/-- Evaluate one envelope choice against a population orbit. -/
def intervalDomain_equilibriumChoiceValue
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) : intervalRectangleEnvelopeChoice → ℝ
  | Sum.inl _ => uStar
  | Sum.inr x => u t x
/-- Logarithmic spread associated with one simultaneous upper/lower choice. -/
def intervalDomain_rectangleLogGapChoice
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (q : intervalRectangleGapChoice) : ℝ :=
  Real.log (intervalDomain_equilibriumChoiceValue uStar u t q.1) -
    Real.log (intervalDomain_equilibriumChoiceValue uStar u t q.2)
/-- Time slope of one equilibrium/spatial envelope choice. -/
def intervalDomain_equilibriumChoiceSlope
    (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) : intervalRectangleEnvelopeChoice → ℝ
  | Sum.inl _ => 0
  | Sum.inr x => deriv (fun s => u s x) t
/-- Exact time slope of one logarithmic upper/lower choice pair. -/
def intervalDomain_rectangleLogGapChoiceSlope
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) (q : intervalRectangleGapChoice) : ℝ :=
  intervalDomain_equilibriumChoiceSlope u t q.1 /
      intervalDomain_equilibriumChoiceValue uStar u t q.1 -
    intervalDomain_equilibriumChoiceSlope u t q.2 /
      intervalDomain_equilibriumChoiceValue uStar u t q.2
/-- Population maximum clamped from below at the positive equilibrium. -/
def intervalDomain_clampedUpper
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) : ℝ :=
  max uStar
    (sSup (intervalDomainLift (u t) '' Icc (0 : ℝ) 1))
/-- Population minimum clamped from above at the positive equilibrium. -/
def intervalDomain_clampedLower
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) : ℝ :=
  min uStar
    (sInf (intervalDomainLift (u t) '' Icc (0 : ℝ) 1))
/-- The clamped logarithmic oscillation used in the rectangle proof. -/
def intervalDomain_rectangleLogGap
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ)
    (t : ℝ) : ℝ :=
  Real.log (intervalDomain_clampedUpper uStar u t) -
    Real.log (intervalDomain_clampedLower uStar u t)
/-- Upper logarithmic rectangle vector field when both sensitivity weights
are bounded by a common factor `q`. -/
def intervalDomain_rectangleUpperLogSlopeBound_with_weight
    (p : CM2Params) (q uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  p.a - p.b * U ^ p.α +
    p.χ₀ * q * (p.ν * (U ^ p.γ - L ^ p.γ) +
      p.β * (unitIntervalResolverGradientOscillationConstant p *
        (p.ν * (U ^ p.γ - L ^ p.γ))) ^ 2)
/-- Lower logarithmic rectangle vector field under the same sensitivity
weight bound. -/
def intervalDomain_rectangleLowerLogSlopeBound_with_weight
    (p : CM2Params) (q uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  let U := intervalDomain_clampedUpper uStar u t
  let L := intervalDomain_clampedLower uStar u t
  (-p.χ₀ * q) * p.ν * (U ^ p.γ - L ^ p.γ) +
    p.a - p.b * L ^ p.α
/-- Combined logarithmic-gap vector field under a common sensitivity-weight
bound. -/
def intervalDomain_rectangleLogGapSlopeBound_with_weight
    (p : CM2Params) (q uStar : ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) : ℝ :=
  intervalDomain_rectangleUpperLogSlopeBound_with_weight p q uStar u t -
    intervalDomain_rectangleLowerLogSlopeBound_with_weight p q uStar u t
@[simp] theorem intervalDomain_equilibriumChoiceValue_inl
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ)
    (z : Unit) :
    intervalDomain_equilibriumChoiceValue uStar u t (Sum.inl z) = uStar :=
  rfl
@[simp] theorem intervalDomain_equilibriumChoiceValue_inr
    (uStar : ℝ) (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ)
    (x : intervalDomainPoint) :
    intervalDomain_equilibriumChoiceValue uStar u t (Sum.inr x) = u t x :=
  rfl
end
end Chemotaxis.Paper3
end


