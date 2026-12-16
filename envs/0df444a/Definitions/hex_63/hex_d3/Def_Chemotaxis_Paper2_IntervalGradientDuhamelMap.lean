-- Prove2me | Definitions.hex_63.hex_d3.Def_Chemotaxis_Paper2_IntervalGradientDuhamelMap
-- name    : Chemotaxis_Paper2_IntervalGradientDuhamelMap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:11:02.427167+00:00
-- url     : https://prove2.me/theorems/63d3263d-b3cd-57ae-8c2d-87977a5e6e2f
-- title:
--   Divergence-form mild map for interval chemotaxis
-- statement:
--   For a profile $w$ on $[0,1]$, let $R(w)$ denote its Neumann elliptic resolvent. Define the chemotactic flux by $Q(w)=w\,\partial_xR(w)/(1+R(w))^\beta$ and the logistic source by $L(w)=w(a-bw^\alpha)$. In the integral formula these profiles are extended from $[0,1]$ by zero. With $S(t)$ the full Neumann heat operator and $\mathcal D(t)$ its divergence-form heat operator acting on the flux, define
--   $$
--   \Phi(u_0,u)(t,x)=(S(t)u_0)(x)-\chi_0\int_0^t(\mathcal D(t-s)Q(u(s)))(x)\,ds+\int_0^t(S(t-s)L(u(s)))(x)\,ds.
--   $$
--   The same extension convention is used for $u_0$. The weak mild solution condition is $u(t,x)=\Phi(u_0,u)(t,x)$ for every $t$ with $0<t\le T$ and every $x\in[0,1]$.
--
--   The map expresses the chemotaxis term through a continuous flux by placing the differentiation in the heat operator. The solution condition is the pointwise fixed-point equation for this map on the stated time interval.
-- source:
--   Chemotaxis/Paper2/IntervalGradientDuhamelMap.lean, lines 46-75, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_51.hex_01.Def_Chemotaxis_PDE_Interval_IntervalDomainExistence
import Definitions.hex_ce.hex_fe.Def_Chemotaxis_Paper2_IntervalDomainL2StaticVDifference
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
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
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
open MeasureTheory
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.PDE (intervalNeumannResolverR)
open Chemotaxis.IntervalDomainExistence (intervalLogisticSource)
noncomputable section
namespace Chemotaxis.IntervalGradientDuhamelMap
open Chemotaxis.Paper2 (resolverGradReal)
/-- The lifted chemotaxis flux `Q(w)(y) = lift w(y)·∂ₓR(w)(y)/(1+R(w)(y))^β`
(`∂ₓR = resolverGradReal`, `R(w) = intervalNeumannResolverR`).  A C⁰ object on the
weak ball (no `chemDiv` / second derivative). -/
def chemFluxLifted (p : CM2Params) (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  fun y => intervalDomainLift w y * resolverGradReal p w y
    / (1 + intervalDomainLift (intervalNeumannResolverR p w) y) ^ p.β
/-- The lifted logistic source `L(w) = lift(w·(a − b·w^α))`. -/
def logisticLifted (p : CM2Params) (w : intervalDomainPoint → ℝ) : ℝ → ℝ :=
  intervalDomainLift (intervalLogisticSource p w)
/-- **The weak divergence-form mild map.**  `Φ(u₀,u)(t,x) = S(t)u₀(x) −
χ₀∫₀ᵗ∂ₓS(t−s)Q(u(s))(x)ds + ∫₀ᵗS(t−s)L(u(s))(x)ds`.  The chemotaxis term puts
`∂ₓ` on the semigroup (divergence form), so it integrates the C⁰ flux `Q`. -/
def intervalGradientDuhamelMap (p : CM2Params) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) (t : ℝ) (x : intervalDomainPoint) : ℝ :=
  intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
    + (-p.χ₀) * (∫ s in (0:ℝ)..t,
        deriv (fun z => intervalFullSemigroupOperator (t - s) (chemFluxLifted p (u s)) z) x.1)
    + ∫ s in (0:ℝ)..t,
        intervalFullSemigroupOperator (t - s) (logisticLifted p (u s)) x.1
/-- **The weak mild-solution predicate** — the genuine weak Duhamel equation
`u(t) = Φ(u₀,u)(t)` at every interior time `t ∈ (0,T]` and every point.  This is a
real proposition (the fixed-point equation), NOT a shell: a weak mild solution is
exactly a fixed point of `Φ`. -/
def IntervalMildSolution (p : CM2Params) (T : ℝ) (u₀ : intervalDomainPoint → ℝ)
    (u : ℝ → intervalDomainPoint → ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ T → ∀ x : intervalDomainPoint,
    u t x = intervalGradientDuhamelMap p u₀ u t x
end Chemotaxis.IntervalGradientDuhamelMap
end
end


