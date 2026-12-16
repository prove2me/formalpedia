-- Prove2me | Definitions.hex_78.hex_32.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildChemDivJointContinuity
-- name    : Chemotaxis_Paper2_IntervalDomainMConjugateMildChemDivJointContinuity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:40:59.294136+00:00
-- url     : https://prove2.me/theorems/7832024c-f192-55d0-abac-8e226ca7c059
-- title:
--   Physical representative of the chemotaxis flux divergence
-- statement:
--   At a fixed time let $U$ and $V$ denote the lifted density and coupled chemical concentration. The spatial product and chain rules give the following representative of the derivative of $U^mV_x/(1+V)^\beta$ on the physical interior.
--   $$
--   \frac{mU^{m-1}U_xV_x}{(1+V)^\beta}
--   +\frac{U^mV_{xx}}{(1+V)^\beta}
--   -\frac{\beta U^m(V_x)^2}{(1+V)^{\beta+1}}.
--   $$
--   Its values at the two endpoints are understood as the continuous physical extensions of the interior source, not as two-sided derivatives of the zero-extended flux.
--
--   This definition identifies the spatial source used after integration by parts in the chemotaxis Duhamel term.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugateMildChemDivJointContinuity.lean, lines 139-151, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_ef.hex_c0.Def_Chemotaxis_PDE_Interval_IntervalCoupledRegularityBootstrap
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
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
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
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
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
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
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Filter Set Topology
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainChemotaxisDivM intervalDomainLift intervalDomainPoint intervalMeasure)
open Chemotaxis.IntervalCoupledRegularityBootstrap (coupledChemicalConcentration)
open Chemotaxis.IntervalResolverWeakBounds (intervalNeumannResolverGradHolderWeight
  intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
  resolverGradReal_holder_Icc_of_bounded_smallTheta)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Ordinary-derivative product-rule representative of the physical
post-integration-by-parts source `Q_x`.  Its endpoint values are the continuous
physical extensions of the interior source. -/
def conjugateMildMChemDivJointRep (p : CM2Params)
    (u : ℝ → intervalDomainPoint → ℝ) (t x : ℝ) : ℝ :=
  let U := intervalDomainLift (u t)
  let V := intervalDomainLift (coupledChemicalConcentration p u t)
  (p.m * U x ^ (p.m - 1) * deriv U x) * deriv V x *
      (1 + V x) ^ (-p.β) +
    U x ^ p.m * (p.μ * V x - p.ν * U x ^ p.γ) *
      (1 + V x) ^ (-p.β) -
    p.β * U x ^ p.m * (deriv V x) ^ 2 *
      (1 + V x) ^ (-p.β - 1)
end Chemotaxis.Paper2
end
end


