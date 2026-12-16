-- Prove2me | Definitions.hex_7e.hex_72.Def_Chemotaxis_Paper3_IntervalDomainSolutionSignalDecomposition
-- name    : Chemotaxis_Paper3_IntervalDomainSolutionSignalDecomposition
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:47:56.429918+00:00
-- url     : https://prove2.me/theorems/7e72dc74-293e-5ac3-a153-a9e465b5f0fe
-- title:
--   Exact chemical gradient decomposition on the unit interval
-- statement:
--   The summability and integrability conditions for the signal decomposition at a fixed positive time include integrability of the linear and remainder profiles over $[0,1]$. For a classical Neumann solution $(u,v)$ on the unit interval, a constant equilibrium $(u_*,v_*)$, and a time $0<t<T$ satisfying the decomposition hypotheses, the physical chemical gradient obeys
--   $$
--   \partial_x v(t,x)=G_{\mathrm{lin}}(t,x)+G_{\mathrm{rem}}(t,x),\qquad x\in[0,1].
--   $$
--   Here $G_{\mathrm{lin}}$ and $G_{\mathrm{rem}}$ are the gradients of the linear and nonlinear signal components, respectively.
--
--   The identity separates the two contributions to the physical chemical gradient at a single solution time, including at the endpoints.
-- source:
--   Chemotaxis/Paper3/IntervalDomainSolutionSignalDecomposition.lean, lines 15-78, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_14.hex_62.Def_Chemotaxis_Paper3_IntervalDomainConstantResolver
import Definitions.hex_28.hex_7b.Def_Chemotaxis_Paper3_IntervalDomainSignalDecomposition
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
namespace Chemotaxis.Paper3
open MeasureTheory Set
open Chemotaxis.PDE
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Common summability/integrability hypotheses for the exact signal split at
one positive-time solution slice. -/
structure IntervalSolutionSignalSplitData
    (p : CM2Params) (uStar : ℝ)
    (w : intervalDomainPoint → ℝ) : Prop where
  linear_integrable : IntervalIntegrable
    (paper3IntervalEllipticLinearProfile p uStar w) volume 0 1
  remainder_integrable : IntervalIntegrable
    (paper3IntervalEllipticRemainderProfile p uStar w) volume 0 1
  source_sq_summable : Summable fun k : ℕ =>
    ((intervalNeumannResolverSourceCoeff p w k).re) ^ 2
  equilibrium_source_sq_summable : Summable fun k : ℕ =>
    ((intervalNeumannResolverSourceCoeff p (fun _ => uStar) k).re) ^ 2
  linear_source_sq_summable : Summable fun k : ℕ =>
    (paper3LinearEllipticSourceCoeffReal p uStar w k) ^ 2
  remainder_source_sq_summable : Summable fun k : ℕ =>
    (paper3QuadraticEllipticSourceCoeffReal p uStar w k) ^ 2
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On the closed interval, the physical chemical gradient is exactly the sum
of the resolved linear and nonlinear gradient components. -/
theorem solution_lift_v_deriv_eq_signalGradientComponents
    {p : CM2Params} {T t uStar vStar : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomain p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T)
    (_heq : Paper3ConstantEquilibrium p uStar vStar)
    (H : IntervalSolutionSignalSplitData p uStar (u t))
    {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x =
      paper3LinearSignalGradient p uStar (u t) x +
        paper3QuadraticSignalGradient p uStar (u t) x := by
  let xp : intervalDomainPoint := ⟨x, hx⟩
  have hvgrad := solution_lift_v_deriv_eq_resolverGrad_Icc hsol ht hx
  rw [resolverGradReal_eq p (u t) xp] at hvgrad
  have hsplit := paper3IntervalResolver_gradient_sub_eq_signalComponents
    p uStar (u t) H.linear_integrable H.remainder_integrable
    H.source_sq_summable H.equilibrium_source_sq_summable
    H.linear_source_sq_summable H.remainder_source_sq_summable xp
  have hconst := intervalNeumannResolverRGrad_const p uStar xp
  dsimp [xp] at hvgrad hsplit hconst
  linarith
end
end Chemotaxis.Paper3
end


