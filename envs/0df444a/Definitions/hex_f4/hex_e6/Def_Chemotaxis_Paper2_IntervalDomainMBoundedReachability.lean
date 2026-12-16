-- Prove2me | Definitions.hex_f4.hex_e6.Def_Chemotaxis_Paper2_IntervalDomainMBoundedReachability
-- name    : Chemotaxis_Paper2_IntervalDomainMBoundedReachability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:24:35.158202+00:00
-- url     : https://prove2.me/theorems/f4e6e2db-33f2-5e31-ba49-8c464b7ffc6f
-- title:
--   Supremum of reachable horizons and selection of solution slices
-- statement:
--   For fixed model parameters and initial density $u_0$ on $[0,1]$, let $\mathcal H(u_0)$ be the set of reachable horizons for classical branches of the general-mobility system. The definitions introduce the supremum of this set and the property of admitting a branch with horizon strictly beyond a given time $T$.
--   $$
--   T_*=\sup\mathcal H(u_0),\qquad \exists\,T'\in\mathcal H(u_0)\ \text{with}\ T<T'.
--   $$
--   If the horizon set is nonempty and bounded above, then for each real $t<T_*$ one selects a reachable horizon strictly greater than $t$ and classical solution data for that horizon. The two resulting fields take the values of the corresponding selected solution at $(t,x)$ when $0<t<T_*$ and are both zero at all other times.
--
--   These definitions assemble positive-time slices up to the supremum from branches that reach strictly beyond each selected time. They do not assert that the supremum is attained or that the assembled fields solve the system.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMBoundedReachability.lean, lines 208-281, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_9d.hex_fe.Def_Chemotaxis_Paper2_IntervalDomainMReachability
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
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Filter Topology Set
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMContinuation
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainM intervalDomainClassicalRegularity)
/-- Supremum of the faithful reachable-horizon set. -/
noncomputable def finiteMaximalReachableHorizonM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : ℝ :=
  sSup (reachableClassicalHorizonSetM p u₀)
/-- A faithful branch exists strictly past `T`. -/
def ReachablePastM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (T : ℝ) : Prop :=
  ∃ T', T < T' ∧ ReachableClassicalHorizonM p u₀ T'
 noncomputable def pickReachableAboveM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty)
    {t : ℝ} (ht : t < finiteMaximalReachableHorizonM p u₀) :
    {T : ℝ // ReachableClassicalHorizonM p u₀ T ∧ t < T} :=
  let h : ∃ T ∈ reachableClassicalHorizonSetM p u₀, t < T :=
    (lt_csSup_iff hbdd hne).mp ht
  ⟨Classical.choose h, (Classical.choose_spec h).1,
    (Classical.choose_spec h).2⟩
 noncomputable def pickReachableAboveDataM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty)
    {t : ℝ} (ht : t < finiteMaximalReachableHorizonM p u₀) :
    ReachableClassicalSolutionDataM p u₀
      (pickReachableAboveM hbdd hne ht).1 :=
  reachableClassicalSolutionDataMOfReach
    (pickReachableAboveM hbdd hne ht).2.1
noncomputable def boundedReachableGluedUM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if h : 0 < t ∧ t < finiteMaximalReachableHorizonM p u₀ then
      (pickReachableAboveDataM hbdd hne h.2).u t x
    else 0
noncomputable def boundedReachableGluedVM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (reachableClassicalHorizonSetM p u₀))
    (hne : (reachableClassicalHorizonSetM p u₀).Nonempty) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if h : 0 < t ∧ t < finiteMaximalReachableHorizonM p u₀ then
      (pickReachableAboveDataM hbdd hne h.2).v t x
    else 0
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end


