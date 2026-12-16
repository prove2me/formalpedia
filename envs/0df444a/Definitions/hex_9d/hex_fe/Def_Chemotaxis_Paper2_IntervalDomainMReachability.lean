-- Prove2me | Definitions.hex_9d.hex_fe.Def_Chemotaxis_Paper2_IntervalDomainMReachability
-- name    : Chemotaxis_Paper2_IntervalDomainMReachability
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:17:21.929122+00:00
-- url     : https://prove2.me/theorems/9dfe2bd8-c933-5e50-a799-7e3d1211d932
-- title:
--   Reachable classical horizons and overlap agreement
-- statement:
--   For fixed model parameters and prescribed initial density $u_0$ on $I=[0,1]$, a horizon $T$ is reachable if $T>0$ and there exists a pair $(u,v)$ solving the classical parabolic–elliptic problem on $(0,T)$ with homogeneous Neumann conditions on $I$ and with density trace $u_0$ at time zero. The collection defines the set of all such horizons and the condition that every $T>0$ belongs to it. A witness at a reachable horizon consists of the positive horizon, both fields, their classical solution property, and the prescribed trace. Overlap uniqueness is a separate condition quantified over every two reachable horizons and every pair of witnesses for the same datum. It requires
--   $$
--   (u_1(t,x),v_1(t,x))=(u_2(t,x),v_2(t,x))\qquad\text{for every }0<t<\min(T_1,T_2)\text{ and every }x\in I.
--   $$
--   Under reachability at every positive horizon, the two candidate global fields at $t>0$ are taken from the same witness at horizon $t+1$ and are both set to zero for $t\le0$.
--
--   These definitions distinguish existence at each finite horizon from agreement of the finite-horizon solutions on their common positive-time domains. The selected fields specify the candidate to which overlap agreement can be applied.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMReachability.lean, lines 25-257, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
import Definitions.hex_8d.hex_69.Def_Chemotaxis_Paper2_GlobalExistenceCriteria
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
open Chemotaxis.IntervalDomain (intervalDomainPoint intervalDomainLift intervalDomainLaplacian intervalDomainChemotaxisDivM
  intervalDomain intervalDomainM)
/-- A horizon on which the faithful general-`m` classical Cauchy problem has
been realized with the prescribed initial trace. -/
def ReachableClassicalHorizonM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (T : ℝ) : Prop :=
  0 < T ∧
    ∃ u v : ℝ → intervalDomainPoint → ℝ,
      IsPaper2ClassicalSolution intervalDomainM p T u v ∧
      InitialTrace intervalDomainM u₀ u
/-- Set of all reachable faithful general-`m` horizons. -/
def reachableClassicalHorizonSetM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : Set ℝ :=
  {T | ReachableClassicalHorizonM p u₀ T}
/-- The unbounded branch of maximal continuation. -/
def ReachableArbitrarilyLongM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : Prop :=
  ∀ T > 0, ReachableClassicalHorizonM p u₀ T
/-- Structured finite-horizon witness. -/
structure ReachableClassicalSolutionDataM
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) (T : ℝ) where
  T_pos : 0 < T
  u : ℝ → intervalDomainPoint → ℝ
  v : ℝ → intervalDomainPoint → ℝ
  sol : IsPaper2ClassicalSolution intervalDomainM p T u v
  trace : InitialTrace intervalDomainM u₀ u
/-- Repackage a reachable horizon as canonical choice data. -/
noncomputable def reachableClassicalSolutionDataMOfReach
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ} {T : ℝ}
    (hreach : ReachableClassicalHorizonM p u₀ T) :
    ReachableClassicalSolutionDataM p u₀ T :=
  { T_pos := hreach.1
    u := Classical.choose hreach.2
    v := Classical.choose (Classical.choose_spec hreach.2)
    sol := (Classical.choose_spec (Classical.choose_spec hreach.2)).1
    trace := (Classical.choose_spec (Classical.choose_spec hreach.2)).2 }
/-- Datum-specific overlap uniqueness interface for faithful branches. -/
def IntervalMClassicalSolutionOverlapUniqueAt
    (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) : Prop :=
  ∀ {T₁ T₂ : ℝ}
    (d₁ : ReachableClassicalSolutionDataM p u₀ T₁)
    (d₂ : ReachableClassicalSolutionDataM p u₀ T₂),
      ∀ t, 0 < t → t < min T₁ T₂ →
        ∀ x : intervalDomainPoint,
          d₁.u t x = d₂.u t x ∧ d₁.v t x = d₂.v t x
/-- Canonical glued cell density, choosing the reachable horizon `t+1`. -/
noncomputable def reachableArbitrarilyLongGluedUM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hreach : ReachableArbitrarilyLongM p u₀) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if ht : 0 < t then
      (reachableClassicalSolutionDataMOfReach
        (hreach (t + 1) (by linarith))).u t x
    else 0
/-- Canonical glued chemical field, using the same finite witness. -/
noncomputable def reachableArbitrarilyLongGluedVM
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hreach : ReachableArbitrarilyLongM p u₀) :
    ℝ → intervalDomainPoint → ℝ :=
  fun t x =>
    if ht : 0 < t then
      (reachableClassicalSolutionDataMOfReach
        (hreach (t + 1) (by linarith))).v t x
    else 0
end Chemotaxis.Paper2.IntervalDomainMContinuation
end
end


