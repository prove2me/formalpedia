-- Prove2me | Definitions.hex_7a.hex_6d.Def_Chemotaxis_PDE_Interval_CoupledClassicalRegularity
-- name    : Chemotaxis_PDE_Interval_CoupledClassicalRegularity
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:43.494405+00:00
-- url     : https://prove2.me/theorems/7a6d1b2f-b4f6-544c-bae1-87a7164ea3dc
-- title:
--   Componentwise Classical Regularity on the Unit Interval
-- statement:
--   Classical regularity for the density $u$ and the signal $v$ over a time horizon $T$ is organized into seven conditions. The supplied excerpt displays the interior spatial condition, with tildes denoting zero extension.
--
--   $$
--   \forall t\in(0,T),\qquad \widetilde u(t,\cdot)\in C^2((0,1))\quad\text{and}\quad \widetilde v(t,\cdot)\in C^2((0,1))
--   $$
--
--   This definition separates the requirements of classical regularity so that each can be stated and checked individually.
-- source:
--   Chemotaxis/PDE/Interval/CoupledClassicalRegularity.lean, lines 28-92, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_2e.hex_dd.Def_Chemotaxis_PDE_Interval_IntervalDomain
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open MeasureTheory
open scoped Topology
noncomputable section
namespace Chemotaxis.IntervalCoupledRegularityBootstrap
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2
/-- The seven explicit conjuncts of `intervalDomainClassicalRegularity`.
This is the PAR decomposition of the `classicalRegularity` field. -/
structure IntervalClassicalRegularityAtoms
    (T : ℝ) (u v : ℝ → intervalDomainPoint → ℝ) : Prop where
  interiorC2 :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Ioo (0 : ℝ) 1) ∧
        ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Set.Ioo (0 : ℝ) 1)
  timeC1 :
    ∀ x : intervalDomainPoint, ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (DifferentiableAt ℝ (fun s : ℝ => u s x) t ∧
          DifferentiableAt ℝ (fun s : ℝ => v s x) t) ∧
        (ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => u r x) s)
            (Set.Ioo (0 : ℝ) T) ∧
          ContinuousOn (fun s : ℝ => deriv (fun r : ℝ => v r x) s)
            (Set.Ioo (0 : ℝ) T))
  jointTimeDeriv :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (v s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Ioo (0 : ℝ) 1)
  neumannLimits :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (Filter.Tendsto (deriv (intervalDomainLift (u t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (deriv (intervalDomainLift (u t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0)) ∧
      (Filter.Tendsto (deriv (intervalDomainLift (v t)))
          (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) ∧
        Filter.Tendsto (deriv (intervalDomainLift (v t)))
          (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
  closedC2 :
    ∀ t : ℝ, t ∈ Set.Ioo (0 : ℝ) T →
      (ContDiffOn ℝ 2 (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (u t)) 0 = 0 ∧
          deriv (intervalDomainLift (u t)) 1 = 0) ∧
        (ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) ∧
          deriv (intervalDomainLift (v t)) 0 = 0 ∧
          deriv (intervalDomainLift (v t)) 1 = 0)
  closedJointTimeDeriv :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (u s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) =>
            deriv (fun s : ℝ => intervalDomainLift (v s) x) t))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
  jointValue :
    ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (u t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1) ∧
      ContinuousOn
        (Function.uncurry
          (fun (t : ℝ) (x : ℝ) => intervalDomainLift (v t) x))
        (Set.Ioo (0 : ℝ) T ×ˢ Set.Icc (0 : ℝ) 1)
end Chemotaxis.IntervalCoupledRegularityBootstrap
end
end


