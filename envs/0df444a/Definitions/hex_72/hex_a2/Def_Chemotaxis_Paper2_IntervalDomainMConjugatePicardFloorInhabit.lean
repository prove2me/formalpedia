-- Prove2me | Definitions.hex_72.hex_a2.Def_Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
-- name    : Chemotaxis_Paper2_IntervalDomainMConjugatePicardFloorInhabit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:20:15.457919+00:00
-- url     : https://prove2.me/theorems/72a293b9-344a-5566-9f13-6f51718a46be
-- title:
--   Picard trajectories and mild solutions with a positive lower bound
-- statement:
--   For general $m$, the homogeneous trajectory $S(t)u_0$ supplies the starting function for Picard iteration, and the nonlinear Picard map sends a trial trajectory to the conjugate Duhamel expression for that trajectory. The mild-solution data specify a trajectory satisfying the conjugate mild equation and the required continuity condition, together with $T>0$, $M>0$ and $c>0$ such that
--   $$
--   \forall t\in(0,T]\ \forall x\in[0,1],\qquad |u(t,x)|\le M\quad\text{and}\quad c\le u(t,x).
--   $$
--   An auxiliary fact gives $c\le M$. For continuous $u_0$, the positive-lower-bound Picard data for these two maps determine mild-solution data of this kind.
--
--   These definitions specify the iteration and the class of mild solutions it yields, with a positive lower bound and a finite upper bound on the entire positive-time interval.
-- source:
--   Chemotaxis/Paper2/IntervalDomainMConjugatePicardFloorInhabit.lean, lines 48-446, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_28.hex_2c.Def_Chemotaxis_PDE_Interval_PositiveFloorPicard
import Definitions.hex_29.hex_d0.Def_Chemotaxis_Paper2_IntervalDomainMConjugateDuhamelMap
import Definitions.hex_a1.hex_43.Def_Chemotaxis_Paper2_IntervalPicardIterateInitialApproach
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
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.PDE.PositiveFloorPicard
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalFullSemigroupOperator_Linfty_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM IntervalConjugateMildSolutionM
  chemFluxMLifted_abs_le_of_pos_slice chemFluxMLifted_uncurry_measurable
  chemFluxMLifted_integrable_of_pos_slice)
open Chemotaxis.IntervalMildPicardThreshold (intervalFullSemigroupOperator_joint_measurable_prime
  intervalDomainLift_measurable_of_continuous_prime logisticLifted_joint_measurable_prime)
open Chemotaxis.IntervalDuhamelIntegrability (intervalFullSemigroupOperator_continuous_of_bounded)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Homogeneous starting trajectory for the faithful general-`m` Picard
iteration. -/
def conjugateMBase (u₀ : intervalDomainPoint → ℝ) : Trajectory :=
  fun t x ↦ intervalFullSemigroupOperator t (intervalDomainLift u₀) x.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Faithful general-`m` nonlinear Picard operator. -/
def conjugateMPhi (p : CM2Params) (u₀ : intervalDomainPoint → ℝ) :
    Trajectory → Trajectory :=
  fun w t x ↦ intervalConjugateDuhamelMapM p u₀ w t x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- A genuine mild solution record for the faithful general-`m` B-form map. -/
structure ConjugateMildSolutionDataM (p : CM2Params)
    (u₀ : intervalDomainPoint → ℝ) where
  T : ℝ
  hT : 0 < T
  M : ℝ
  hM : 0 < M
  c : ℝ
  hc : 0 < c
  u : Trajectory
  hmild : IntervalConjugateMildSolutionM p T u₀ u
  hbound : ∀ t, 0 < t → t ≤ T → ∀ x, |u t x| ≤ M
  hfloor : ∀ t, 0 < t → t ≤ T → ∀ x, c ≤ u t x
  hcont : HasContinuousSlices T u
  hmeas : HasJointMeasurability u
  datum_bound : ∀ x, |u₀ x| ≤ M
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The positive strip recorded by a mild solution is nonempty. -/
theorem ConjugateMildSolutionDataM.floor_le_bound
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (D : ConjugateMildSolutionDataM p u₀) : D.c ≤ D.M := by
  let x0 : intervalDomainPoint := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  exact (D.hfloor D.T D.hT le_rfl x0).trans
    ((le_abs_self _).trans (D.hbound D.T D.hT le_rfl x0))
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Package the generic fixed point as the faithful general-`m` mild solution
record. -/
def conjugateMildSolutionDataM_of_picardData
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (hu₀_cont : Continuous u₀)
    (D : PositiveFloorPicardData (conjugateMBase u₀) (conjugateMPhi p u₀)) :
    ConjugateMildSolutionDataM p u₀ := by
  let F := fixedPointData D
  have hdatum : ∀ x : intervalDomainPoint, |u₀ x| ≤ D.M := by
    intro x
    refine le_of_forall_pos_le_add ?_
    intro ε hε
    obtain ⟨δ, hδ, hclose⟩ :=
      Chemotaxis.IntervalPicardIterateInitialApproach.semigroup_initialApproach
        p hu₀_cont ε hε
    let t₀ : ℝ := min (δ / 2) D.T
    have ht₀ : 0 < t₀ := lt_min (by linarith) D.hT
    have ht₀T : t₀ ≤ D.T := min_le_right _ _
    have ht₀δ : t₀ < δ :=
      lt_of_le_of_lt (min_le_left _ _) (by linarith)
    have hball := D.hbase_ball t₀ ht₀ ht₀T x
    have hnear := hclose t₀ ht₀ ht₀δ x
    have htri : |u₀ x| ≤
        |u₀ x - conjugateMBase u₀ t₀ x| +
          |conjugateMBase u₀ t₀ x| := by
      have h := abs_add_le
        (u₀ x - conjugateMBase u₀ t₀ x)
        (conjugateMBase u₀ t₀ x)
      simpa using h
    have hnear' : |u₀ x - conjugateMBase u₀ t₀ x| < ε := by
      simpa [conjugateMBase, abs_sub_comm] using hnear
    linarith
  exact {
    T := F.T, hT := F.hT, M := F.M, hM := F.hM, c := F.c, hc := F.hc
    u := F.u
    hmild := by
      intro t ht htT x
      simpa [conjugateMPhi] using F.hfixed t ht htT x
    hbound := F.hbound
    hfloor := F.hfloor
    hcont := F.hcont
    hmeas := F.hmeas
    datum_bound := hdatum }
end Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
end
end


