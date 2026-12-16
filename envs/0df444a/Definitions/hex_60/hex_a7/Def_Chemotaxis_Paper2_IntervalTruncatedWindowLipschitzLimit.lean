-- Prove2me | Definitions.hex_60.hex_a7.Def_Chemotaxis_Paper2_IntervalTruncatedWindowLipschitzLimit
-- name    : Chemotaxis_Paper2_IntervalTruncatedWindowLipschitzLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:28.032206+00:00
-- url     : https://prove2.me/theorems/60a77b23-64be-5e3b-919e-b6bf77a27286
-- title:
--   Spatial Lipschitz bound for the truncated Picard limit on a time window
-- statement:
--   Let $T$ be the existence time and let $G\ge 0$ be a common spatial gradient bound for the truncated Picard iterates on $[\ell,h]$. At each time $t$ satisfying $0<t\le T$ and $\ell\le t\le h$, the lifted limit $u$ satisfies
--   $$
--   |u(t,x)-u(t,y)|\le G|x-y|\qquad\text{for all }x,y\in[0,1].
--   $$
--   An auxiliary continuity fact identifies a continuous interval profile with a lift that is continuous on the closed interval.
--
--   The result transfers the common iterate bound to the limiting profile with the same constant and includes both spatial endpoints.
-- source:
--   Chemotaxis/Paper2/IntervalTruncatedWindowLipschitzLimit.lean, lines 34-134, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
import Definitions.hex_03.hex_94.Def_Chemotaxis_Paper2_IntervalBFormTruncatedPicard
import Definitions.hex_e6.hex_00.Def_Chemotaxis_Paper2_IntervalTruncatedGradientWindow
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
open scoped BigOperators Topology Real
noncomputable section
namespace Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalMildPicard (HasJointMeasurability)
open Chemotaxis.Paper2.BFormPositiveDatumNegPart (truncatedConjugatePicardIter truncatedConjugatePicardIter_ball
  truncatedConjugatePicardIter_geometric truncatedConjugatePicardLimit
  truncatedConjugatePicardIter_pointwise_convergent TruncatedConjugateMildExistenceData)
open Chemotaxis.Paper2.TruncatedGradientWindow
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem lift_continuousOn_Icc_of_continuous_from_e3afebf4f4
    {g : intervalDomainPoint → ℝ} (hg : Continuous g) :
    ContinuousOn (intervalDomainLift g) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hres : Set.domRestrict (Set.Icc (0 : ℝ) 1) (intervalDomainLift g) = g := by
    funext z
    obtain ⟨z, hz⟩ := z
    change intervalDomainLift g z = g ⟨z, hz⟩
    rw [intervalDomainLift, dif_pos hz]
  rw [hres]
  exact hg
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A uniform iterate gradient bound on a window passes to a spatial
Lipschitz bound for the truncated Picard limit at every time in that window. -/
theorem truncatedPicardLimit_lipschitzOn_of_window_grad
    {p : CM2Params} {u₀ : intervalDomainPoint → ℝ}
    (DT : TruncatedConjugateMildExistenceData p u₀)
    {lo hi t G : ℝ}
    (ht : 0 < t) (htT : t ≤ DT.T)
    (htlo : lo ≤ t) (hthi : t ≤ hi) (hG : 0 ≤ G)
    (hgrad : ∀ n : ℕ,
      IterGradOnWindow
        (fun n s => truncatedConjugatePicardIter p u₀ n s) lo hi n G) :
    ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
      |intervalDomainLift
          ((truncatedConjugatePicardLimit p u₀ DT.T) t) x -
        intervalDomainLift
          ((truncatedConjugatePicardLimit p u₀ DT.T) t) y|
        ≤ G * |x - y| := by
  have hiter_lip : ∀ n : ℕ,
      ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |intervalDomainLift (truncatedConjugatePicardIter p u₀ n t) x -
          intervalDomainLift (truncatedConjugatePicardIter p u₀ n t) y|
          ≤ G * |x - y| := by
    intro n x hx y hy
    have hgt := hgrad n t htlo hthi
    let f : ℝ → ℝ :=
      intervalDomainLift (truncatedConjugatePicardIter p u₀ n t)
    have hda : ∀ z ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ f z := by
      intro z hz
      simpa [f] using hgt.2 z hz
    have hlip_open : LipschitzOnWith ⟨G, hG⟩ f (Set.Ioo (0 : ℝ) 1) :=
      Convex.lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (convex_Ioo (0 : ℝ) 1)
        (fun z hz => (hda z hz).hasDerivAt.hasDerivWithinAt)
        (fun z _ => by exact_mod_cast (hgt.1 z))
    have hcont_n : Continuous (truncatedConjugatePicardIter p u₀ n t) :=
      (truncatedConjugatePicardIter_ball p u₀ DT.hbase_ball DT.hbase_cont
        DT.hmapsTo DT.hcont_preserved DT.hbase_meas DT.hmeas_preserved n).2
        t ht htT
    have hcont : ContinuousOn f (Set.Icc (0 : ℝ) 1) := by
      simpa [f] using _root_.Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap.lift_continuousOn_Icc_of_continuous_from_e3afebf4f4 hcont_n
    have hlip_closed : LipschitzOnWith ⟨G, hG⟩ f (Set.Icc (0 : ℝ) 1) := by
      rw [← closure_Ioo (zero_ne_one' ℝ)]
      exact hlip_open.closure (by
        simpa [closure_Ioo (zero_ne_one' ℝ)] using hcont)
    have hdist := hlip_closed.dist_le_mul x hx y hy
    have hsimpa := hdist
    simp only [Real.dist_eq, ge_iff_le, f] at hsimpa ⊢; exact hsimpa
  intro x hx y hy
  have hball_cont := fun n =>
    truncatedConjugatePicardIter_ball p u₀ DT.hbase_ball DT.hbase_cont
      DT.hmapsTo DT.hcont_preserved DT.hbase_meas DT.hmeas_preserved n
  have hball := fun n => (hball_cont n).1
  have hcont_iterates := fun n => (hball_cont n).2
  have hmeas_iterates : ∀ n,
      HasJointMeasurability (truncatedConjugatePicardIter p u₀ n) := by
    intro n
    induction n with
    | zero => exact DT.hbase_meas
    | succ n ih => exact DT.hmeas_preserved _ ih
  have hgeom := truncatedConjugatePicardIter_geometric p u₀ DT.hK_nn hball
    hcont_iterates hmeas_iterates DT.hcontr DT.hC₀ DT.hbase_diff
  have hconv := truncatedConjugatePicardIter_pointwise_convergent
    p u₀ DT.hK DT.hK_nn DT.hC₀ (fun n => hgeom n) t ht htT
  have hlim_x : Filter.Tendsto
      (fun n => intervalDomainLift (truncatedConjugatePicardIter p u₀ n t) x)
      Filter.atTop (nhds (intervalDomainLift
        ((truncatedConjugatePicardLimit p u₀ DT.T) t) x)) := by
    unfold intervalDomainLift truncatedConjugatePicardLimit
    simp only [dif_pos hx, ht, htT, and_self, ite_true]
    exact tendsto_nhds_limUnder (hconv ⟨x, hx⟩)
  have hlim_y : Filter.Tendsto
      (fun n => intervalDomainLift (truncatedConjugatePicardIter p u₀ n t) y)
      Filter.atTop (nhds (intervalDomainLift
        ((truncatedConjugatePicardLimit p u₀ DT.T) t) y)) := by
    unfold intervalDomainLift truncatedConjugatePicardLimit
    simp only [dif_pos hy, ht, htT, and_self, ite_true]
    exact tendsto_nhds_limUnder (hconv ⟨y, hy⟩)
  have hlim_diff : Filter.Tendsto
      (fun n => |intervalDomainLift
          (truncatedConjugatePicardIter p u₀ n t) x -
        intervalDomainLift
          (truncatedConjugatePicardIter p u₀ n t) y|)
      Filter.atTop (nhds (|intervalDomainLift
        ((truncatedConjugatePicardLimit p u₀ DT.T) t) x -
        intervalDomainLift
          ((truncatedConjugatePicardLimit p u₀ DT.T) t) y|)) :=
    (hlim_x.sub hlim_y).abs
  exact le_of_tendsto hlim_diff
    (Filter.Eventually.of_forall (fun n => hiter_lip n x hx y hy))
end Chemotaxis.Paper2.TruncatedPositiveTimeBootstrap
end
end


