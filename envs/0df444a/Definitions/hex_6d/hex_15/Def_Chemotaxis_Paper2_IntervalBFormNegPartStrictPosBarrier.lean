-- Prove2me | Definitions.hex_6d.hex_15.Def_Chemotaxis_Paper2_IntervalBFormNegPartStrictPosBarrier
-- name    : Chemotaxis_Paper2_IntervalBFormNegPartStrictPosBarrier
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:05:29.187583+00:00
-- url     : https://prove2.me/theorems/6d153143-45ca-5751-90d4-f62e527fc6ba
-- title:
--   Strict Neumann heat positivity and nonnegativity of lifted initial data
-- statement:
--   For $t>0$, let $f$ be continuous and nonnegative on $[0,1]$ and positive at some point of $[0,1]$. The full Neumann heat semigroup evaluated at $x\in\mathbb R$ then satisfies
--
--   $$
--   S_t f(x)>0.
--   $$
--
--   A separate auxiliary fact concerns an initial datum $u_0$ satisfying the positive initial datum condition on the interval. Its lift $\widetilde u_0$ to the real spatial variable satisfies
--
--   $$
--   \widetilde u_0(y)\ge0\qquad\text{for every }y\in[0,1].
--   $$
--
--   The lift result supplies the nonnegativity hypothesis on the interval. The semigroup result supplies strict positivity at positive times for the lower barrier when the continuity and positivity-somewhere hypotheses also hold.
-- source:
--   Chemotaxis/Paper2/IntervalBFormNegPartStrictPosBarrier.lean, lines 22-83, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_11.hex_67.Def_Chemotaxis_PDE_Interval_IntervalSemigroupConeAtoms
import Definitions.hex_8c.hex_16.Def_Chemotaxis_Paper2_IntervalMildPicardThreshold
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
open Filter Topology Set
open Chemotaxis.IntervalDomain (intervalDomain intervalDomainLift intervalDomainPoint)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalMildPicardThreshold (unitClip unitClip_continuous unitClip_of_mem)
open Chemotaxis.Paper2
noncomputable section
namespace Chemotaxis.Paper2.BFormPositiveDatumNegPart
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Strict positivity of the full Neumann heat semigroup for nonnegative data
that is positive somewhere on `[0,1]`.  This exposes the kernel-positivity
route (`heatKernel_pos` inside `IntervalSemigroupConeAtoms`) in the shape needed
by the lower-barrier argument. -/
theorem intervalFullSemigroupOperator_pos_of_nonneg_nonzero
    {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hf_nonneg : ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f y)
    (hf_pos_somewhere : ∃ y₀ ∈ Set.Icc (0 : ℝ) 1, 0 < f y₀)
    (x : ℝ) :
    0 < intervalFullSemigroupOperator t f x := by
  rcases hf_pos_somewhere with ⟨y₀, hy₀, hy₀_pos⟩
  exact Chemotaxis.IntervalSemigroupConeAtoms.intervalFullSemigroupOperator_pos
    ht hf_cont hf_nonneg hy₀ hy₀_pos x
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem positiveInitialDatum_intervalDomainLift_nonneg
    {u₀ : intervalDomainPoint → ℝ}
    (hu₀ : PositiveInitialDatum intervalDomain u₀) :
    ∀ y ∈ Set.Icc (0 : ℝ) 1, 0 ≤ intervalDomainLift u₀ y := by
  have hcont : Continuous u₀ := hu₀.admissible.2
  set f₀ : ℝ → ℝ := fun y => u₀ (unitClip y) with hf₀_def
  have hf₀_cont : Continuous f₀ := hcont.comp unitClip_continuous
  have hf₀_pos : ∀ y ∈ Set.Ioo (0 : ℝ) 1, 0 < f₀ y := by
    intro y hy
    have hy' : y ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hy
    rw [hf₀_def]
    simp only [unitClip_of_mem hy']
    exact hu₀.pos hy
  have hne0 : (nhdsWithin (0 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact Set.left_mem_Icc.mpr (by norm_num))
  have hne1 : (nhdsWithin (1 : ℝ) (Set.Ioo (0 : ℝ) 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact Set.right_mem_Icc.mpr (by norm_num))
  have h0 : 0 ≤ f₀ 0 := by
    have htend : Filter.Tendsto f₀ (nhdsWithin 0 (Set.Ioo (0 : ℝ) 1))
        (nhds (f₀ 0)) :=
      (hf₀_cont.tendsto 0).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf₀_pos y hy).le
  have h1 : 0 ≤ f₀ 1 := by
    have htend : Filter.Tendsto f₀ (nhdsWithin 1 (Set.Ioo (0 : ℝ) 1))
        (nhds (f₀ 1)) :=
      (hf₀_cont.tendsto 1).mono_left nhdsWithin_le_nhds
    apply ge_of_tendsto htend
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (hf₀_pos y hy).le
  intro y hy
  have hLift_eq : intervalDomainLift u₀ y = f₀ y := by
    simp only [intervalDomainLift, dif_pos hy, hf₀_def, unitClip_of_mem hy]
  rw [hLift_eq]
  rcases lt_or_eq_of_le hy.1 with h0y | h0y
  · rcases lt_or_eq_of_le hy.2 with hy1 | hy1
    · exact (hf₀_pos y ⟨h0y, hy1⟩).le
    · rw [hy1]
      exact h1
  · rw [← h0y]
    exact h0
end Chemotaxis.Paper2.BFormPositiveDatumNegPart
end
end


