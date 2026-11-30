-- Prove2me | solution 1 for ProbabilityTheory.stochIoc.measurableSet_slice
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-11-28T17:41:27.411053+00:00
-- url     : https://prove2.me/submissions/83068395-5035-4386-a81a-1b992bd78b4d

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

open MeasureTheory Set

open ProbabilityTheory

variable {ι Ω : Type*} {mΩ : MeasurableSpace Ω}

variable {𝓕 : Filtration ℕ mΩ} {σ τ : Ω → ℕ∞}

theorem solution (hσ : IsStoppingTime 𝓕 σ) (hτ : IsStoppingTime 𝓕 τ) (i : ℕ) :
    MeasurableSet[𝓕 i] {ω | σ ω ≤ i ∧ i < τ ω} := by
  have hset : {ω | σ ω ≤ i ∧ i < τ ω} = {ω | σ ω ≤ i} ∩ {ω | τ ω ≤ i}ᶜ := by
    ext ω; simp [not_le]
  rw [hset]
  exact (hσ.measurableSet_le i).inter (hτ.measurableSet_le i).compl
