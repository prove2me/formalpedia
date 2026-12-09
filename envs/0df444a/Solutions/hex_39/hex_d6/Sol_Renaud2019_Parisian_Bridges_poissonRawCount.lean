-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.poissonRawCount
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:17:04.748524+00:00
-- url     : https://prove2.me/submissions/f97dcf61-e72a-4ecc-a8be-d07227877506

import Definitions.hex_ed.hex_50.Def_LeanLevy_RandomMeasure_PoissonRandomMeasure
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

theorem solution {Ξ E : Type} [MeasurableSpace Ξ] [MeasurableSpace E]
    (K : ℕ → Ξ → ℕ) (X : ℕ → ℕ → Ξ → E) (η : Ξ)
    (B : Set E) (hB : MeasurableSet B) :
    poissonRandomMeasure K X η B =
      (Measure.count : Measure (ℕ × ℕ)) {i | i.2 < K i.1 η ∧ X i.1 i.2 η ∈ B} := by
  classical
  let A : Set (ℕ × ℕ) := {i | i.2 < K i.1 η ∧ X i.1 i.2 η ∈ B}
  have hA : MeasurableSet A := MeasurableSet.of_discrete
  rw [poissonRandomMeasure, Measure.count, Measure.sum_apply _ hA, ENNReal.tsum_prod']
  rw [Measure.sum_apply _ hB]
  refine tsum_congr fun k => ?_
  rw [Measure.sum_apply _ hB]
  refine tsum_congr fun n => ?_
  rw [Measure.dirac_apply' _ hA]
  by_cases hn : n < K k η
  · rw [if_pos hn, Measure.dirac_apply' _ hB]
    by_cases h : X k n η ∈ B <;> simp [A, hn, h]
  · simp [A, hn]
