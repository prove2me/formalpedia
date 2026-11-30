-- Prove2me | Definitions.hex_38.hex_64.Def_SourceProof_8cbe83913733b5ac99ed4616
-- name    : SourceProof_8cbe83913733b5ac99ed4616
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:47:37.250596+00:00
-- url     : https://prove2.me/theorems/3864e011-1169-5346-be11-bdc6ea6bd8b1
-- title:
--   Source proof: exists measurable section measure ge
-- statement:
--   This module preserves the source proof of exists measurable section measure ge in the Measurable Section development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Choquet/MeasurableSection.lean#L150-L193

import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_39.hex_e0.Def_BrownianMotion_Choquet_Debut_F000
import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002
import Definitions.hex_5d.hex_e6.Def_BrownianMotion_Choquet_Debut_F003
import Definitions.hex_05.hex_d5.Def_SourceProof_67f34694af5a650fd4434286

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Measurable section theorems

Let `s` be a subset of `ℝ≥0 × Ω` that is analytic for the paving of measurable sets (for example a
measurable set) and let `μ` be an s-finite measure on `Ω`. We prove that there is a measurable
`τ : Ω → WithTop ℝ≥0` whose graph is contained in `s` where `τ ≠ ⊤`, and such that `τ ω ≠ ⊤` for
`μ`-almost every `ω` in the projection of `s` on `Ω`.

For a subset `s` of `𝓨 × Ω` with `𝓨` a nonempty standard Borel space, we obtain a measurable
`τ : Ω → 𝓨` and a measurable set `A`, almost everywhere equal to the projection of `s`, such that
`(τ ω, ω) ∈ s` for `ω ∈ A`.

## Main statements

* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left_nnreal`: measurable section
  theorem for an analytic subset of `ℝ≥0 × Ω`.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right_nnreal`: the same for an analytic
  subset of `Ω × ℝ≥0`.
* `MeasurableSet.exists_measurable_section_left_nnreal`,
  `MeasurableSet.exists_measurable_section_right_nnreal`: the same for measurable sets.
* `MeasureTheory.IsPavingAnalytic.exists_measurable_section_left`,
  `MeasureTheory.IsPavingAnalytic.exists_measurable_section_right`,
  `MeasurableSet.exists_measurable_section_left`, `MeasurableSet.exists_measurable_section_right`:
  measurable section theorems for subsets of `𝓨 × Ω` and `Ω × 𝓨`, with `𝓨` a nonempty standard
  Borel space.

## Implementation notes

The section is obtained as the infimum of a sequence of measurable sections: at each step, we use
Choquet's capacitability theorem to get a measurable section of the part of `s` above the set where
the previous sections are `⊤`, defined on a set of at least half the measure of the projection of
that part.

For a standard Borel space `𝓨`, we embed `𝓨` in `ℝ≥0` and use the result for `ℝ≥0`. The section
is a function `Ω → 𝓨` together with the measurable set on which it is a section, rather than a
function `Ω → Option 𝓨`, since `Option 𝓨` has no measurable space structure in Mathlib.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][he2019semimartingale]
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}

namespace MeasureTheory


theorem _root_.Prove2MeSourceProof.h_8cbe83913733b5ac99ed4616 (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (a : ℝ≥0∞) (ha : a < μ (Prod.snd '' s)) :
    ∃ τ : Ω → WithTop ℝ≥0, Measurable τ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      a ≤ μ {ω | τ ω ≠ ⊤} ∧ debut s 0 ≤ τ := by
  obtain ⟨τ, hτ_null, hτ_mem, hτ_le, hτ_ge⟩ := _root_.Prove2MeSourceProof.h_67f34694af5a650fd4434286 hs a ha
  let τ' := hτ_null.aemeasurable.mk
  let N := toMeasurable μ {ω | τ ω ≠ τ' ω}
  have hN_meas : MeasurableSet N := by simp [N]
  have hμN : μ N = 0 := by
    simp only [N]
    rw [measure_toMeasurable, ← ae_iff]
    exact hτ_null.aemeasurable.ae_eq_mk
  have h_not_mem ω (hω : ω ∉ N) : τ ω = τ' ω := by
    have : ω ∉ {ω | τ ω ≠ τ' ω} := fun h_subset ↦ hω (subset_toMeasurable _ _ h_subset)
    simpa
  classical
  let τ'' := fun ω ↦ if ω ∈ N then ⊤ else τ' ω
  refine ⟨τ'', ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite hN_meas (by fun_prop) hτ_null.aemeasurable.measurable_mk
  · simp only [τ'']
    intro ω
    split_ifs with hω
    · simp
    · simpa [← h_not_mem ω hω] using hτ_mem ω
  · simp only [ne_eq, ite_eq_left_iff, Classical.not_imp, τ'']
    refine hτ_le.trans_eq ?_
    calc μ {ω | τ ω ≠ ⊤}
    _ = μ {ω | ω ∉ N ∧ τ ω ≠ ⊤} := by
      symm
      rw [Set.ofPred_and]
      exact Measure.measure_inter_eq_of_ae (measure_eq_zero_iff_ae_notMem.mp hμN)
    _ = μ {ω | ω ∉ N ∧ τ' ω ≠ ⊤} := by
      congr with ω
      simp only [ne_eq, and_congr_right_iff]
      intro hω
      simp only [← h_not_mem ω hω]
  · intro ω
    by_cases hωN : ω ∈ N
    · simp [τ'', hωN]
    · simp only [hωN, ↓reduceIte, ← h_not_mem ω hωN, τ'']
      exact hτ_ge ω
/-! ### Measurable section theorem for a standard Borel space -/

end MeasureTheory


