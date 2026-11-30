-- Prove2me | solution 1 for MeasureTheory.exists_nullMeasurable_section_measure_ge
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T14:11:52.153979+00:00
-- url     : https://prove2.me/submissions/c23e792a-71e9-486f-b670-25e909ee3197

import Definitions.hex_05.hex_d5.Def_SourceProof_67f34694af5a650fd4434286
import Definitions.hex_79.hex_0c.Def_BrownianMotion_Choquet_AnalyticSet_F000
import Definitions.hex_b5.hex_65.Def_BrownianMotion_Choquet_MeasurableSection_F000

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


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ω : Ω}
  {s : Set (ℝ≥0 × Ω)}

open MeasureTheory


theorem solution (hs : IsPavingAnalytic {t | MeasurableSet t} s)
    (a : ℝ≥0∞) (ha : a < μ (Prod.snd '' s)) :
    ∃ τ : Ω → WithTop ℝ≥0, NullMeasurable τ μ ∧ (∀ ω, τ ω ≠ ⊤ → ((τ ω).untopA, ω) ∈ s) ∧
      a ≤ μ {ω | τ ω ≠ ⊤} ∧ debut s 0 ≤ τ := by
  first
  | exact Prove2MeSourceProof.h_67f34694af5a650fd4434286
  | apply Prove2MeSourceProof.h_67f34694af5a650fd4434286 <;> assumption
