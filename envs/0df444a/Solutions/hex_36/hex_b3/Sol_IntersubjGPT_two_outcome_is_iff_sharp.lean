-- Prove2me | solution 1 for IntersubjGPT.two_outcome_is_iff_sharp
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:06:45.070572+00:00
-- url     : https://prove2.me/submissions/a4abcff8-1922-4adc-a1e3-641470009bc5

import Mathlib
import Definitions.hex_b9.hex_97.Def_IntersubjGPT_Measurements
import Definitions.hex_78.hex_63.Def_IntersubjGPT_GPTSystem
import Theorems.hex_15.hex_0b.Thm_IntersubjGPT_lemma_5

open IntersubjGPT
/-- End Matter, p. 8 (after Lemma 5). A two-outcome measurement is α-intersubjective if and
only if it is `(1 + α)/2`-sharp, for every real `α`. -/
theorem solution {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (Sys : GPTSystem E)
    {X : Type*} [Fintype X] (hX : Fintype.card X = 2) (A : X → Sys.S → ℝ)
    (hA : A ∈ Meas (effects Sys.S) 1 X) (α : ℝ) :
    IsAlphaIntersubjective (effects Sys.S) 1 α A ↔ IsAlphaSharp (effects Sys.S) 1 ((1 + α) / 2) A := by
  constructor
  · intro hI
    exact (lemma_5 Sys A hA α).2 hI
  · intro hS
    have := (lemma_5 Sys A hA ((1 + α) / 2)).1 hS
    have e : (1 : ℝ) - ((Fintype.card X : ℝ) ^ 2 - (Fintype.card X : ℝ)) * (1 - (1 + α) / 2) = α := by
      rw [hX]; push_cast; ring
    rw [e] at this
    exact this
