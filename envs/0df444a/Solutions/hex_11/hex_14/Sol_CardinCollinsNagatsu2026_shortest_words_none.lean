-- Prove2me | solution 1 for CardinCollinsNagatsu2026.shortest_words_none
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:35:13.020142+00:00
-- url     : https://prove2.me/submissions/efa73184-c8da-413a-8c64-b0fdf9d26f16

import Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
import Mathlib

namespace CardinCollinsNagatsu2026.Thm0

open CardinCollinsNagatsu2026 Finset

theorem shortest_words_none' {Q : ℕ} (lab : Fin Q → Option (Fin 1))
    (h0 : ∀ x, lab x ≠ none) (g : ℕ) :
    (crossingWords Q g 1 lab).card = 0 := by
  have hlab : ∀ x, lab x = some 0 := by
    intro x
    cases h : lab x with
    | none => exact absurd h (h0 x)
    | some t => rw [Subsingleton.elim t 0]
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro w hw
  simp only [crossingWords, Finset.mem_filter, Finset.mem_univ, true_and] at hw
  obtain ⟨-, hw⟩ := hw
  obtain ⟨l, hl⟩ := hw 0
  apply hl
  rw [hlab, hlab]

end CardinCollinsNagatsu2026.Thm0

open CardinCollinsNagatsu2026
open Finset

theorem solution {Q : ℕ} (lab : Fin Q → Option (Fin 1))
    (h0 : ∀ x, lab x ≠ none) (g : ℕ) :
    (crossingWords Q g 1 lab).card = 0 :=
  Thm0.shortest_words_none' lab h0 g
