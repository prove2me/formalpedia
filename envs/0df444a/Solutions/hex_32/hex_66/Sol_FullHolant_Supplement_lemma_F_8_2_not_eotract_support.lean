-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_8_2_not_eotract_support
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:14:27.812138+00:00
-- url     : https://prove2.me/submissions/c38a17c0-76c3-4751-b2d1-524a79f655ab

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card

open Finset

theorem solution :
    ∀ ε : ℤ, ε = 1 ∨ ε = -1 →
      ∃ α β γ : Fin 4 → Bool,
        (univ.filter fun k => α k = true).card = 2 ∧
        (univ.filter fun k => β k = true).card = 2 ∧
        (univ.filter fun k => γ k = true).card = 2 ∧
        (univ.filter fun k => (α k ^^ β k ^^ γ k) = true).card ≠ 2 ∧
        ¬ (0 < ε * (2 * ((univ.filter fun k => (α k ^^ β k ^^ γ k) = true).card : ℤ) - 4)) := by
  intro ε hε
  rcases hε with rfl | rfl
  · exact ⟨![true, true, false, false], ![true, false, true, false], ![false, true, true, false],
      by decide, by decide, by decide, by decide, by decide⟩
  · exact ⟨![false, false, true, true], ![false, true, false, true], ![true, false, false, true],
      by decide, by decide, by decide, by decide, by decide⟩
