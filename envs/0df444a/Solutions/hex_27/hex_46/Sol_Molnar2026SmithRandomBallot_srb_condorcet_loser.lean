-- Prove2me | solution 1 for Molnar2026SmithRandomBallot.srb_condorcet_loser
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:20:45.92246+00:00
-- url     : https://prove2.me/submissions/3d95c172-cd22-4e05-9b5d-a06e6fce8767

import Mathlib
import Definitions.hex_3a.hex_3f.Def_Molnar2026SmithRandomBallot_Defs
open Molnar2026SmithRandomBallot

variable {α : Type*} [DecidableEq α]

theorem solution {n : ℕ} {A : Finset α} {R : Profile α n} (hA : 2 ≤ A.card) {y : α}
    (hy : y ∈ A) (hlose : ∀ z ∈ A, z ≠ y → Beats R z y) : srb R A y = 0 := by
  have hnot : y ∉ smith R A := by
    intro hs
    simp only [smith, Finset.mem_filter] at hs
    have hdom : IsDominant R A (A.erase y) := by
      refine ⟨?_, Finset.erase_subset _ _, ?_⟩
      · rw [← Finset.card_pos, Finset.card_erase_of_mem hy]; omega
      · intro x hx z hz hzn
        have : z = y := by
          by_contra hne; exact hzn (Finset.mem_erase.2 ⟨hne, hz⟩)
        subst this
        exact hlose x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx)
    have := hs.2 (A.erase y) (Finset.mem_powerset.2 (Finset.erase_subset _ _)) hdom
    simp at this
  have h0 : topCount R (smith R A) y = 0 := by
    unfold topCount
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ h
    unfold top at h
    have h2 := List.find?_some h
    simp at h2
    exact hnot h2
  simp [srb, h0]
