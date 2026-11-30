-- Prove2me | solution 1 for RobertsonSeymour1986.GM5.ExGrid.linkage_hasLinkage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:28:06.083026+00:00
-- url     : https://prove2.me/submissions/df8b9143-36b7-49c5-8400-5c67e2e0c503

import Mathlib
import Definitions.hex_47.hex_44.Def_Menger_Linkage
import Definitions.hex_da.hex_af.Def_RobertsonSeymour1986_GM5_ExGrid_Defs

open RobertsonSeymour1986.GM5.ExGrid

namespace ExGrid_lhl_aux

theorem mem_cases {V : Type} (p : List V) (v : V) (hv : v ∈ p) :
    p.head? = some v ∨ p.getLast? = some v ∨ v ∈ RobertsonSeymour1986.GM5.ExGrid.inner p := by
  cases p with
  | nil => simp at hv
  | cons a t =>
    rcases List.mem_cons.1 hv with h | h
    · left; simp [h]
    · right
      have ht : t ≠ [] := List.ne_nil_of_mem h
      have hsplit := List.dropLast_append_getLast ht
      rw [← hsplit] at h
      rcases List.mem_append.1 h with h1 | h1
      · right; simpa [RobertsonSeymour1986.GM5.ExGrid.inner] using h1
      · left
        simp at h1
        rw [List.getLast?_eq_some_getLast (by simp), List.getLast_cons ht, h1]

end ExGrid_lhl_aux

theorem solution {V : Type} [DecidableEq V] (G : SimpleGraph V) (C S T : Finset V)
    (L : List (List V)) (h : IsLinkage G C S T L) :
    Menger.HasLinkage G (C ∪ S ∪ T) S T L.length := by
  refine ⟨L, rfl, ?_, h.2⟩
  intro p hp
  obtain ⟨⟨hne, hnd, hch⟩, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩, hin⟩ := h.1 p hp
  refine ⟨hne, hnd, hch, ?_, ⟨a, ha, haS⟩, ⟨b, hb, hbT⟩⟩
  intro v hv
  rcases ExGrid_lhl_aux.mem_cases p v hv with h1 | h1 | h1
  · rw [ha] at h1; cases h1; simp [haS]
  · rw [hb] at h1; cases h1; simp [hbT]
  · simp [hin v h1]
