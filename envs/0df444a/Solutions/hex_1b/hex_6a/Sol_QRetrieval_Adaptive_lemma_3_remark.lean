-- Prove2me | solution 1 for QRetrieval.Adaptive.lemma_3_remark
-- status  : ACCEPTED   (prove)
-- author  : @DLamdata
-- created : 2026-11-30T09:20:36.718355+00:00
-- url     : https://prove2.me/submissions/df45be81-00fb-458d-9672-e13acddf5845

import Definitions.hex_66.hex_c0.Def_QRetrieval_Adaptive_neighbors
import Mathlib.Combinatorics.Hall.Finite

open QRetrieval.Adaptive Finset

theorem solution {n k d : ℕ} (G : Fin k → Fin d → Fin (2 * n))
    (hG : ∀ A : Finset (Fin k), A.card ≤ n → A.card ≤ (neighbors G A).card)
    (A : Finset (Fin k)) (hA : A.card ≤ n) :
    ∃ e : A → Fin d, Function.Injective fun a : A => G a (e a) := by
  classical
  let t : A → Finset (Fin (2 * n)) := fun a => univ.image (G a.1)
  have condition (s : Finset A) : s.card ≤ (s.biUnion t).card := by
    let e : A ↪ Fin k := ⟨Subtype.val, Subtype.val_injective⟩
    have sub : s.map e ⊆ A := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_map.mp hv
      exact a.property
    have h := hG (s.map e) ((card_le_card sub).trans hA)
    have same : neighbors G (s.map e) = s.biUnion t := by
      ext y
      simp [neighbors, t, e]
    simpa only [card_map, same] using h
  obtain ⟨g, hg, hmem⟩ := (all_card_le_biUnion_card_iff_existsInjective' t).mp condition
  have labels (a : A) : ∃ j : Fin d, G a j = g a := by
    obtain ⟨j, _, hj⟩ := mem_image.mp (hmem a)
    exact ⟨j, hj⟩
  choose e he using labels
  exact ⟨e, by simpa only [he] using hg⟩
