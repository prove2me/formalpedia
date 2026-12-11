-- Prove2me | solution 1 for EPRPhase.claim_5_lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-11T10:26:13.317058+00:00
-- url     : https://prove2.me/submissions/e6522ac6-cf1c-44db-b576-491bd168727c

import Mathlib
import Definitions.hex_cd.hex_da.Def_EPRPhase_TokenGraph

open Matrix

namespace EPRPhase.Claim5Aux

open Finset

lemma leftCount_eq {L k : ℕ} (A : TokV L k) : leftCount A = A.1.toLeft.card := by
  unfold leftCount
  rw [← Finset.card_map (Function.Embedding.inl : Fin L ↪ Fin L ⊕ Fin (L - 1))]
  congr 1
  ext x
  rcases x with a | b <;> simp

end EPRPhase.Claim5Aux

open Finset EPRPhase EPRPhase.Claim5Aux in
theorem solution (L k j : ℕ) (hL : 2 ≤ L) (hk : k ≤ L - 1) (hj : j ≤ L - 1) :
    (partC L k j).card = if j ≤ k then L.choose j * (L - 1).choose (k - j) else 0 := by
  split_ifs with hjk
  · have key : (partC L k j).card =
        ((powersetCard j (univ : Finset (Fin L))) ×ˢ
          (powersetCard (k - j) (univ : Finset (Fin (L - 1))))).card := by
      refine Finset.card_bij' (fun A _ => (A.1.toLeft, A.1.toRight))
        (fun p hp => ⟨p.1.disjSum p.2, by
          rw [card_disjSum]
          simp only [mem_product, mem_powersetCard] at hp
          omega⟩) ?_ ?_ ?_ ?_
      · intro A hA
        simp only [partC, mem_filter, mem_univ, true_and] at hA
        rw [leftCount_eq] at hA
        have h2 := card_toLeft_add_card_toRight (u := A.1)
        rw [A.2] at h2
        simp only [mem_product, mem_powersetCard, subset_univ, true_and]
        omega
      · intro p hp
        simp only [partC, mem_filter, mem_univ, true_and]
        rw [leftCount_eq]
        simp only [toLeft_disjSum]
        simp only [mem_product, mem_powersetCard] at hp
        exact hp.1.2
      · intro A _
        exact Subtype.ext toLeft_disjSum_toRight
      · intro p _
        exact Prod.ext toLeft_disjSum toRight_disjSum
    rw [key, card_product, card_powersetCard, card_powersetCard, card_univ, card_univ,
      Fintype.card_fin, Fintype.card_fin]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro A hA
    simp only [partC, mem_filter, mem_univ, true_and] at hA
    have : leftCount A ≤ k := by
      have h := card_filter_le A.1 (fun x => x.isLeft = true)
      unfold leftCount
      omega
    omega
