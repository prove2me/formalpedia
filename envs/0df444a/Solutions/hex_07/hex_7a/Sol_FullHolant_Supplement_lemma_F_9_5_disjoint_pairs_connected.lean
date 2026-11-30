-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_9_5_disjoint_pairs_connected
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:11:58.767836+00:00
-- url     : https://prove2.me/submissions/4a343a5d-d5c2-475f-ac33-5fc08dbcb03f

import Mathlib

set_option autoImplicit false

theorem solution
    {α : Type} [DecidableEq α] (W : Finset α) (hW : 5 ≤ W.card) (e f : Finset α)
    (he : e ⊆ W) (hf : f ⊆ W) (he2 : e.card = 2) (hf2 : f.card = 2) :
    Relation.ReflTransGen
      (fun a b : Finset α => a ⊆ W ∧ b ⊆ W ∧ a.card = 2 ∧ b.card = 2 ∧ Disjoint a b) e f := by
  by_cases hd : Disjoint e f
  · exact Relation.ReflTransGen.single ⟨he, hf, he2, hf2, hd⟩
  · have hne : (e ∩ f).Nonempty := Finset.not_disjoint_iff_nonempty_inter.1 hd
    have hu : (e ∪ f).card ≤ 3 := by
      have h1 := Finset.card_union_add_card_inter e f
      have h2 : 1 ≤ (e ∩ f).card := Finset.card_pos.2 hne
      omega
    have hsub : e ∪ f ⊆ W := Finset.union_subset he hf
    have hc : 2 ≤ (W \ (e ∪ f)).card := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨g, hgsub, hg2⟩ := Finset.exists_subset_card_eq hc
    have hgW : g ⊆ W := fun x hx => (Finset.mem_sdiff.1 (hgsub hx)).1
    have hge : Disjoint e g := by
      rw [Finset.disjoint_left]; intro x hxe hxg
      exact (Finset.mem_sdiff.1 (hgsub hxg)).2 (Finset.mem_union_left _ hxe)
    have hgf : Disjoint g f := by
      rw [Finset.disjoint_left]; intro x hxg hxf
      exact (Finset.mem_sdiff.1 (hgsub hxg)).2 (Finset.mem_union_right _ hxf)
    exact Relation.ReflTransGen.tail (Relation.ReflTransGen.single ⟨he, hgW, he2, hg2, hge⟩)
      ⟨hgW, hf, hg2, hf2, hgf⟩
