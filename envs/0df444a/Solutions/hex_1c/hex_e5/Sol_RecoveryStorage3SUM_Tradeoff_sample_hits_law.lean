-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.sample_hits_law
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:22:58.20489+00:00
-- url     : https://prove2.me/submissions/1bf4262b-ad44-46c1-8695-51225c8e4f93

import Mathlib

set_option autoImplicit false

theorem solution {α : Type} [DecidableEq α] (U W : Finset α) (hW : W ⊆ U) (m j : ℕ)
    (hj : j ≤ m) :
    ((U.powersetCard m).filter (fun R => (R ∩ W).card = j)).card =
      W.card.choose j * (U.card - W.card).choose (m - j) := by
  rw [← Finset.card_powersetCard j W, ← Finset.card_sdiff_of_subset hW,
    ← Finset.card_powersetCard (m - j) (U \ W), ← Finset.card_product]
  refine Finset.card_bij' (fun R _ => (R ∩ W, R \ W)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro R hR
    rw [Finset.mem_filter, Finset.mem_powersetCard] at hR
    obtain ⟨⟨hRU, hRc⟩, hRj⟩ := hR
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard]
    refine ⟨⟨Finset.inter_subset_right, hRj⟩, ⟨?_, ?_⟩⟩
    · intro x hx
      rw [Finset.mem_sdiff] at hx ⊢
      exact ⟨hRU hx.1, hx.2⟩
    · show (R \ W).card = m - j
      have := Finset.card_sdiff_add_card_inter R W
      omega
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    obtain ⟨⟨h1W, h1c⟩, ⟨h2U, h2c⟩⟩ := hp
    have hdisj : Disjoint p.1 p.2 := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      exact (Finset.mem_sdiff.mp (h2U hx2)).2 (h1W hx1)
    have hint : (p.1 ∪ p.2) ∩ W = p.1 := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxW⟩
        · exact hx
        · exact absurd hxW (Finset.mem_sdiff.mp (h2U hx)).2
      · intro hx; exact ⟨Or.inl hx, h1W hx⟩
    rw [Finset.mem_filter, Finset.mem_powersetCard, hint, Finset.card_union_of_disjoint hdisj,
      h1c, h2c]
    refine ⟨⟨Finset.union_subset (h1W.trans hW)
      (fun x hx => (Finset.mem_sdiff.mp (h2U hx)).1), by omega⟩, rfl⟩
  · intro R _
    ext x
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · intro p hp
    rw [Finset.mem_product, Finset.mem_powersetCard, Finset.mem_powersetCard] at hp
    obtain ⟨⟨h1W, _⟩, ⟨h2U, _⟩⟩ := hp
    have h2W : ∀ x ∈ p.2, x ∉ W := fun x hx => (Finset.mem_sdiff.mp (h2U hx)).2
    ext x
    · simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxW⟩
        · exact hx
        · exact absurd hxW (h2W x hx)
      · intro hx; exact ⟨Or.inl hx, h1W hx⟩
    · simp only [Finset.mem_sdiff, Finset.mem_union]
      constructor
      · rintro ⟨hx | hx, hxW⟩
        · exact absurd (h1W hx) hxW
        · exact hx
      · intro hx; exact ⟨Or.inr hx, h2W x hx⟩
