-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.load_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:26:06.460982+00:00
-- url     : https://prove2.me/submissions/2c3ddadb-dd6b-45bf-9ceb-d0551da87cd4

import Mathlib

set_option autoImplicit false

theorem solution {α β : Type} [DecidableEq α] [DecidableEq β] (S : Finset α) (T : Finset β)
    (g : α → β) :
    ∑ r ∈ T, (S.filter (fun x => g x = r)).card ^ 2 =
      ((S ×ˢ S).filter (fun x => g x.1 = g x.2 ∧ g x.1 ∈ T)).card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := fun x : α × α => g x.1) (t := T)
    (fun x hx => (Finset.mem_filter.mp hx).2.2)]
  apply Finset.sum_congr rfl
  intro r hr
  rw [sq, ← Finset.card_product]
  congr 1
  ext ⟨x, y⟩
  simp only [Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨⟨hx, hgx⟩, ⟨hy, hgy⟩⟩
    exact ⟨⟨⟨hx, hy⟩, by rw [hgx, hgy], by rw [hgx]; exact hr⟩, hgx⟩
  · rintro ⟨⟨⟨hx, hy⟩, hxy, _⟩, hgx⟩
    exact ⟨⟨hx, hgx⟩, ⟨hy, by rw [← hxy]; exact hgx⟩⟩
