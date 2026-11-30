-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.load_sq_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:47:21.141906+00:00
-- url     : https://prove2.me/submissions/37585eee-6d5d-4112-9202-14148a56afc8

import Mathlib
set_option autoImplicit false
theorem solution (L : ℕ) (U : Finset (ℤ × ℤ)) (π : ℤ → Fin L) (p : ℤ) (hp : 0 < p) :
    ∑ i : Fin L, ∑ r ∈ Finset.Ico 0 p,
        ((U.filter (fun x => π x.1 = i ∧ (x.1 + x.2) % p = r)).card) ^ 2 =
      ((U ×ˢ U).filter (fun x => π x.1.1 = π x.2.1 ∧
        (x.1.1 + x.1.2) % p = (x.2.1 + x.2.2) % p)).card := by
  set S := (U ×ˢ U).filter (fun x => π x.1.1 = π x.2.1 ∧
        (x.1.1 + x.1.2) % p = (x.2.1 + x.2.2) % p) with hS
  let g : (ℤ × ℤ) × (ℤ × ℤ) → Fin L × ℤ := fun x => (π x.1.1, (x.1.1 + x.1.2) % p)
  have hmaps : ∀ x ∈ S, g x ∈ (Finset.univ ×ˢ Finset.Ico 0 p : Finset (Fin L × ℤ)) := by
    intro x _
    simp only [g, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Ico]
    exact ⟨Int.emod_nonneg _ hp.ne', Int.emod_lt_of_pos _ hp⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro r _
  have : S.filter (fun x => g x = (i, r)) =
      (U.filter (fun x => π x.1 = i ∧ (x.1 + x.2) % p = r)) ×ˢ
        (U.filter (fun x => π x.1 = i ∧ (x.1 + x.2) % p = r)) := by
    ext x
    simp only [hS, g, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5, h6⟩
      exact ⟨⟨h1, h5, h6⟩, h2, h3 ▸ h5, h4 ▸ h6⟩
    · rintro ⟨⟨h1, h5, h6⟩, h2, h7, h8⟩
      exact ⟨⟨⟨h1, h2⟩, h5.trans h7.symm, h6.trans h8.symm⟩, h5, h6⟩
  rw [this, Finset.card_product, sq]
