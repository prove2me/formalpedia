-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.case1_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T07:41:17.868895+00:00
-- url     : https://prove2.me/submissions/3b129c0e-2711-4a8b-a697-df04f59b9906

import Mathlib
set_option autoImplicit false
theorem solution (A B : Finset ℤ) (P : Finset (ℤ × ℤ)) (hP : P ⊆ A ×ˢ B) :
    ((P ×ˢ P).filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2)).card = P.card ∧
      P.card ≤ A.card * B.card := by
  refine ⟨?_, ?_⟩
  · have : (P ×ˢ P).filter (fun x => x.1.1 = x.2.1 ∧ x.1.1 + x.1.2 = x.2.1 + x.2.2) = P.diag := by
      ext x
      rw [Finset.mem_filter, Finset.mem_diag, Finset.mem_product]
      constructor
      · rintro ⟨⟨h0, _⟩, h1, h2⟩
        exact ⟨h0, Prod.ext h1 (by linarith)⟩
      · rintro ⟨h0, h⟩
        rw [← h]; exact ⟨⟨h0, h0⟩, rfl, rfl⟩
    rw [this, Finset.diag_card]
  · calc P.card ≤ (A ×ˢ B).card := Finset.card_le_card hP
      _ = A.card * B.card := Finset.card_product A B
