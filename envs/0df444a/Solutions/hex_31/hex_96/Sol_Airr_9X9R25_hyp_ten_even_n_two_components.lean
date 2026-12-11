-- Prove2me | solution 1 for Airr_9X9R25.hyp_ten_even_n_two_components
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:34:13.362336+00:00
-- url     : https://prove2.me/submissions/fbe40d67-3b47-4179-b8c2-7168feaa48d4

theorem solution (w1 w2 i1 i2 n : Nat)
    (heven : n % 2 = 0)
    (hw : w2 = w1 + 1 ∨ w1 = w2 + 1)
    (hi : (i2 = i1 + 1 ∧ i1 + 1 < n) ∨ (i1 = i2 + 1 ∧ i2 + 1 < n) ∨ (i1 = 0 ∧ i2 + 1 = n) ∨ (i2 = 0 ∧ i1 + 1 = n)) :
    (w1 + i1) % 2 = (w2 + i2) % 2 := by
  rcases hw with rfl | rfl <;> rcases hi with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
