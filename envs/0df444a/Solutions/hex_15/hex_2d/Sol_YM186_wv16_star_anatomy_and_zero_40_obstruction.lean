-- Prove2me | solution 1 for YM186.wv16_star_anatomy_and_zero_40_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:09:59.803705+00:00
-- url     : https://prove2.me/submissions/1cb76f05-e2b0-417d-9a56-96a97baab0b3

theorem solution :
    (32 * 2 = 16 * 4) ∧
    (8 * 8 = 16 * 4) ∧
    (4 + 4 = 8) ∧
    (4 * 1 = 4) ∧
    (4 * 7 = 28) ∧
    (28 < 29) ∧
    (32 * 14 = 16 * 28) ∧
    (8 * 8 = 16 * 4) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, Nat.lt_succ_self 28, rfl, rfl⟩
