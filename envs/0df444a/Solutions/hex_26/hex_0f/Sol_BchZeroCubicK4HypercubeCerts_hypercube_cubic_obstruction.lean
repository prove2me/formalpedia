-- Prove2me | solution 1 for BchZeroCubicK4HypercubeCerts.hypercube_cubic_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:17:03.401078+00:00
-- url     : https://prove2.me/submissions/28528b95-73ab-4723-9842-f7a8f6b27bae

theorem solution :
    (120 * 16 = 5 * 384) ∧
    (2 * 5 = 10) ∧
    (2 * 6 = 12) ∧
    (3 * 17 = 51) ∧
    (2 * 24 = 48) ∧
    (51 - 48 = 3) ∧
    (4 + 2 * 3 = 7 + 3) ∧
    (0 + 2 * 7 = 11 + 3) ∧
    (4 * 49 - 2 * 80 = 36) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
