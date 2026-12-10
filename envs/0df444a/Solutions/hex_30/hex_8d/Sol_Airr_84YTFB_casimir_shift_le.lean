-- Prove2me | solution 1 for Airr_84YTFB.casimir_shift_le
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:04:43.382322+00:00
-- url     : https://prove2.me/submissions/75803b4f-3f3d-4b4e-9970-f0f63d40108a

theorem solution (k : Nat) :
    (k + 4) * (k + 4) ≤ 2 * (k + 2) * (k + 5) := by
  have h1 : (k + 4) * (k + 4) ≤ (k + 4) * (k + 5) :=
    Nat.mul_le_mul_left (k + 4) (Nat.le_succ (k + 4))
  have h2 : k + 4 ≤ 2 * (k + 2) := by
    have hmul : 2 * (k + 2) = k + k + 4 := by
      rw [Nat.mul_add, Nat.two_mul]
    rw [hmul]
    exact Nat.add_le_add_right (Nat.le_add_left k k) 4
  exact Nat.le_trans h1 (Nat.mul_le_mul_right (k + 5) h2)
