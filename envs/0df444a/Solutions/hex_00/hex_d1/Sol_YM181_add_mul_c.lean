-- Prove2me | solution 1 for YM181.add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:14:57.898682+00:00
-- url     : https://prove2.me/submissions/db0c72d0-99c7-414e-88f4-2a1d3b5e2842

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]
