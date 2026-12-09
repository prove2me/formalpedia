-- Prove2me | solution 1 for YM180.add_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:38:20.678263+00:00
-- url     : https://prove2.me/submissions/3581addb-5a9b-4e0c-bea5-0eafead8c016

theorem solution (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [Nat.mul_comm (a + b) c, Nat.mul_add c a b, Nat.mul_comm c a, Nat.mul_comm c b]
