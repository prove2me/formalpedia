-- Prove2me | solution 1 for GraphProductCore.corona_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:14:31.922678+00:00
-- url     : https://prove2.me/submissions/b0343eb0-12c5-42c3-b27a-24135ef54ac8

theorem solution (n m : Nat) :
    n + n * m = n * (m + 1) := by
  rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
