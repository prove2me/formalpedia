-- Prove2me | solution 1 for YM186.nat_mul_le_mul_right_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:09:14.834064+00:00
-- url     : https://prove2.me/submissions/936b24be-a6b9-4164-9045-8754c232546b

theorem solution {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c :=
  Nat.mul_le_mul_right c h
