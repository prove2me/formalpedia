-- Prove2me | solution 1 for YM202.mul_le_mul_left_z
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T15:05:25.732179+00:00
-- url     : https://prove2.me/submissions/7155d39e-08cc-4e81-9160-54af3145aa0c


theorem solution (c : Nat) {a b : Nat} (h : a <= b) : c * a <= c * b := by
  first
  | omega
  | decide
  | grind
  | (exact Nat.mul_le_mul_left _ h)
  | (exact Nat.mul_le_mul_right _ h)
