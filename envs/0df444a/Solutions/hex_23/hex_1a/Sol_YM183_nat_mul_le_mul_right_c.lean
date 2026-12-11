-- Prove2me | solution 1 for YM183.nat_mul_le_mul_right_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:42:20.40096+00:00
-- url     : https://prove2.me/submissions/0fad46db-421e-45f5-ae1f-5525f249c5d8

theorem solution (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  exact Nat.mul_le_mul_right c h
