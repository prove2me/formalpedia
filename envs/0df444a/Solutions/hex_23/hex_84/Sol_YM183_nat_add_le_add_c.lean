-- Prove2me | solution 1 for YM183.nat_add_le_add_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:42:36.873298+00:00
-- url     : https://prove2.me/submissions/77132b6f-698b-438e-ba14-6038accb3c19

theorem solution (a b c d : Nat) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by
  omega
