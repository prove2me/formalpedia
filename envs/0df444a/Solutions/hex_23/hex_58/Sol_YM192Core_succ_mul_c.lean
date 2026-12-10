-- Prove2me | solution 1 for YM192Core.succ_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:39:08.532054+00:00
-- url     : https://prove2.me/submissions/181991d5-e67f-4b5b-af50-39b6bf78f49e

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b := by
  intro b; exact Nat.succ_mul a b
