-- Prove2me | solution 1 for YM192Core.zero_mul_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:38:51.300244+00:00
-- url     : https://prove2.me/submissions/54fe7b81-fc91-4942-be4b-44d8d479a31a

theorem solution : ∀ a : Nat, 0 * a = 0 := by
  intro a; exact Nat.zero_mul a
