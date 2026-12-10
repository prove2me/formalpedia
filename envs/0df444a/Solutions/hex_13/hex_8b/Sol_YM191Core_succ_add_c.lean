-- Prove2me | solution 1 for YM191Core.succ_add_c
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:28:40.785431+00:00
-- url     : https://prove2.me/submissions/2792fd89-9311-4681-b0a5-b730f35aa91a

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1 := by
  intro b; omega
