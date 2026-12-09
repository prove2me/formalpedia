-- Prove2me | solution 1 for Airr_9MBSZ3.succ_sub_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:00:00.415926+00:00
-- url     : https://prove2.me/submissions/24815bc6-8b1a-40ef-86e2-1c0b48bd4b3e

theorem solution (x : Nat) : ∀ y : Nat, (x + 1) - (y + 1) = x - y
  | 0 => rfl
  | y + 1 => congrArg Nat.pred (solution x y)
