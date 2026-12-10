-- Prove2me | solution 1 for YM228.zero_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:18:03.445985+00:00
-- url     : https://prove2.me/submissions/4ac74373-59cf-46e4-9c12-b2d524e9bac3

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (solution n)
