-- Prove2me | solution 1 for YM228.succ_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T23:18:20.434331+00:00
-- url     : https://prove2.me/submissions/c38bded5-a699-4074-86e7-d6bab77fa622

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)
