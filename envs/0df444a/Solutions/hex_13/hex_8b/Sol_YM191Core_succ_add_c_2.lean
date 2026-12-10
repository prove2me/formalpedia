-- Prove2me | solution 2 for YM191Core.succ_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:30:24.41294+00:00
-- url     : https://prove2.me/submissions/4ad070fb-16d5-4b9e-8f7b-42f293864dbd

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)
