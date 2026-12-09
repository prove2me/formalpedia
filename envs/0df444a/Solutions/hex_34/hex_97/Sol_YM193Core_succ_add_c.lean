-- Prove2me | solution 1 for YM193Core.succ_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:49:08.42136+00:00
-- url     : https://prove2.me/submissions/c0561de1-2b5c-43c4-a1e6-21482ea5728f

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)
