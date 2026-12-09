-- Prove2me | solution 1 for YM193Core.add_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:49:25.093398+00:00
-- url     : https://prove2.me/submissions/b50dbad0-d4e4-43e1-b2fd-a2a116db8dd2

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
