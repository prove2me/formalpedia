-- Prove2me | solution 1 for YM194Core.add_assoc_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:55:45.744174+00:00
-- url     : https://prove2.me/submissions/c5abb481-ea89-4e52-a393-28c914b2fd83

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
