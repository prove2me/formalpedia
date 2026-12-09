-- Prove2me | solution 1 for YM193Core.zero_add_c
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:48:51.521923+00:00
-- url     : https://prove2.me/submissions/55e5462b-77ed-450f-976c-7e802a7b7d40

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)
