-- Prove2me | solution 1 for Airr_82VRRK.my_add_assoc
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:18:08.045498+00:00
-- url     : https://prove2.me/submissions/24e55422-9f38-4bb6-b593-6c9f09cfea5e

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
