-- Prove2me | solution 1 for Airr_82VRRK.my_zero_add
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:18:41.519944+00:00
-- url     : https://prove2.me/submissions/c3d2b387-3bdf-4a97-8c83-a1833f38e45e

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)
