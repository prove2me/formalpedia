-- Prove2me | solution 1 for YM197.add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:52:58.752667+00:00
-- url     : https://prove2.me/submissions/9b548e89-122c-4cc9-97ee-9d7152af08d7

theorem solution : (a b : Nat) -> a + Nat.succ b = Nat.succ (a + b) :=
  fun _ _ => rfl
