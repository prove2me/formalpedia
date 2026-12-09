-- Prove2me | solution 1 for YM197.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:53:48.936941+00:00
-- url     : https://prove2.me/submissions/af5620e4-4c32-4842-96ff-e3d41c127112

theorem solution : (a b c : Nat) -> (a + b) + c = a + (b + c)
  | _, _, 0 => rfl
  | a, b, Nat.succ c => congrArg Nat.succ (solution a b c)
