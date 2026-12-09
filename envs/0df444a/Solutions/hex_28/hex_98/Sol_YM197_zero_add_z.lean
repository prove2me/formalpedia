-- Prove2me | solution 1 for YM197.zero_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:53:15.792203+00:00
-- url     : https://prove2.me/submissions/71a9d138-e8a1-4bb7-9a4f-f6a6e89a23e6

theorem solution : (a : Nat) -> 0 + a = a
  | 0 => rfl
  | Nat.succ n => congrArg Nat.succ (solution n)
