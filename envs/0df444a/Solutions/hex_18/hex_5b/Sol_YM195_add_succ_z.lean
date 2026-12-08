-- Prove2me | solution 1 for YM195.add_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T15:17:40.448657+00:00
-- url     : https://prove2.me/submissions/0c251ecd-7ce9-4d63-8da4-37ccef1bcdff

theorem solution (a b : Nat) : a + Nat.succ b = Nat.succ (a + b) := rfl
