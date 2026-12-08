-- Prove2me | solution 1 for YM202.le_succ_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T13:27:26.389922+00:00
-- url     : https://prove2.me/submissions/88f5c44b-7025-4707-b401-6ff185811823

theorem solution {a b : Nat} (h : a <= b) : a <= Nat.succ b := Nat.le.step h
