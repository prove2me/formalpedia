-- Prove2me | solution 1 for YM194Core.not_succ_le_self
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T12:58:32.361492+00:00
-- url     : https://prove2.me/submissions/e197eec8-9d83-4868-a924-d8e2f30429b2

theorem solution : ∀ n : Nat, ¬ (n + 1 ≤ n)
  | 0, h => nomatch h
  | n + 1, h => solution n (Nat.le_of_succ_le_succ h)
