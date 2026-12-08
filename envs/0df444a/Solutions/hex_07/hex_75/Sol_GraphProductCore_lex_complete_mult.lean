-- Prove2me | solution 1 for GraphProductCore.lex_complete_mult
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T12:43:15.052684+00:00
-- url     : https://prove2.me/submissions/cdde5c0b-6fb8-4f07-8263-dac6d84fa416

theorem solution (n m : Nat) (h : 2 ≤ n * m) :
    1 + (n * m - 2) + 1 = n * m := by
  omega
