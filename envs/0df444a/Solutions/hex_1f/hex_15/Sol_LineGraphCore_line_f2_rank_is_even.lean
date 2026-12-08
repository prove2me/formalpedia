-- Prove2me | solution 1 for LineGraphCore.line_f2_rank_is_even
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T19:39:32.729923+00:00
-- url     : https://prove2.me/submissions/998b5690-00ca-4833-af41-11fd83509be1

theorem solution (N : Nat) :
    (2 * ((N - 1) / 2)) % 2 = 0 := by
  omega
