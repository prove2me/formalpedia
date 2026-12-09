-- Prove2me | solution 1 for FrontierF132.odd_cycle_block_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T01:01:12.524094+00:00
-- url     : https://prove2.me/submissions/b8e9c273-38c4-43b6-a26e-2fb110e761bb

theorem solution (m : Int) :
    0 * (-(2 * m + 1)) - 1 * (m * (m + 1)) = -(m * (m + 1)) := by
  omega
