-- Prove2me | solution 1 for FrontierF132.even_cycle_antipodal_block_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T00:57:50.683664+00:00
-- url     : https://prove2.me/submissions/48b25ae6-8221-4744-9a33-444af9d18ea2

theorem solution (k i d_xi d_x0 : Int) :
    (d_xi - d_x0 - i) + ((k - d_xi) - d_x0 - (k - i)) - ((k - d_x0) - k - d_x0) = 0 := by
  omega
