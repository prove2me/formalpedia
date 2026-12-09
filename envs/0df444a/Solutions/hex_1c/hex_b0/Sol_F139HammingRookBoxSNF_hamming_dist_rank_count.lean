-- Prove2me | solution 1 for F139HammingRookBoxSNF.hamming_dist_rank_count
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:36:24.45345+00:00
-- url     : https://prove2.me/submissions/e8fc116d-15ef-4e83-96c8-54eede3645c9

theorem solution (d q : Int) :
    (d * (q - 1) - (d - 2)) + (d - 2) + 1 = d * (q - 1) + 1 := by
  omega
