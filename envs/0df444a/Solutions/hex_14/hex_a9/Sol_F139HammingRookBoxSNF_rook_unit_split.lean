-- Prove2me | solution 1 for F139HammingRookBoxSNF.rook_unit_split
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:35:39.636315+00:00
-- url     : https://prove2.me/submissions/81a381b2-c9ab-4260-ad02-0f93f0227bae

theorem solution (m n : Int) :
    (m - 1) + (n - 1) = m + n - 2 := by
  omega
