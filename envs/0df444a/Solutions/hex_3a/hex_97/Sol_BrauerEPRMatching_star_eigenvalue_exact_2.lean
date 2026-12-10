-- Prove2me | solution 2 for BrauerEPRMatching.star_eigenvalue_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T05:58:16.662392+00:00
-- url     : https://prove2.me/submissions/006a4843-b759-4cb8-ab84-04202147bd77

theorem solution (k d : Int) :
    1 * (d + (k - 1) + (1 - 1)) = k + (d - 1) * 1 := by
  omega
