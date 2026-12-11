-- Prove2me | solution 2 for FrechetJordanPetzMlsi.thm14_s_jordan_frobenius_norm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:39:12.539496+00:00
-- url     : https://prove2.me/submissions/e00e6778-d2d1-498a-97bf-bd5245c3d102

theorem solution (N : Int) :
    (N - 2) * (N + 2) + (N - 2) * N * N = (N - 2) * (N * N + N + 2) := by
  grind
