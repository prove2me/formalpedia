-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm09_miracle_jordan_tridiagonal_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:38:05.29843+00:00
-- url     : https://prove2.me/submissions/c61d1925-e64d-4b51-bd52-531824637d89

theorem solution (N : Int) :
    (N - 2) * (N - 2) + N * N * (N - 2) = (N - 2) * (N - 1) * (N + 2) := by
  grind
