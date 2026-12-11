-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm10_sinh_sq_rad_cross
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:36:09.045366+00:00
-- url     : https://prove2.me/submissions/12ce5713-a560-497b-ad1d-0ea7908cf34e

import Mathlib
theorem solution (N : Int) :
    (2 * N - (N + 2)) * (2 * N - (N + 2)) = (N - 2) * (N - 2) /\
    4 * (2 * N) * (N + 2) = 8 * N * (N + 2) := by
  constructor <;> ring
