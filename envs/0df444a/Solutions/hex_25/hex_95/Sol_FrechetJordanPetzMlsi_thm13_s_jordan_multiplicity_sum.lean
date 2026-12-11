-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm13_s_jordan_multiplicity_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:36:07.057135+00:00
-- url     : https://prove2.me/submissions/b413cb7f-2cc6-4cd0-ad00-a24ea23cd889

import Mathlib
theorem solution (N : Int) (hN : N >= 3) :
    2 + 4 * (N - 2) + (N * N - 4 * N + 5) = N * N - 1 /\
    N * N - 4 * N + 5 = (N - 2) * (N - 2) + 1 /\
    (N - 2) * (N - 2) + 1 >= 2 := by
  refine ⟨by ring, by ring, by nlinarith⟩
