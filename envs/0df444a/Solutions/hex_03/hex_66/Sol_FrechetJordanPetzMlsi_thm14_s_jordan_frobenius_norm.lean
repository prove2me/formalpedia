-- Prove2me | solution 1 for FrechetJordanPetzMlsi.thm14_s_jordan_frobenius_norm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T09:36:06.281672+00:00
-- url     : https://prove2.me/submissions/2f014592-9d4d-4998-84bc-60bd427c15e1

import Mathlib
theorem solution (N : Int) :
    (N - 2) * (N + 2) + (N - 2) * N * N = (N - 2) * (N * N + N + 2) := by ring
