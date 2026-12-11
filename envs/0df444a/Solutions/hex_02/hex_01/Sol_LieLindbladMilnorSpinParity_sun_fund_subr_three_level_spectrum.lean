-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.sun_fund_subr_three_level_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:11:58.056061+00:00
-- url     : https://prove2.me/submissions/34e8f53f-0a8d-4d03-8f0d-7aa2bd866c27

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (N : Int) (hN : 3 ≤ N) :
    (N * N - 2 * N + 4 < N * (3 * N - 4)) ∧
    (3 * N - 4 < 3 * N) := by
  constructor
  · have hdiff : N * (3 * N - 4) - (N * N - 2 * N + 4) = 2 * (N * N - N - 2) := by grind
    have hfac : N * N - N - 2 = (N - 2) * (N + 1) := by grind
    have hpos : 0 < (N - 2) * (N + 1) := Int.mul_pos (by omega) (by omega)
    omega
  · omega
