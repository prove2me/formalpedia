-- Prove2me | solution 1 for BohrBochnerOpticalBloch.thm31_KN_zeno_limit_and_tail_algebra
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T04:39:39.242255+00:00
-- url     : https://prove2.me/submissions/05a0175f-8df5-459a-9e63-fc397fbe132a

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

theorem solution (N : Int) (hN : N >= 2) :
    (2 * N * (N + 2) + 2 * N * (N - 1) * (3 * N + 2) = 6 * N * N * N) /\
    (2 * (N + 2) + N * (N - 4) = (N - 1) * (N - 1) + 3) /\
    ((N - 1) * (N - 1) + 3 > 0) /\
    (4 * N * N * N - N * N * (N + 2) = N * N * (3 * N - 2)) /\
    (3 * N - 2 > 0) := by
  refine ⟨by ring, by ring, by nlinarith, by ring, by omega⟩
