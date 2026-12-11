-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm31_KN_zeno_limit_and_tail_algebra
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:44:09.613333+00:00
-- url     : https://prove2.me/submissions/681b26ed-2dc0-4ad9-a20f-4b92b74a01bb

import Theorems.hex_95.hex_af.Thm_BohrBochnerOpticalBloch_sq_nonneg

open BohrBochnerOpticalBloch

theorem solution (N : Int) (hN : N >= 2) :
    (2 * N * (N + 2) + 2 * N * (N - 1) * (3 * N + 2) = 6 * N * N * N) /\
    (2 * (N + 2) + N * (N - 4) = (N - 1) * (N - 1) + 3) /\
    ((N - 1) * (N - 1) + 3 > 0) /\
    (4 * N * N * N - N * N * (N + 2) = N * N * (3 * N - 2)) /\
    (3 * N - 2 > 0) := by
  refine ⟨by grind, by grind, ?_, by grind, by omega⟩
  have hsq : 0 <= (N - 1) * (N - 1) := sq_nonneg (N - 1)
  omega
