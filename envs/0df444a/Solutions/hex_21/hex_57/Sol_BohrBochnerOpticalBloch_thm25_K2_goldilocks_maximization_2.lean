-- Prove2me | solution 2 for BohrBochnerOpticalBloch.thm25_K2_goldilocks_maximization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T04:42:56.52257+00:00
-- url     : https://prove2.me/submissions/f903e9c4-15d7-4b69-8cdd-dbd2c17f3037

import Theorems.hex_95.hex_af.Thm_BohrBochnerOpticalBloch_sq_nonneg

open BohrBochnerOpticalBloch

theorem solution (h d : Int) :
    let D := 32 * (h * h) + 3
    0 < D /\
    (324 - 144 * D * d + 16 * D * D * d * d = (18 - 4 * D * d) * (18 - 4 * D * d)) /\
    (0 <= 324 - 144 * D * d + 16 * D * D * d * d) := by
  refine ⟨?_, by grind, ?_⟩
  · have hh := sq_nonneg h
    omega
  · have hsq := sq_nonneg (18 - 4 * (32 * (h * h) + 3) * d)
    have heq : 324 - 144 * (32 * (h * h) + 3) * d +
               16 * (32 * (h * h) + 3) * (32 * (h * h) + 3) * d * d =
               (18 - 4 * (32 * (h * h) + 3) * d) * (18 - 4 * (32 * (h * h) + 3) * d) := by grind
    rw [heq]
    exact hsq
