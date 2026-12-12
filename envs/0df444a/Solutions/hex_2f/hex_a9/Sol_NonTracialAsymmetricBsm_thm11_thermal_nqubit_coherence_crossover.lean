-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm11_thermal_nqubit_coherence_crossover
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:21:02.777061+00:00
-- url     : https://prove2.me/submissions/6b8ecc13-365d-411a-93cd-9fcf508ece5a

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (n P a b : Int) :
    (P * (2 * n + 1) * a - P * b) - (P * a - (P - 2) * b) = 2 * (n * P * a - b) ∧
    ((2 * 2 + 1) * a - b < 0 ↔ 5 * a < b) := by
  constructor <;> grind
