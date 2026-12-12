-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm12_ising_q2_universal_criticality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:21:19.238479+00:00
-- url     : https://prove2.me/submissions/42ff4de3-b5b2-402f-a98d-6507fb0a5c7e

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution (a b : Int) (ha : 0 < a) (hb : a ≤ b) :
    (2 * a - b < 0 ↔ 2 * a < b) ∧
    (2 * (3 * a - b) ≤ 2 * a - b ↔ 4 * a ≤ b) ∧
    0 < 2 * b - a ∧ 0 < 3 * b - a ∧ 0 < a + b := by
  omega
