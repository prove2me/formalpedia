-- Prove2me | solution 2 for QuantumImmunology.T21_mub_stealth_discriminant_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T22:56:47.155896+00:00
-- url     : https://prove2.me/submissions/c4d7adff-837a-4d5f-a252-da9dccc213f5

import Theorems.hex_85.hex_80.Thm_QuantumImmunology_sq_nonneg

open QuantumImmunology

theorem solution (alpha g d : Int)
    (ha : 0 < alpha) (hg : 0 < g) (hd : 2 ≤ d) :
    0 < (alpha - g) * (alpha - g) * d + 4 * (alpha * g) := by
  have h1 : 0 ≤ (alpha - g) * (alpha - g) * d := Int.mul_nonneg (sq_nonneg (alpha - g)) (by omega)
  have h2 : 0 < 4 * (alpha * g) := Int.mul_pos (by omega) (Int.mul_pos ha hg)
  omega
