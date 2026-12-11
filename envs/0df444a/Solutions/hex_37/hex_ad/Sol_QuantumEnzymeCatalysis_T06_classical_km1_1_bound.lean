-- Prove2me | solution 1 for QuantumEnzymeCatalysis.T06_classical_km1_1_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:00:53.978891+00:00
-- url     : https://prove2.me/submissions/89dda316-8962-4cbf-a868-bda4b53e0de3

import Theorems.hex_ca.hex_25.Thm_QuantumEnzymeCatalysis_T05_classical_km1_1_global_identity
import Theorems.hex_fe.hex_97.Thm_QuantumEnzymeCatalysis_sq_nonneg

open QuantumEnzymeCatalysis

theorem solution (s : Int) (hs : 0 ≤ s) :
    11 * ((s * s + 2 * s + 1) * (s * s + 2 * s + 1)) ≤
    27 * (s * s * (s * s) + 2 * (s * s) + 4 * s + 1) := by
  have h := T05_classical_km1_1_global_identity s
  have hsq : 0 ≤ (s - 2) * (s - 2) := sq_nonneg (s - 2)
  have hpos : 0 ≤ 4 * (s * s) + 5 * s + 1 := by
    have q := sq_nonneg s; omega
  have hp : 0 ≤ ((s - 2) * (s - 2)) * (4 * (s * s) + 5 * s + 1) := Int.mul_nonneg hsq hpos
  omega
