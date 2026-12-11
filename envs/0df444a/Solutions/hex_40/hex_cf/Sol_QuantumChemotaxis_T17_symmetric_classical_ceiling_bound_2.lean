-- Prove2me | solution 2 for QuantumChemotaxis.T17_symmetric_classical_ceiling_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T07:02:16.687166+00:00
-- url     : https://prove2.me/submissions/09fdf49e-0626-4dbb-9ad1-9ea740c62bbf

import Theorems.hex_e4.hex_c0.Thm_QuantumChemotaxis_T16_symmetric_classical_ceiling_identity
import Theorems.hex_83.hex_84.Thm_QuantumChemotaxis_sq_nonneg

open QuantumChemotaxis

theorem solution (u : Int) (hu : 0 ≤ u) :
    27 * ((u * (u + 2)) * (u * (u + 2))) ≤
    4 * (((1 + u) * (1 + u)) * (((1 + u) * (1 + u)) * ((1 + u) * (1 + u)))) := by
  have h := T16_symmetric_classical_ceiling_identity u
  have hf1 : 0 ≤ (u * u + 2 * u - 2) * (u * u + 2 * u - 2) := sq_nonneg _
  have hf2 : 0 ≤ 4 * (u * u) + 8 * u + 1 := by
    have hsq : 0 ≤ u * u := sq_nonneg u
    omega
  have hprod : 0 ≤ ((u * u + 2 * u - 2) * (u * u + 2 * u - 2)) * (4 * (u * u) + 8 * u + 1) :=
    Int.mul_nonneg hf1 hf2
  omega
