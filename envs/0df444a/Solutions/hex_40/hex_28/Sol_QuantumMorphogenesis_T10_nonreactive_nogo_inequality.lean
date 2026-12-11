-- Prove2me | solution 1 for QuantumMorphogenesis.T10_nonreactive_nogo_inequality
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:20:06.711269+00:00
-- url     : https://prove2.me/submissions/35af11d8-53a4-4cc4-9f0d-f28d93112d60

import Theorems.hex_3c.hex_c1.Thm_QuantumMorphogenesis_T08_master_reactivity_dispersion_identity
import Theorems.hex_33.hex_cb.Thm_QuantumMorphogenesis_mul_nonneg_int
import Theorems.hex_08.hex_24.Thm_QuantumMorphogenesis_sq_nonneg_int

open QuantumMorphogenesis

theorem solution (g1 g2 a b D J : Int)
    (hdet : 0 < g1 * g2 - a * b) (hnonreac : (a + b) * (a + b) ≤ 4 * (g1 * g2)) :
    (J * (b - a)) * (J * (b - a)) ≤ 4 * (D * D + J * J) * (g1 * g2 - a * b) := by
  have hid := T08_master_reactivity_dispersion_identity g1 g2 a b
  have hba : (b - a) * (b - a) ≤ 4 * (g1 * g2 - a * b) := by omega
  have hJ2 : 0 ≤ J * J := sq_nonneg_int J
  have hD2 : 0 ≤ D * D := sq_nonneg_int D
  have p1 : (J * J) * ((b - a) * (b - a)) ≤ (J * J) * (4 * (g1 * g2 - a * b)) :=
    Int.mul_le_mul_of_nonneg_left hba hJ2
  have p2 : 0 ≤ (D * D) * (4 * (g1 * g2 - a * b)) := mul_nonneg_int hD2 (by omega)
  have hL : (J * (b - a)) * (J * (b - a)) = (J * J) * ((b - a) * (b - a)) := by ac_rfl
  have hR : 4 * (D * D + J * J) * (g1 * g2 - a * b) =
      (D * D) * (4 * (g1 * g2 - a * b)) + (J * J) * (4 * (g1 * g2 - a * b)) := by
    simp only [Int.mul_add, Int.add_mul]
    have a1 : 4 * (D * D) * (g1 * g2 - a * b) = (D * D) * (4 * (g1 * g2 - a * b)) := by ac_rfl
    have a2 : 4 * (J * J) * (g1 * g2 - a * b) = (J * J) * (4 * (g1 * g2 - a * b)) := by ac_rfl
    rw [a1, a2]
  rw [hL, hR]
  omega
