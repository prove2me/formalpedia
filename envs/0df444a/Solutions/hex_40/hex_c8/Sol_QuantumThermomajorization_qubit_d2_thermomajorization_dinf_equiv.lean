-- Prove2me | solution 1 for QuantumThermomajorization.qubit_d2_thermomajorization_dinf_equiv
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T11:29:46.428106+00:00
-- url     : https://prove2.me/submissions/53bc520f-6fd1-4edf-885a-bbce9bbb332f

import Theorems.hex_58.hex_cf.Thm_QuantumThermomajorization_mul_pos_int

open QuantumThermomajorization

theorem solution (g1 g2 Z p1 q1 : Int)
    (hg2 : 0 < g2) (h12 : g2 ≤ g1) (hsum : g1 + g2 = Z) (hq1 : q1 < g1) :
    g2 * (q1 * g2 - (Z - p1) * g1)
      = g1 * (p1 * g2 - (Z - q1) * g1) + Z * (g1 - g2) * ((Z - q1) - g2) ∧
    (g1 * (Z - q1) ≤ g2 * p1 → (Z - p1) * g1 ≤ q1 * g2) := by
  have hid : g2 * (q1 * g2 - (Z - p1) * g1)
      = g1 * (p1 * g2 - (Z - q1) * g1) + Z * (g1 - g2) * ((Z - q1) - g2) := by grind
  refine ⟨hid, ?_⟩
  intro hle
  have hle' : (Z - q1) * g1 ≤ p1 * g2 := by grind
  have ht1 : 0 ≤ g1 * (p1 * g2 - (Z - q1) * g1) := Int.mul_nonneg (by omega) (by omega)
  have ht2 : 0 ≤ Z * (g1 - g2) * ((Z - q1) - g2) :=
    Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega)
  have hprod : 0 ≤ g2 * (q1 * g2 - (Z - p1) * g1) := by omega
  by_cases hres : (Z - p1) * g1 ≤ q1 * g2
  · exact hres
  · have hneg : 0 < g2 * ((Z - p1) * g1 - q1 * g2) := mul_pos_int hg2 (by omega)
    have hflip : g2 * ((Z - p1) * g1 - q1 * g2) = -(g2 * (q1 * g2 - (Z - p1) * g1)) := by grind
    omega
