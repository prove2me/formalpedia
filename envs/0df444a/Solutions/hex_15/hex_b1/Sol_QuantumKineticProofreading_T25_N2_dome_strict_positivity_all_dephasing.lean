-- Prove2me | solution 1 for QuantumKineticProofreading.T25_N2_dome_strict_positivity_all_dephasing
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:42:12.938607+00:00
-- url     : https://prove2.me/submissions/314de8cd-4794-4d1e-b9ec-e06585cd8b81

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA
import Theorems.hex_03.hex_de.Thm_QuantumKineticProofreading_int_mul_pos

open QuantumKineticProofreading

theorem solution (p q g gphi : Int)
    (hp : 0 < p) (hq : p < q) (hg : 0 < g) (hgp : 0 < gphi) :
    0 < g * gphi * (q - p) *
      ((p * p) * (g * g) + 6 * (p * p) * g * gphi + 4 * (p * p) * (gphi * gphi) +
       7 * p * q * (g * g) + 6 * p * q * g * gphi + (q * q) * (g * g)) := by
  have hqpos : 0 < q := by omega
  have hqp : 0 < q - p := by omega
  have hp2 : 0 < p * p := int_mul_pos hp hp
  have hq2 : 0 < q * q := int_mul_pos hqpos hqpos
  have hg2 : 0 < g * g := int_mul_pos hg hg
  have hgp2 : 0 < gphi * gphi := int_mul_pos hgp hgp
  have hggp : 0 < g * gphi := int_mul_pos hg hgp
  have hpq : 0 < p * q := int_mul_pos hp hqpos
  have t1 : 0 < (p * p) * (g * g) := int_mul_pos hp2 hg2
  have t2 : 0 < 6 * (p * p) * g * gphi := by
    have : 6 * (p * p) * g * gphi = (6 * (p * p)) * (g * gphi) := Int.mul_assoc (6 * (p * p)) g gphi
    rw [this]; exact int_mul_pos (int_mul_pos (by omega) hp2) hggp
  have t3 : 0 < 4 * (p * p) * (gphi * gphi) := int_mul_pos (int_mul_pos (by omega) hp2) hgp2
  have t4 : 0 < 7 * p * q * (g * g) := by
    have : 7 * p * q * (g * g) = (7 * (p * q)) * (g * g) := by
      simp only [Int.mul_assoc]
    rw [this]; exact int_mul_pos (int_mul_pos (by omega) hpq) hg2
  have t5 : 0 < 6 * p * q * g * gphi := by
    have : 6 * p * q * g * gphi = (6 * (p * q)) * (g * gphi) := by
      simp only [Int.mul_assoc]
    rw [this]; exact int_mul_pos (int_mul_pos (by omega) hpq) hggp
  have t6 : 0 < (q * q) * (g * g) := int_mul_pos hq2 hg2
  have hsum : 0 < (p * p) * (g * g) + 6 * (p * p) * g * gphi + 4 * (p * p) * (gphi * gphi) +
      7 * p * q * (g * g) + 6 * p * q * g * gphi + (q * q) * (g * g) := by omega
  exact int_mul_pos (int_mul_pos hggp hqp) hsum
