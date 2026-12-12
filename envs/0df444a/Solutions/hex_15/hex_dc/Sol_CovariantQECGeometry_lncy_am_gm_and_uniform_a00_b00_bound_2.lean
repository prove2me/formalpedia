-- Prove2me | solution 2 for CovariantQECGeometry.lncy_am_gm_and_uniform_a00_b00_bound
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:56:59.116853+00:00
-- url     : https://prove2.me/submissions/55c0ea60-3361-4b86-9600-c1303bd660b2

import Definitions.hex_d1.hex_b2.Def_CovariantQECGeometry_9BFTV5
import Theorems.hex_30.hex_de.Thm_CovariantQECGeometry_int_mul_self_nonneg

open CovariantQECGeometry

theorem solution (u v g d : Int) (hg : 0 < g) (hgd : g < d) :
    2 * (u ^ 2 + v ^ 2) - (u + v) ^ 2 = (u - v) ^ 2
    ∧ 0 ≤ (u - v) ^ 2
    ∧ (d ^ 2 + (d - g) ^ 2) ^ 2 = 4 * d ^ 2 * (d ^ 2 - 2 * d * g + 2 * g ^ 2) - g ^ 3 * (4 * d - g)
    ∧ 0 < g ^ 3 * (4 * d - g) := by
  have hsq := int_mul_self_nonneg (u - v)
  have hg2 : 0 < g * g := Int.mul_pos hg hg
  have hg3 : 0 < (g * g) * g := Int.mul_pos hg2 hg
  have hrem : 0 < ((g * g) * g) * (4 * d - g) := Int.mul_pos hg3 (by omega)
  refine ⟨by grind, by grind, by grind, by grind⟩
