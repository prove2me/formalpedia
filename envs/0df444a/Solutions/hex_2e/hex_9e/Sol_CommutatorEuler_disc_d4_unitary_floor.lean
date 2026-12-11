-- Prove2me | solution 1 for CommutatorEuler.disc_d4_unitary_floor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:16:39.469398+00:00
-- url     : https://prove2.me/submissions/6c01ef37-b396-4c4a-b0c8-4dbda5fcda30

import Definitions.hex_a6.hex_4b.Def_CommutatorEuler_824AEH

open CommutatorEuler

theorem solution (u v D E : Int)
    (hD : 0 ≤ D) (huM : u ≤ 4 * D) (hv0 : 0 ≤ v) (hvM : v ≤ 4 * E) :
    16 * (D * E) ≤ 256 * (D * E) - 15 * (u * v) := by
  have ha : u * v ≤ (4 * D) * v := Int.mul_le_mul_of_nonneg_right huM hv0
  have hb : (4 * D) * v ≤ (4 * D) * (4 * E) := Int.mul_le_mul_of_nonneg_left hvM (by omega)
  have h1 : u * v ≤ (4 * D) * (4 * E) := Int.le_trans ha hb
  have h2 : (4 * D) * (4 * E) = 16 * (D * E) := by ac_rfl
  omega
