-- Prove2me | solution 1 for YmPotentialScreening.local_plaquette_and_screening_coeff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:32:05.229945+00:00
-- url     : https://prove2.me/submissions/c4a61166-f5c4-43f0-82c6-042a4eede625

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_d1.hex_6f.Thm_YmPotentialScreening_add_assoc_pure
import Theorems.hex_69.hex_46.Thm_YmPotentialScreening_add_comm_pure
import Theorems.hex_f5.hex_7e.Thm_YmPotentialScreening_mul_add_pure
import Theorems.hex_71.hex_da.Thm_YmPotentialScreening_mul_assoc_pure

open YmPotentialScreening

theorem solution (m : Nat) :
    1 + 4 * (2 * m + 1) = 8 * m + 5 ∧
    4 * (8 * m + 5) + 8 = 32 * m + 28 := by
  have h1 : 1 + 4 * (2 * m + 1) = 8 * m + 5 := by
    rw [mul_add_pure 4 (2 * m) 1, ← mul_assoc_pure 4 2 m]
    rw [← add_assoc_pure 1 (8 * m) 4, add_comm_pure 1 (8 * m), add_assoc_pure (8 * m) 1 4]
  have h2 : 4 * (8 * m + 5) + 8 = 32 * m + 28 := by
    rw [mul_add_pure 4 (8 * m) 5, ← mul_assoc_pure 4 8 m, add_assoc_pure (32 * m) 20 8]
  exact ⟨h1, h2⟩
