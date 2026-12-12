-- Prove2me | solution 1 for ConvexBodyAffineGeometry.isotropic_cross_vs_cube_step_poly
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:53:08.324295+00:00
-- url     : https://prove2.me/submissions/0e9e9cb9-6ffc-491a-98a4-dd811130b19f

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution (m : Nat) :
    let d : Int := (m : Int) + 3
    (d + 2) * (d + 3) * (3 * (d + 1) ^ 3 + 6 * d * (d + 1) ^ 2 + 6 * d * (d - 1) * (d + 1) + 4 * d * (d - 1) * (d - 2))
      - 18 * (d + 1) ^ 5
      = (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 ∧
    0 < (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 := by
  intro d
  have hid :
      (d + 2) * (d + 3) * (3 * (d + 1) ^ 3 + 6 * d * (d + 1) ^ 2 + 6 * d * (d - 1) * (d + 1) + 4 * d * (d - 1) * (d - 2))
        - 18 * (d + 1) ^ 5
        = (m : Int) ^ 5 + 29 * (m : Int) ^ 4 + 254 * (m : Int) ^ 3 + 952 * (m : Int) ^ 2 + 1608 * (m : Int) + 1008 := by
    grind
  have hm : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have hm2 : (0 : Int) ≤ (m : Int) ^ 2 := sq_nonneg (m : Int)
  have hm3 : (0 : Int) ≤ (m : Int) ^ 3 := by
    have : (m : Int) ^ 3 = (m : Int) * (m : Int) ^ 2 := by grind
    rw [this]; exact Int.mul_nonneg hm hm2
  have hm4 : (0 : Int) ≤ (m : Int) ^ 4 := by
    have : (m : Int) ^ 4 = ((m : Int) ^ 2) ^ 2 := by grind
    rw [this]; exact sq_nonneg ((m : Int) ^ 2)
  have hm5 : (0 : Int) ≤ (m : Int) ^ 5 := by
    have : (m : Int) ^ 5 = (m : Int) * (m : Int) ^ 4 := by grind
    rw [this]; exact Int.mul_nonneg hm hm4
  exact ⟨hid, by omega⟩
