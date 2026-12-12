-- Prove2me | solution 1 for ConvexBodyAffineGeometry.hadamard_det_2x2_exact_deficit
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:50:27.869416+00:00
-- url     : https://prove2.me/submissions/5b712f02-71f8-4178-aaeb-3e92ff4f161e

import Definitions.hex_82.hex_5d.Def_ConvexBodyAffineGeometry_9X3A1C
import Theorems.hex_d1.hex_5b.Thm_ConvexBodyAffineGeometry_int_sq_eq_zero_iff
import Theorems.hex_62.hex_c4.Thm_ConvexBodyAffineGeometry_sq_nonneg

open ConvexBodyAffineGeometry

theorem solution (b00 b01 b11 : Int) :
    let detB := b00 * b11 - b01 ^ 2
    b00 * b11 - detB = b01 ^ 2 ∧
    0 ≤ b00 * b11 - detB ∧
    (detB = b00 * b11 ↔ b01 = 0) := by
  intro detB
  have hid : b00 * b11 - detB = b01 ^ 2 := by grind
  have hsq := sq_nonneg b01
  have hiff : detB = b00 * b11 ↔ b01 = 0 := by
    constructor
    · intro h
      have h0 : b01 ^ 2 = 0 := by omega
      exact (int_sq_eq_zero_iff b01).mp h0
    · intro h
      have h0 : b01 ^ 2 = 0 := (int_sq_eq_zero_iff b01).mpr h
      omega
  exact ⟨hid, by omega, hiff⟩
