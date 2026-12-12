-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.shapiro_n5_all_pairs_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T15:15:42.974132+00:00
-- url     : https://prove2.me/submissions/f4e4716b-e4f8-4af6-bee2-ae0498947f3a

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (x₁ x₂ x₃ x₄ x₅ : Int) :
    let S := x₁ + x₂ + x₃ + x₄ + x₅;
    let Q := x₁ * (x₂ + x₃) + x₂ * (x₃ + x₄) + x₃ * (x₄ + x₅) + x₄ * (x₅ + x₁) + x₅ * (x₁ + x₂);
    let pairs := (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2
        + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2
        + (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2;
    4 * S ^ 2 - 10 * Q = pairs ∧
    10 * Q ≤ 4 * S ^ 2 ∧
    (4 * S ^ 2 = 10 * Q ↔ x₁ = x₂ ∧ x₂ = x₃ ∧ x₃ = x₄ ∧ x₄ = x₅) := by
  dsimp only
  have hid : 4 * (x₁ + x₂ + x₃ + x₄ + x₅) ^ 2
        - 10 * (x₁ * (x₂ + x₃) + x₂ * (x₃ + x₄) + x₃ * (x₄ + x₅) + x₄ * (x₅ + x₁) + x₅ * (x₁ + x₂))
      = (x₁ - x₂) ^ 2 + (x₁ - x₃) ^ 2 + (x₁ - x₄) ^ 2 + (x₁ - x₅) ^ 2
        + (x₂ - x₃) ^ 2 + (x₂ - x₄) ^ 2 + (x₂ - x₅) ^ 2
        + (x₃ - x₄) ^ 2 + (x₃ - x₅) ^ 2 + (x₄ - x₅) ^ 2 := by grind
  have h1 := sq_nonneg_int (x₁ - x₂); have h2 := sq_nonneg_int (x₁ - x₃)
  have h3 := sq_nonneg_int (x₁ - x₄); have h4 := sq_nonneg_int (x₁ - x₅)
  have h5 := sq_nonneg_int (x₂ - x₃); have h6 := sq_nonneg_int (x₂ - x₄)
  have h7 := sq_nonneg_int (x₂ - x₅); have h8 := sq_nonneg_int (x₃ - x₄)
  have h9 := sq_nonneg_int (x₃ - x₅); have h10 := sq_nonneg_int (x₄ - x₅)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have e1 := sq_eq_zero_int (by omega : (x₁ - x₂) ^ 2 = 0)
    have e2 := sq_eq_zero_int (by omega : (x₂ - x₃) ^ 2 = 0)
    have e3 := sq_eq_zero_int (by omega : (x₃ - x₄) ^ 2 = 0)
    have e4 := sq_eq_zero_int (by omega : (x₄ - x₅) ^ 2 = 0)
    omega
  · rintro ⟨rfl, rfl, rfl, rfl⟩; grind
