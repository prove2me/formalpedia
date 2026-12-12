-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.newton_maclaurin_cubic_k2_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:11:09.276993+00:00
-- url     : https://prove2.me/submissions/3d703c0a-8cd1-455b-b074-31d184f12e4e

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_2a.hex_46.Thm_EigenvalueLocalizationRootGeometry_sq_nonneg_int

open EigenvalueLocalizationRootGeometry

theorem solution (r₁ r₂ r₃ : Int) :
    let e₁ := r₁ + r₂ + r₃;
    let e₂ := r₁ * r₂ + r₂ * r₃ + r₃ * r₁;
    let e₃ := r₁ * r₂ * r₃;
    2 * (e₂ ^ 2 - 3 * e₁ * e₃)
      = r₁ ^ 2 * (r₂ - r₃) ^ 2 + r₂ ^ 2 * (r₃ - r₁) ^ 2 + r₃ ^ 2 * (r₁ - r₂) ^ 2 ∧
    3 * e₁ * e₃ ≤ e₂ ^ 2 := by
  dsimp only
  have hid : 2 * ((r₁ * r₂ + r₂ * r₃ + r₃ * r₁) ^ 2 - 3 * (r₁ + r₂ + r₃) * (r₁ * r₂ * r₃))
      = r₁ ^ 2 * (r₂ - r₃) ^ 2 + r₂ ^ 2 * (r₃ - r₁) ^ 2 + r₃ ^ 2 * (r₁ - r₂) ^ 2 := by grind
  have h1 : 0 ≤ r₁ ^ 2 * (r₂ - r₃) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h2 : 0 ≤ r₂ ^ 2 * (r₃ - r₁) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  have h3 : 0 ≤ r₃ ^ 2 * (r₁ - r₂) ^ 2 := Int.mul_nonneg (sq_nonneg_int _) (sq_nonneg_int _)
  exact ⟨hid, by omega⟩
