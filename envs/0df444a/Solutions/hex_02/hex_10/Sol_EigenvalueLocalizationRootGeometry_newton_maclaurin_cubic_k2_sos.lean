-- Prove2me | solution 1 for EigenvalueLocalizationRootGeometry.newton_maclaurin_cubic_k2_sos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T03:10:11.825604+00:00
-- url     : https://prove2.me/submissions/1cfc572b-57f0-490e-a1c5-42785f62f034

import Mathlib.Tactic
import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW

open EigenvalueLocalizationRootGeometry
theorem solution (r₁ r₂ r₃ : Int) :
    let e₁ := r₁ + r₂ + r₃;
    let e₂ := r₁ * r₂ + r₂ * r₃ + r₃ * r₁;
    let e₃ := r₁ * r₂ * r₃;
    2 * (e₂ ^ 2 - 3 * e₁ * e₃)
      = r₁ ^ 2 * (r₂ - r₃) ^ 2 + r₂ ^ 2 * (r₃ - r₁) ^ 2 + r₃ ^ 2 * (r₁ - r₂) ^ 2 ∧
    3 * e₁ * e₃ ≤ e₂ ^ 2 := by
  intro e₁ e₂ e₃
  have h : 2 * (e₂ ^ 2 - 3 * e₁ * e₃) = r₁ ^ 2 * (r₂ - r₃) ^ 2 + r₂ ^ 2 * (r₃ - r₁) ^ 2 + r₃ ^ 2 * (r₁ - r₂) ^ 2 := by
    simp only [e₁, e₂, e₃]; ring
  refine ⟨h, ?_⟩
  nlinarith [sq_nonneg (r₁ * (r₂ - r₃)), sq_nonneg (r₂ * (r₃ - r₁)), sq_nonneg (r₃ * (r₁ - r₂))]
