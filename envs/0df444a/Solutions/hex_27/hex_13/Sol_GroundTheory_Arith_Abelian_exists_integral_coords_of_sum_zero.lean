-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_integral_coords_of_sum_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:23:43.662601+00:00
-- url     : https://prove2.me/submissions/e5cf7083-8275-4b41-bcf3-224951c9a743

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Theorems.hex_80.hex_be.Thm_GroundTheory_Arith_Abelian_pi_sq_dvd_y_of_double_root
import Theorems.hex_58.hex_9d.Thm_GroundTheory_Arith_Abelian_triple_cusp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
include hπ
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) {A₂ : 𝒪} (h2 : W.a₂ = π * A₂) (h3 : π ^ 2 ∣ W.a₃)
    (h4 : π ^ 3 ∣ W.a₄) (h6 : π ^ 4 ∣ W.a₆) {P₁ P₂ P₃ : (curveK K W).Point}
    (hP₁ : P₁ ∉ E0Set K W) (hP₂ : P₂ ∉ E0Set K W) (hP₃ : P₃ ∉ E0Set K W)
    (hs : P₁ + P₂ + P₃ = 0) :
    ∃ X₁ y₁ X₂ y₂ X₃ y₃ : 𝒪, (∃ h, P₁ = Point.some (ι (π * X₁)) (ι y₁) h) ∧
      (∃ h, P₂ = Point.some (ι (π * X₂)) (ι y₂) h) ∧ (∃ h, P₃ = Point.some (ι (π * X₃)) (ι y₃) h) ∧
      π ∣ X₁ + X₂ + X₃ + A₂ ∧ π ∣ X₁ * X₂ + X₁ * X₃ + X₂ * X₃ ∧ π ∣ X₁ * X₂ * X₃ := by
  have d2 : π ∣ W.a₂ := ⟨A₂, h2⟩
  have d3 : π ∣ W.a₃ := (dvd_pow_self π two_ne_zero).trans h3
  have d4 : π ∣ W.a₄ := (dvd_pow_self π three_ne_zero).trans h4
  have d6 : π ∣ W.a₆ := (dvd_pow_self π four_ne_zero).trans h6
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, p₁, p₂, p₃, e₁, e₂, e₃, ⟨X₁, rfl⟩, dy₁, ⟨X₂, rfl⟩, -,
    ⟨X₃, rfl⟩, -, ⟨L, rfl⟩, -, l1, -, -, v1, v2, v3⟩ :=
    triple_cusp K W hπ h1 d2 d3 d4 d6 hP₁ hP₂ hP₃ hs
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨B₃, hB₃⟩ := h3
  obtain ⟨B₄, hB₄⟩ := h4
  obtain ⟨B₆, hB₆⟩ := h6
  obtain ⟨⟨Y₁, rfl⟩, -⟩ := pi_sq_dvd_y_of_double_root W hπ hA₁ h2 hB₃ (A₄ := π * B₄) (by rw [hB₄]; ring)
    (A₆ := π * B₆) (by rw [hB₆]; ring) e₁ rfl dy₁
  have hν : ν = π ^ 2 * (Y₁ - L * X₁) := by linear_combination -l1
  subst hν
  rw [hA₁, h2] at v1
  rw [hA₁, hB₃, hB₄] at v2
  rw [hB₃, hB₆] at v3
  have hπ0 := hπ.ne_zero
  refine ⟨X₁, _, X₂, y₂, X₃, y₃, p₁, p₂, p₃,
    ⟨L ^ 2 + A₁ * L, mul_left_cancel₀ hπ0 (by linear_combination v1)⟩,
    ⟨B₄ - 2 * L * (Y₁ - L * X₁) - A₁ * (Y₁ - L * X₁) - B₃ * L,
      mul_left_cancel₀ (pow_ne_zero 2 hπ0) (by linear_combination v2)⟩,
    ⟨(Y₁ - L * X₁) ^ 2 + B₃ * (Y₁ - L * X₁) - B₆,
      mul_left_cancel₀ (pow_ne_zero 3 hπ0) (by linear_combination v3)⟩⟩
end GroundTheory.Arith.Abelian
