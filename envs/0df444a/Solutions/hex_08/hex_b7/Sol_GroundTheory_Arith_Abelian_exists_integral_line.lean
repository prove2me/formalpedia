-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_integral_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:34:26.227928+00:00
-- url     : https://prove2.me/submissions/69e79b0f-e2c5-4a85-acfa-acae07b91583

import Mathlib
import Definitions.hex_91.hex_d5.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeron
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Theorems.hex_a5.hex_60.Thm_GroundTheory_Arith_Abelian_exists_line_of_add_eq_zero
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine
noncomputable section
open IsLocalRing
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution [DecidableEq K] {x₁ y₁ x₂ y₂ x₃ y₃ : 𝒪}
    (h₁ : (curveK K W).Nonsingular (ι x₁) (ι y₁)) (h₂ : (curveK K W).Nonsingular (ι x₂) (ι y₂))
    (h₃ : (curveK K W).Nonsingular (ι x₃) (ι y₃))
    (hs : Point.some _ _ h₁ + Point.some _ _ h₂ + Point.some _ _ h₃ = 0) :
    ∃ ℓ ν : 𝒪, y₁ = ℓ * x₁ + ν ∧ y₂ = ℓ * x₂ + ν ∧ y₃ = ℓ * x₃ + ν ∧
      x₁ + x₂ + x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ ∧
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = W.a₄ - 2 * ℓ * ν - W.a₁ * ν - W.a₃ * ℓ ∧
      x₁ * x₂ * x₃ = ν ^ 2 + W.a₃ * ν - W.a₆ := by
  obtain ⟨L, N, e1, e2, e3, v1, v2, v3⟩ := exists_line_of_add_eq_zero h₁ h₂ h₃ hs
  have hinj := IsFractionRing.injective 𝒪 K

  have hL : ∃ ℓ : 𝒪, ι ℓ = L := by
    by_cases hL0 : L = 0
    · exact ⟨0, by rw [hL0, map_zero]⟩
    rcases ValuationRing.isInteger_or_isInteger 𝒪 L with ⟨ℓ, hℓ⟩ | ⟨t, ht⟩
    · exact ⟨ℓ, hℓ⟩
    have hLt : L * ι t = 1 := by rw [ht, mul_inv_cancel₀ hL0]
    by_cases hu : IsUnit t
    · refine ⟨↑hu.unit⁻¹, ?_⟩
      have h1 : ι t * ι ↑hu.unit⁻¹ = 1 := by rw [← map_mul, hu.mul_val_inv, map_one]
      calc ι ↑hu.unit⁻¹ = ι ↑hu.unit⁻¹ * (L * ι t) := by rw [hLt, mul_one]
        _ = L * (ι t * ι ↑hu.unit⁻¹) := by ring
        _ = L := by rw [h1, mul_one]
    · exfalso
      have key : ι (1 : 𝒪) = ι ((x₁ + x₂ + x₃) * t ^ 2 - W.a₁ * t + W.a₂ * t ^ 2) := by
        simp only [map_add, map_sub, map_mul, map_pow, map_one]
        rw [v1]
        simp only [WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂]
        linear_combination (-(L * ι t + 1) - ι W.a₁ * ι t) * hLt
      have h1 := hinj key
      have ht' : t ∈ maximalIdeal 𝒪 := (mem_maximalIdeal t).2 hu
      have hm : (1 : 𝒪) ∈ maximalIdeal 𝒪 := by
        rw [h1]
        refine Ideal.add_mem _ (Ideal.sub_mem _ ?_ ?_) ?_
        · exact Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_left _ _ ht')
        · exact Ideal.mul_mem_left _ _ ht'
        · exact Ideal.mul_mem_left _ _ (by rw [pow_two]; exact Ideal.mul_mem_left _ _ ht')
      exact (maximalIdeal.isMaximal 𝒪).ne_top ((Ideal.eq_top_iff_one _).2 hm)
  obtain ⟨ℓ, rfl⟩ := hL
  refine ⟨ℓ, y₁ - ℓ * x₁, by ring, hinj ?_, hinj ?_, hinj ?_, hinj ?_, hinj ?_⟩
  · simp only [map_add, map_sub, map_mul]; rw [e1, e2]; ring
  · simp only [map_add, map_sub, map_mul]; rw [e1, e3]; ring
  · simp only [map_add, map_sub, map_mul, map_pow]; rw [v1]; simp
  · have hN : N = ι y₁ - ι ℓ * ι x₁ := by rw [e1]; ring
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]; rw [v2, hN]; simp
  · have hN : N = ι y₁ - ι ℓ * ι x₁ := by rw [e1]; ring
    simp only [map_add, map_sub, map_mul, map_pow]; rw [v3, hN]; simp
end GroundTheory.Arith.Abelian
