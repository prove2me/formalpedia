-- Prove2me | solution 1 for GroundTheory.Global.IdeleClassLimit.exists_eq_add_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:59.486115+00:00
-- url     : https://prove2.me/submissions/3d0f5a04-eb3c-4908-ba82-6df4b8e669e8

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_0c.hex_b8.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlacesQuadratic
import Definitions.hex_aa.hex_d7.Def_GroundTheory_GlobalFields_NormResidueSymbol_Functorial
import Definitions.hex_b4.hex_58.Def_GroundTheory_GlobalFields_GlobalReciprocity_RealPlaces
import Theorems.hex_a9.hex_88.Thm_GroundTheory_Global_IdeleClassLimit_exists_algebraMap_eq_of_apply_eq
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IntermediateField
  GroundTheory.LocalField.Abstract IdeleGroup
open scoped GroundTheory.LocalField.Abstract ComplexConjugate NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield
variable {K E : FiniteSubfield} [Fact (K ≤ E)] (τ : E.1 ≃ₐ[K.1] E.1)
variable {τ} (hτ : τ * τ = 1) {i : E.1} (hi : i * i = -1) (hτi : τ i = -i)
include hτ hi hτi
namespace GroundTheory.Global.IdeleClassLimit
theorem _root_.solution (e : E.1) : ∃ s t : (fixedSubfield τ).1,
    algebraMap (fixedSubfield τ).1 E.1 s + i * algebraMap (fixedSubfield τ).1 E.1 t = e := by
  have hττ : ∀ x, τ (τ x) = x := fun x ↦ by rw [← AlgEquiv.mul_apply, hτ, AlgEquiv.one_apply]
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [mul_zero, zero_eq_neg] at hi
    exact one_ne_zero hi
  have h2 : (2 : E.1) ≠ 0 := two_ne_zero
  obtain ⟨s, hs⟩ := exists_algebraMap_eq_of_apply_eq τ (e := (e + τ e) / 2) (by
    rw [map_div₀, map_add, hττ, map_ofNat, add_comm])
  obtain ⟨t, ht⟩ := exists_algebraMap_eq_of_apply_eq τ (e := (e - τ e) / (2 * i)) (by
    rw [map_div₀, map_sub, map_mul, hττ, hτi, map_ofNat]
    field_simp
    ring)
  refine ⟨s, t, ?_⟩
  rw [hs, ht]
  field_simp
  ring
end GroundTheory.Global.IdeleClassLimit
