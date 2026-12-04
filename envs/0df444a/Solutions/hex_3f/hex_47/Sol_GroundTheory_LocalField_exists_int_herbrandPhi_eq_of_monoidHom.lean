-- Prove2me | solution 1 for GroundTheory.LocalField.exists_int_herbrandPhi_eq_of_monoidHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:41:16.184138+00:00
-- url     : https://prove2.me/submissions/c0684e8b-68ce-487f-ad9a-5ef3e4755988

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
import Theorems.hex_77.hex_c0.Thm_GroundTheory_LocalField_exists_int_eq_of_forall_upperRamificationGroup_ne_of_isAbelianGalois
import Theorems.hex_a4.hex_4f.Thm_GroundTheory_LocalField_upperRamificationGroup_le_of_herbrandPhi_lt
import Theorems.hex_da.hex_17.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi_natCast
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_75.hex_98.Thm_GroundTheory_LocalField_map_upperRamificationGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
namespace GroundTheory.LocalField
theorem _root_.solution (ψ : (L ≃ₐ[K] L) →* ℂˣ) {j : ℕ}
    (hj : ¬ lowerRamificationGroup K L j ≤ ψ.ker)
    (hj1 : lowerRamificationGroup K L ((j : ℤ) + 1) ≤ ψ.ker) :
    ∃ m : ℤ, herbrandPhi K L j = m := by
  set M := IntermediateField.fixedField ψ.ker
  have hker : (AlgEquiv.restrictNormalHom (F := K) (K₁ := L) M).ker = ψ.ker := by
    rw [IntermediateField.restrictNormalHom_ker, IntermediateField.fixingSubgroup_fixedField]
  have hcomm : ∀ a b : (L ≃ₐ[K] L) ⧸ ψ.ker, a * b = b * a := fun a b ↦
    QuotientGroup.kerLift_injective ψ (by rw [map_mul, map_mul, mul_comm])
  have : IsMulCommutative (M ≃ₐ[K] M) := ⟨⟨fun a b ↦ by
    obtain ⟨a', rfl⟩ := (IsGalois.normalAutEquivQuotient ψ.ker).surjective a
    obtain ⟨b', rfl⟩ := (IsGalois.normalAutEquivQuotient ψ.ker).surjective b
    rw [← map_mul, ← map_mul, hcomm]⟩⟩
  have : IsAbelianGalois K M := { }
  apply exists_int_eq_of_forall_upperRamificationGroup_ne_of_isAbelianGalois (K := K) (M := M)
  intro w hw heq
  have h1 : upperRamificationGroup K M w = ⊥ := by
    rw [← map_upperRamificationGroup M w, Subgroup.map_eq_bot_iff, hker]
    exact (upperRamificationGroup_le_of_herbrandPhi_lt hw).trans hj1
  have h2 : upperRamificationGroup K M (herbrandPhi K L j) ≠ ⊥ := by
    rw [← map_upperRamificationGroup M, Ne, Subgroup.map_eq_bot_iff, hker,
      upperRamificationGroup_herbrandPhi_natCast]
    exact hj
  exact h2 (heq ▸ h1)
end GroundTheory.LocalField
