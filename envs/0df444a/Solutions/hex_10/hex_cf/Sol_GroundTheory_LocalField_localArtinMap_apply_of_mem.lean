-- Prove2me | solution 1 for GroundTheory.LocalField.localArtinMap_apply_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:29:45.53015+00:00
-- url     : https://prove2.me/submissions/1e5e1364-a701-4620-ac0c-d5882e2b6e26

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_1c.hex_fa.Thm_GroundTheory_LocalField_baseChangeArtinMap_apply
import Theorems.hex_db.hex_b9.Thm_GroundTheory_LocalField_baseChangeArtinMap_eq
import Theorems.hex_8b.hex_38.Thm_GroundTheory_LocalField_Abstract_ClassFieldData_limitRestrict_reciprocityLimit
import Theorems.hex_82.hex_77.Thm_GroundTheory_LocalField_baseUnitsEquiv_norm
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
import Theorems.hex_51.hex_bf.Thm_GroundTheory_LocalField_localArtinMap_apply
import Theorems.hex_1f.hex_d7.Thm_GroundTheory_LocalField_localReciprocityLimit_baseUnitsEquiv
import Theorems.hex_74.hex_12.Thm_GroundTheory_LocalField_topologicalAbelianizationEquiv_mk_apply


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
open Abstract ValuativeRel
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
namespace GroundTheory.LocalField
theorem _root_.solution (x : Eˣ) {y : Ω} (hy : y ∈ maximalAbelianExtension K Ω) :
    ((localArtinMap E Ω x ⟨y, maximalAbelianExtension_le_restrictScalars E hy⟩ :
      maximalAbelianExtension E Ω) : Ω) =
      ((localArtinMap K Ω (normUnits K E x) ⟨y, hy⟩ : maximalAbelianExtension K Ω) : Ω) := by
  rw [← baseChangeArtinMap_eq]
  set a := (unitsEquivFixingOpen K E).symm x with ha
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
    ((localClassFieldData K Ω).reciprocityLimit (classFieldAxiom_units K Ω) (fixingOpenSubgroup E) a)
  rw [baseChangeArtinMap_apply E x g hg]
  have hE : (E.fixingSubgroup.subgroupOf ⊤).FiniteIndex :=
    inferInstanceAs (((fixingOpenSubgroup E : Subgroup (Ω ≃ₐ[K] Ω)).subgroupOf
      ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω))).FiniteIndex)
  have hN : normUnits K E x = baseUnitsEquiv (norm Ωˣ ((⊤ : OpenSubgroup (Ω ≃ₐ[K] Ω)) :
      Subgroup (Ω ≃ₐ[K] Ω)) ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) :
        Subgroup (Ω ≃ₐ[K] Ω)) a) := by
    erw [baseUnitsEquiv_norm E a]
    congr 1
  have hlim := (localClassFieldData K Ω).limitRestrict_reciprocityLimit (classFieldAxiom_units K Ω)
    (le_top : fixingOpenSubgroup E ≤ ⊤) a
  rw [← hg, limitRestrict_mk] at hlim
  rw [hN, localArtinMap_apply, localReciprocityLimit_baseUnitsEquiv, ← hlim, topAbelianizationEquiv_mk,
    topologicalAbelianizationEquiv_mk_apply]
end GroundTheory.LocalField
