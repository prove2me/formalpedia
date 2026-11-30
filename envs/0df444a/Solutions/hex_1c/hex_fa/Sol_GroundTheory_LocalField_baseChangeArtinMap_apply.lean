-- Prove2me | solution 1 for GroundTheory.LocalField.baseChangeArtinMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T14:24:46.337438+00:00
-- url     : https://prove2.me/submissions/d9a4afa2-9da0-47a7-81d5-216df71994d8

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units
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
omit [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (x : Eˣ)
    (g : ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)))
    (hg : (QuotientGroup.mk g : TopologicalAbelianization _) =
      (localClassFieldData K Ω).reciprocityLimit
      (classFieldAxiom_units K Ω) (fixingOpenSubgroup E) ((unitsEquivFixingOpen K E).symm x))
    (y : maximalAbelianExtension E Ω) :
    ((baseChangeArtinMap K E x y : maximalAbelianExtension E Ω) : Ω) = (g : Ω ≃ₐ[K] Ω) y := by
  have h : baseChangeArtinMap K E x = topologicalAbelianizationEquiv E Ω
      (topologicalAbelianizationMap (fixingSubgroupHomeomorph E).toMulEquiv.toMonoidHom
        (fixingSubgroupHomeomorph E).continuous ((localClassFieldData K Ω).reciprocityLimit
          (classFieldAxiom_units K Ω) (fixingOpenSubgroup E) ((unitsEquivFixingOpen K E).symm x))) :=
    rfl
  rw [h, ← hg]
  change ((topologicalAbelianizationEquiv E Ω
    (QuotientGroup.mk (fixingSubgroupHomeomorph E g) : TopologicalAbelianization (Ω ≃ₐ[E] Ω)) y :
      maximalAbelianExtension E Ω) : Ω) = _
  rw [topologicalAbelianizationEquiv_mk_apply]
  rfl
end GroundTheory.LocalField
