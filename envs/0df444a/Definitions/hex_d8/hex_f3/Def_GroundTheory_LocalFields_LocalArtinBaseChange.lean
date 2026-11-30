-- Prove2me | Definitions.hex_d8.hex_f3.Def_GroundTheory_LocalFields_LocalArtinBaseChange
-- name    : GroundTheory_LocalFields_LocalArtinBaseChange
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T14:13:35.761166+00:00
-- url     : https://prove2.me/theorems/d8f3e301-08dd-5bae-9053-77739b67c4bb
-- title:
--   Local Artin Base Change
-- statement:
--   Definitions and structural lemmas for Local Artin Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalArtinBaseChange.lean

import Mathlib
import Definitions.hex_d9.hex_c5.Def_GroundTheory_LocalFields_LocalArtinUniqueness
import Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
import Theorems.hex_7a.hex_b3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_commutator_le
import Theorems.hex_7a.hex_f2.Thm_GroundTheory_LocalField_finiteDimensional_extendScalars
import Theorems.hex_bc.hex_e9.Thm_GroundTheory_LocalField_isDiscreteModule_units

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
namespace GroundTheory.LocalField
open Abstract ValuativeRel
section Galois
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] (E : IntermediateField K Ω)
def restrictScalarsHom : (Ω ≃ₐ[E] Ω) →* (Ω ≃ₐ[K] Ω) :=
  (E.fixingSubgroup.subtype).comp (IntermediateField.fixingSubgroupEquiv E).symm.toMonoidHom
variable [FiniteDimensional K E]
theorem continuous_restrictScalarsHom : Continuous (restrictScalarsHom (K := K) (Ω := Ω) E) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨M, hM, hMs⟩ := (krullTopology_mem_nhds_one_iff K Ω s).1 hs
  have : FiniteDimensional K (M ⊔ E : IntermediateField K Ω) := inferInstance
  have : FiniteDimensional E (IntermediateField.extendScalars (le_sup_right : E ≤ M ⊔ E)) :=
    finiteDimensional_extendScalars _
  rw [Filter.mem_map, krullTopology_mem_nhds_one_iff]
  refine ⟨IntermediateField.extendScalars (le_sup_right : E ≤ M ⊔ E), inferInstance, fun σ hσ => ?_⟩
  apply hMs
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ x
    ((IntermediateField.mem_extendScalars _).2 (le_sup_left (a := M) (b := E) hx))
variable [IsGalois K Ω]
def fixingSubgroupHomeomorph :
    ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) ≃ₜ* (Ω ≃ₐ[E] Ω) :=
  have : T2Space (Ω ≃ₐ[K] Ω) := krullTopology_t2
  let e := (IntermediateField.fixingSubgroupEquiv E).symm.trans
    (MulEquiv.subgroupCongr (coe_fixingOpenSubgroup E).symm)
  have hc : Continuous e :=
    Continuous.subtype_mk (continuous_restrictScalarsHom E) fun σ => (e σ).2
  ContinuousMulEquiv.symm
    { e with
      continuous_toFun := hc
      continuous_invFun := (hc.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous }
omit [IsGalois K Ω] in

theorem maximalAbelianExtension_le_restrictScalars :
    maximalAbelianExtension K Ω ≤ (maximalAbelianExtension E Ω).restrictScalars K := by
  intro y hy
  rw [IntermediateField.mem_restrictScalars]
  change y ∈ IntermediateField.fixedField _
  rw [IntermediateField.mem_fixedField_iff]
  intro g hg
  have hle : (commutator (Ω ≃ₐ[E] Ω)).topologicalClosure ≤
      (commutator (Ω ≃ₐ[K] Ω)).topologicalClosure.comap (restrictScalarsHom E) := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      ((Subgroup.isClosed_topologicalClosure _).preimage (continuous_restrictScalarsHom E))
    rw [commutator, Subgroup.commutator_le]
    intro a _ b _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.le_topologicalClosure _
      (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
  exact (IntermediateField.mem_fixedField_iff _ _).1 hy _ (hle hg)
end Galois
section Data
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
instance isSepClosure_intermediateField (E : IntermediateField K Ω) : IsSepClosure E Ω :=
  ⟨IsSepClosure.sep_closed K, Algebra.isSeparable_tower_top_of_isSeparable K E Ω⟩
variable (E : IntermediateField K Ω) [FiniteDimensional K E]
variable (K) in

def unitsEquivFixingOpen :
    fixedModule Ωˣ ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) : Subgroup (Ω ≃ₐ[K] Ω)) ≃* Eˣ :=
  unitsEquivOfForall _ E
    (mem_iff_forall_of_fixingSubgroup_eq ((fixingOpenSubgroup E : OpenSubgroup (Ω ≃ₐ[K] Ω)) :
      Subgroup (Ω ≃ₐ[K] Ω)) rfl)
end Data
section Limit
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
omit [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K] [ValuativeRel Ω]
  [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  [FiniteDimensional K E] in
theorem le_restrictScalars (L : IntermediateField E Ω) : E ≤ L.restrictScalars K := fun x hx => by
  rw [IntermediateField.mem_restrictScalars]
  exact L.algebraMap_mem ⟨x, hx⟩
variable (K) in

def baseChangeArtinMap : Eˣ →* (maximalAbelianExtension E Ω ≃ₐ[E] maximalAbelianExtension E Ω) :=
  (topologicalAbelianizationEquiv E Ω).toMulEquiv.toMonoidHom.comp
    ((topologicalAbelianizationMap (fixingSubgroupHomeomorph E).toMulEquiv.toMonoidHom
      (fixingSubgroupHomeomorph E).continuous).comp
      (((localClassFieldData K Ω).reciprocityLimit (classFieldAxiom_units K Ω) (fixingOpenSubgroup E)).comp
        (unitsEquivFixingOpen K E).symm.toMonoidHom))
end Limit
section Properties
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
end Properties
section Frobenius
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
end Frobenius
section Functoriality
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  (E : IntermediateField K Ω) [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
end Functoriality
section Relative
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
  {E : IntermediateField K Ω} [FiniteDimensional K E]
attribute [local instance] isDiscreteModule_units
end Relative
end GroundTheory.LocalField


