-- Prove2me | Definitions.hex_bc.hex_25.Def_GroundTheory_LocalFields_ArtinConductorMax
-- name    : GroundTheory_LocalFields_ArtinConductorMax
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:31:54.184095+00:00
-- url     : https://prove2.me/theorems/bc25650b-4737-58ca-88ca-9fc60dc37e67
-- title:
--   Artin Conductor Max
-- statement:
--   Definitions and structural lemmas for Artin Conductor Max, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorMax.lean

import Mathlib
import Definitions.hex_21.hex_54.Def_GroundTheory_LocalFields_ArtinConductorDiscriminant
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_82.hex_17.Thm_GroundTheory_LocalField_charRep_apply
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_f5.hex_51.Thm_GroundTheory_LocalField_lowerRamificationGroupReal_eq_top
import Theorems.hex_eb.hex_91.Thm_GroundTheory_LocalField_map_upperRamificationGroup_restrictAut
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_20.hex_40.Thm_GroundTheory_LocalField_restrictAut_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
import Theorems.hex_7c.hex_23.Thm_GroundTheory_LocalField_upperRamificationGroup_of_nonpos
import Theorems.hex_d8.hex_72.Thm_GroundTheory_LocalField_upperRamificationGroup_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.charRep_apply
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_integerAlgEquivOfAlgEquiv_apply
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhiOrderIso_apply
attribute [local simp] GroundTheory.LocalField.herbrandPhi_herbrandPsi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_herbrandPhi
attribute [local simp] GroundTheory.LocalField.herbrandPsi_zero
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.lowerIndex_inv
attribute [local simp] GroundTheory.LocalField.lowerIndex_one
attribute [local simp] GroundTheory.LocalField.lowerIndex_restrictScalars
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_herbrandPhi
attribute [local simp] GroundTheory.LocalField.upperRamificationGroup_zero


set_option autoImplicit false
noncomputable section
namespace GroundTheory.LocalField
open ValuativeRel Module Representation
section Separate
end Separate
section Cut
variable {K Ω : Type*} [Field K] [Field Ω] [Algebra K Ω] {L : IntermediateField K Ω}
def kerFixedField (ψ : (L ≃ₐ[K] L) →* ℂˣ) : IntermediateField K Ω :=
  IntermediateField.lift (IntermediateField.fixedField ψ.ker)
theorem kerFixedField_le (ψ : (L ≃ₐ[K] L) →* ℂˣ) : kerFixedField ψ ≤ L :=
  IntermediateField.lift_le _
instance [FiniteDimensional K L] (ψ : (L ≃ₐ[K] L) →* ℂˣ) : FiniteDimensional K (kerFixedField ψ) :=
  (IntermediateField.liftAlgEquiv (IntermediateField.fixedField ψ.ker)).toLinearEquiv.finiteDimensional
instance [FiniteDimensional K L] [IsGalois K L] (ψ : (L ≃ₐ[K] L) →* ℂˣ) :
    IsGalois K (kerFixedField ψ) :=
  IsGalois.of_algEquiv (IntermediateField.liftAlgEquiv (IntermediateField.fixedField ψ.ker))
theorem ker_restrictAut_kerFixedField [FiniteDimensional K L] [IsGalois K L]
    (ψ : (L ≃ₐ[K] L) →* ℂˣ) : (restrictAut (kerFixedField_le ψ)).ker = ψ.ker := by
  ext σ
  rw [MonoidHom.mem_ker]
  conv_rhs => rw [← IntermediateField.fixingSubgroup_fixedField ψ.ker]
  rw [IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro h1 y hy
    have := congrArg (fun τ : kerFixedField ψ ≃ₐ[K] kerFixedField ψ ↦
      ((τ ⟨y.1, (IntermediateField.mem_lift y).2 hy⟩ : kerFixedField ψ) : Ω)) h1
    simp only [restrictAut_apply, AlgEquiv.one_apply] at this
    exact Subtype.ext this
  · intro h1
    refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
    rw [restrictAut_apply, AlgEquiv.one_apply]
    exact congrArg Subtype.val (h1 _ ((IntermediateField.mem_lift ⟨x.1, kerFixedField_le ψ x.2⟩).1 x.2))
end Cut
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
section Max
variable (L : IntermediateField K Ω) [FiniteDimensional K L] [IsAbelianGalois K L]
end Max
section Factor
variable {L : IntermediateField K Ω} [FiniteDimensional K L] [IsGalois K L]
theorem restrictAut_surjective {M : IntermediateField K Ω} [FiniteDimensional K M] [IsGalois K M]
    (h : M ≤ L) : Function.Surjective (restrictAut (K := K) h) := by
  have hr := map_upperRamificationGroup_restrictAut (K := K) (Ω := Ω) h (-1)
  rw [upperRamificationGroup_of_nonpos (by norm_num), lowerRamificationGroupReal_eq_top le_rfl,
    upperRamificationGroup_of_nonpos (by norm_num), lowerRamificationGroupReal_eq_top le_rfl] at hr
  intro τ
  have hτ : τ ∈ (⊤ : Subgroup (L ≃ₐ[K] L)).map (restrictAut h) := hr ▸ Subgroup.mem_top τ
  obtain ⟨σ, _, hσ⟩ := hτ
  exact ⟨σ, hσ⟩
theorem exists_injective_comp_restrictAut_eq {M : IntermediateField K Ω} [FiniteDimensional K M]
    [IsGalois K M] (h : M ≤ L) (ψ : (L ≃ₐ[K] L) →* ℂˣ) (hker : (restrictAut h).ker = ψ.ker) :
    ∃ ψ' : (M ≃ₐ[K] M) →* ℂˣ, Function.Injective ψ' ∧ ψ'.comp (restrictAut h) = ψ := by
  have hsurj := restrictAut_surjective (K := K) (Ω := Ω) h
  let ψ' : (M ≃ₐ[K] M) →* ℂˣ := (restrictAut h).liftOfSurjective hsurj ⟨ψ, hker.le⟩
  have hcomp : ψ'.comp (restrictAut h) = ψ :=
    (restrictAut h).liftOfRightInverse_comp _ (Function.rightInverse_surjInv hsurj) ⟨ψ, hker.le⟩
  refine ⟨ψ', ?_, hcomp⟩
  rw [injective_iff_map_eq_one]
  intro τ hτ
  obtain ⟨σ, rfl⟩ := hsurj τ
  have hσ : σ ∈ ψ.ker := by
    rw [MonoidHom.mem_ker, ← hcomp]
    exact hτ
  rw [← hker] at hσ
  exact hσ
theorem isAbelianGalois_of_ker_eq {M : IntermediateField K Ω} [FiniteDimensional K M]
    [IsGalois K M] (h : M ≤ L) (ψ : (L ≃ₐ[K] L) →* ℂˣ) (hker : (restrictAut h).ker = ψ.ker) :
    IsAbelianGalois K M := by
  obtain ⟨ψ', hinj, -⟩ := exists_injective_comp_restrictAut_eq h ψ hker
  have : IsMulCommutative (M ≃ₐ[K] M) := ⟨⟨fun a b ↦ hinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
  exact { }
instance (ψ : (L ≃ₐ[K] L) →* ℂˣ) : IsAbelianGalois K (kerFixedField ψ) :=
  isAbelianGalois_of_ker_eq (kerFixedField_le ψ) ψ (ker_restrictAut_kerFixedField ψ)
end Factor
end GroundTheory.LocalField


