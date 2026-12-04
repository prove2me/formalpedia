-- Prove2me | solution 1 for GroundTheory.LocalField.map_unitFiltrationUnits_localArtinMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:41:36.679042+00:00
-- url     : https://prove2.me/submissions/029456dc-1bba-4855-9632-9e420dbff432

import Mathlib
import Definitions.hex_d2.hex_25.Def_GroundTheory_LocalFields_ConductorReciprocity
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Theorems.hex_87.hex_60.Thm_GroundTheory_LocalField_mem_upperRamificationGroupAb
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_54.hex_36.Thm_GroundTheory_LocalField_coe_integerAlgEquivOfAlgEquiv_apply
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_95.hex_00.Thm_GroundTheory_LocalField_continuous_localArtinMap
import Theorems.hex_49.hex_84.Thm_GroundTheory_LocalField_continuous_restrictAb
import Theorems.hex_7a.hex_09.Thm_GroundTheory_LocalField_exists_finite_abelian_mem
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_6e.hex_c4.Thm_GroundTheory_LocalField_herbrandPhiOrderIso_apply
import Theorems.hex_d7.hex_10.Thm_GroundTheory_LocalField_herbrandPhi_herbrandPsi
import Theorems.hex_a8.hex_04.Thm_GroundTheory_LocalField_herbrandPsi_herbrandPhi
import Theorems.hex_9c.hex_68.Thm_GroundTheory_LocalField_herbrandPsi_zero
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_74.hex_f0.Thm_GroundTheory_LocalField_isAbelianGalois_of_le_maximalAbelianExtension
import Theorems.hex_85.hex_35.Thm_GroundTheory_LocalField_isCompact_unitFiltrationUnits
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_41.hex_1c.Thm_GroundTheory_LocalField_lowerIndex_inv
import Theorems.hex_fe.hex_dd.Thm_GroundTheory_LocalField_lowerIndex_one
import Theorems.hex_cf.hex_63.Thm_GroundTheory_LocalField_lowerIndex_restrictScalars
import Theorems.hex_47.hex_07.Thm_GroundTheory_LocalField_map_unitFiltrationUnits_restrictAb_localArtinMap
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_1d.hex_04.Thm_GroundTheory_LocalField_restrictAb_apply
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_54.hex_03.Thm_GroundTheory_LocalField_upperRamificationGroup_herbrandPhi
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
open ValuativeRel
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [IsSepClosure K Ω]
namespace GroundTheory.LocalField
theorem _root_.solution (n : ℕ) :
    (unitFiltrationUnits K n).map (localArtinMap K Ω) = upperRamificationGroupAb K Ω n := by
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [mem_upperRamificationGroupAb]
    intro L _ _
    rw [← map_unitFiltrationUnits_restrictAb_localArtinMap L n]
    exact ⟨x, hx, rfl⟩
  intro g hg
  rw [mem_upperRamificationGroupAb] at hg
  let ι := {L : IntermediateField K Ω // FiniteDimensional K L ∧ IsAbelianGalois K L}
  have hle : ∀ L : ι, L.1 ≤ maximalAbelianExtension K Ω := fun L => by
    have := L.2.1
    have := L.2.2
    exact le_maximalAbelianExtension L.1
  let t : ι → Set Kˣ := fun L => {x | x ∈ unitFiltrationUnits K n ∧
    ∀ (y : Ω) (hy : y ∈ L.1), localArtinMap K Ω x ⟨y, hle L hy⟩ = g ⟨y, hle L hy⟩}

  have ht : ∀ L : ι, t L = (unitFiltrationUnits K n : Set Kˣ) ∩
      (fun x => haveI := L.2.1; haveI := L.2.2
        restrictAb L.1 (le_maximalAbelianExtension L.1) (localArtinMap K Ω x)) ⁻¹'
        {haveI := L.2.1; haveI := L.2.2; restrictAb L.1 (le_maximalAbelianExtension L.1) g} := by
    intro L
    have := L.2.1
    have := L.2.2
    ext x
    simp only [t, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      SetLike.mem_coe]
    refine and_congr_right fun _ => ⟨fun h => ?_, fun h y hy => ?_⟩
    · refine AlgEquiv.ext fun y => Subtype.ext ?_
      rw [restrictAb_apply, restrictAb_apply]
      exact congrArg Subtype.val (h y.1 y.2)
    · have := congrArg (fun σ : L.1 ≃ₐ[K] L.1 => ((σ ⟨y, hy⟩ : L.1) : Ω)) h
      simp only [restrictAb_apply] at this
      exact Subtype.ext this
  have hι : Nonempty ι := ⟨⟨⊥, inferInstance, isAbelianGalois_of_le_maximalAbelianExtension ⊥ bot_le⟩⟩
  have hcl : ∀ L : ι, IsClosed ((fun x => haveI := L.2.1; haveI := L.2.2
      restrictAb L.1 (le_maximalAbelianExtension L.1) (localArtinMap K Ω x)) ⁻¹'
        {haveI := L.2.1; haveI := L.2.2; restrictAb L.1 (le_maximalAbelianExtension L.1) g}) := by
    intro L
    have := L.2.1
    have := L.2.2
    have : T2Space (L.1 ≃ₐ[K] L.1) := krullTopology_t2
    exact isClosed_singleton.preimage ((continuous_restrictAb L.1 _).comp continuous_localArtinMap)
  have hdir : Directed (· ⊇ ·) t := by
    intro L₁ L₂
    have := L₁.2.1
    have := L₁.2.2
    have := L₂.2.1
    have := L₂.2.2
    have hab : IsAbelianGalois K (L₁.1 ⊔ L₂.1 : IntermediateField K Ω) :=
      isAbelianGalois_of_le_maximalAbelianExtension _ (sup_le (hle L₁) (hle L₂))
    refine ⟨⟨L₁.1 ⊔ L₂.1, inferInstance, hab⟩, ?_, ?_⟩
    · exact fun x hx => ⟨hx.1, fun y hy => hx.2 y (le_sup_left (b := L₂.1) hy)⟩
    · exact fun x hx => ⟨hx.1, fun y hy => hx.2 y (le_sup_right (a := L₁.1) hy)⟩
  have hnon : ∀ L, (t L).Nonempty := by
    intro L
    have := L.2.1
    have := L.2.2
    have hgL := hg L.1
    rw [← map_unitFiltrationUnits_restrictAb_localArtinMap L.1 n] at hgL
    obtain ⟨x, hxn, hxg⟩ := hgL
    refine ⟨x, ?_⟩
    rw [ht L]
    exact ⟨hxn, hxg⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed t hdir hnon
    (fun L => by rw [ht L]; exact (isCompact_unitFiltrationUnits n).inter_right (hcl L))
    (fun L => by rw [ht L]; exact (isCompact_unitFiltrationUnits n).isClosed.inter (hcl L))
  rw [Set.mem_iInter] at hx
  obtain ⟨L₀⟩ := hι
  refine ⟨x, (hx L₀).1, ?_⟩
  refine AlgEquiv.ext fun y => Subtype.ext ?_
  obtain ⟨L, hfin, hab, hyL⟩ := exists_finite_abelian_mem y.2
  exact congrArg Subtype.val ((hx ⟨L, hfin, hab⟩).2 y hyL)
end GroundTheory.LocalField
