-- Prove2me | Definitions.hex_03.hex_c4.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T05:57:27.681196+00:00
-- url     : https://prove2.me/theorems/03c46606-9a43-52c1-a8f8-697b008dc52e
-- title:
--   Invariant Split
-- statement:
--   Definitions and structural lemmas for Invariant Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/InvariantSplit.lean

import Mathlib
import Definitions.hex_7b.hex_51.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantLevels
import Definitions.hex_bb.hex_88.Def_GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_1f.hex_a1.Thm_GroundTheory_LocalField_IntermediateField_valuativeExtension_inclusion
import Theorems.hex_a7.hex_ef.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_isGalois
import Theorems.hex_de.hex_df.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_le_adjoin
import Theorems.hex_96.hex_95.Thm_GroundTheory_LocalField_IsUnramified_residueDegree_eq_finrank
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_c6.hex_da.Thm_GroundTheory_LocalField_exists_isPrimitiveRoot_card_pow_sub_one
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_28.hex_7b.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_2c.hex_b5.Thm_GroundTheory_LocalField_natCast_card_pow_sub_one_ne_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_11.hex_6d.Thm_GroundTheory_LocalField_ramificationIndex_eq_one_of_adjoin_eq_top
import Theorems.hex_d1.hex_a9.Thm_GroundTheory_LocalField_ramificationIndex_mul_residueDegree
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_08.hex_74.Thm_GroundTheory_LocalField_residueDegree_eq_finrank
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_d8.hex_a5.Thm_GroundTheory_ProfCoh_brauerInvFun_brauerInflation
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_72.hex_78.Thm_GroundTheory_ProfCoh_coe_galTowerKerEquiv_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_a7.hex_27.Thm_GroundTheory_ProfCoh_coe_unitsOfLE_hom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_19.hex_ca.Thm_GroundTheory_ProfCoh_evalCharacterEquiv_apply
import Theorems.hex_d8.hex_6d.Thm_GroundTheory_ProfCoh_exists_brauerInflation_eq
import Theorems.hex_08.hex_3c.Thm_GroundTheory_ProfCoh_finrank_unramifiedLevel
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_6b.hex_47.Thm_GroundTheory_ProfCoh_mem_range_unramifiedInv_iff
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_d6.hex_f7.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_96.hex_36.Thm_GroundTheory_ProfCoh_range_unitsInfl_two_eq_ker_unitsRes
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_e2.hex_66.Thm_GroundTheory_ProfCoh_unitsInfl_comp_unitsRes_eq_zero
import Theorems.hex_f4.hex_ca.Thm_GroundTheory_ProfCoh_unitsInfl_two_injective
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_42.hex_13.Thm_GroundTheory_ProfCoh_unitsInflationOfLE_comp_unitsInflation
import Theorems.hex_30.hex_1e.Thm_GroundTheory_ProfCoh_unitsResHom_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_67.hex_3b.Thm_GroundTheory_ProfCoh_unitsTowerHom_hom_apply
import Theorems.hex_41.hex_68.Thm_GroundTheory_ProfCoh_unramifiedInv_injective
import Theorems.hex_ef.hex_f7.Thm_GroundTheory_ProfCoh_unramifiedLevelInv_apply
import Theorems.hex_09.hex_77.Thm_GroundTheory_ProfCoh_unramifiedLevel_le
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.ramificationQuotientToUnits_mk
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.H1Iso_hom
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galTowerKerEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_unitsOfLE_hom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.evalCharacterEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsInflationCochains_f_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsRestrictHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.unitsTowerHom_hom_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel Ω]
  [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω] in

theorem brauerInflation_unitsInflationOfLE {E E' : IntermediateField F Ω} (h : E ≤ E')
    [FiniteDimensional F E] [Normal F E] [FiniteDimensional F E'] [Normal F E']
    (y : groupCohomology (galUnits F E) 2) :
    (brauerInflation E').hom ((unitsInflationOfLE h 2).hom y) = (brauerInflation E).hom y := by
  have e := congrArg (fun φ => φ.hom y) (unitsInflationOfLE_comp_unitsInflation (L := Ω) h 2)
  simpa only [ModuleCat.hom_comp, LinearMap.comp_apply] using e
theorem exists_unramifiedLevel_brauerInflation_eq (E : IntermediateField F Ω) [FiniteDimensional F E]
    [IsGalois F E] (N : ℕ+) (hEN : Module.finrank F E = N) (y : groupCohomology (galUnits F E) 2) :
    ∃ z : groupCohomology (galUnits F (unramifiedLevel F Ω N)) 2,
      (brauerInflation (unramifiedLevel F Ω N)).hom z = (brauerInflation E).hom y := by
  classical
  set n := Module.finrank F E with hn_def
  have hn : n ≠ 0 := Module.finrank_pos.ne'
  have hNn : (N : ℕ) = n := hEN.symm

  set q := Nat.card 𝓀[F] with hq_def
  set f := Module.finrank 𝓀[F] 𝓀[E] with hf_def
  have hQ : Nat.card 𝓀[E] = q ^ f := by
    have := Fintype.ofFinite 𝓀[F]
    have := Fintype.ofFinite 𝓀[E]
    rw [hq_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := 𝓀[F]) (V := 𝓀[E])]
  have hf : f ≠ 0 := by
    have := ramificationIndex_mul_residueDegree F E
    rw [residueDegree_eq_finrank] at this
    exact right_ne_zero_of_mul (this.trans_ne hn)

  have := IsSepClosure.sep_closed F (K := Ω)
  obtain ⟨ζ, hζE⟩ := exists_isPrimitiveRoot_card_pow_sub_one (K := E) (Ksep := Ω) hn
  have hζ : IsPrimitiveRoot ζ (q ^ (f * n) - 1) := by rwa [hQ, ← pow_mul] at hζE
  have hKζ := (isUnramifiedSubextension_adjoin (K := F) (Ksep := Ω) (mul_ne_zero hf hn) hζ).1
  have : FiniteDimensional F F⟮ζ⟯ := hKζ.1
  have : IsGalois F F⟮ζ⟯ := IsUnramifiedSubextension.isGalois hKζ
  set M : IntermediateField F Ω := E ⊔ F⟮ζ⟯ with hM_def
  have hEM : E ≤ M := le_sup_left
  let _ : Algebra E M := (IntermediateField.inclusion hEM).toRingHom.toAlgebra
  have : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional E M := Module.Finite.of_restrictScalars_finite F E M
  have : ValuativeExtension E M := IntermediateField.valuativeExtension_inclusion hEM

  let ζM : M := ⟨ζ, (le_sup_right : F⟮ζ⟯ ≤ M) (mem_adjoin_simple_self F ζ)⟩
  have hζM : IsPrimitiveRoot ζM (Nat.card 𝓀[E] ^ n - 1) :=
    (IsPrimitiveRoot.map_iff_of_injective (f := M.val) M.val.injective).1 hζE
  have htop : E⟮ζM⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hle : M ≤ ((E⟮ζM⟯).restrictScalars F).map M.val := by
      refine sup_le ?_ ?_
      · intro y hy
        exact ⟨algebraMap E M ⟨y, hy⟩, (E⟮ζM⟯).algebraMap_mem _, rfl⟩
      · rw [adjoin_simple_le_iff]
        exact ⟨ζM, mem_adjoin_simple_self E ζM, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  have : IsUnramified E M :=
    ⟨ramificationIndex_eq_one_of_adjoin_eq_top hζM (natCast_card_pow_sub_one_ne_zero (K := E) hn)
      htop⟩

  have hNM : unramifiedLevel F Ω N ≤ M :=
    (IsUnramifiedSubextension.le_adjoin (isUnramifiedSubextension_unramifiedLevel F Ω N)
      (mul_ne_zero hf hn) (by rw [finrank_unramifiedLevel, hNn]; exact dvd_mul_left n f) hζ).trans
      le_sup_right
  let _ : Algebra (unramifiedLevel F Ω N) M := (IntermediateField.inclusion hNM).toRingHom.toAlgebra
  have : IsScalarTower F (unramifiedLevel F Ω N) M := IsScalarTower.of_algebraMap_eq' rfl
  have : ValuativeExtension (unramifiedLevel F Ω N) M :=
    IntermediateField.valuativeExtension_inclusion hNM

  have hvanish := unitsInfl_comp_unitsRes_eq_zero F E (unramifiedLevel F Ω N) M
    (by rw [finrank_unramifiedLevel, hNn])

  have hAB : LinearMap.range (unitsInfl F (unramifiedLevel F Ω N) M 2).hom ≤
      LinearMap.range (unitsInfl F E M 2).hom := by
    rintro _ ⟨w, rfl⟩
    rw [range_unitsInfl_two_eq_ker_unitsRes F E M, LinearMap.mem_ker]
    exact congrArg (fun φ => φ.hom w) hvanish
  have hcardA : Nat.card (LinearMap.range (unitsInfl F (unramifiedLevel F Ω N) M 2).hom) = n := by
    rw [← Nat.card_congr (LinearEquiv.ofInjective _
      (unitsInfl_two_injective F (unramifiedLevel F Ω N) M)).toEquiv,
      natCard_groupCohomology_two_galUnits, finrank_unramifiedLevel, hNn]
  have hcardB : Nat.card (LinearMap.range (unitsInfl F E M 2).hom) = n := by
    rw [← Nat.card_congr (LinearEquiv.ofInjective _ (unitsInfl_two_injective F E M)).toEquiv,
      natCard_groupCohomology_two_galUnits]
  have : Finite (LinearMap.range (unitsInfl F E M 2).hom) :=
    Nat.finite_of_card_ne_zero (hcardB.trans_ne hn)
  have hBA : LinearMap.range (unitsInfl F E M 2).hom ≤
      LinearMap.range (unitsInfl F (unramifiedLevel F Ω N) M 2).hom := by
    have : Finite (LinearMap.range (unitsInfl F E M 2).hom).toAddSubgroup := this
    have h := AddSubgroup.eq_of_le_of_card_ge (H := (LinearMap.range
      (unitsInfl F (unramifiedLevel F Ω N) M 2).hom).toAddSubgroup)
      (K := (LinearMap.range (unitsInfl F E M 2).hom).toAddSubgroup) hAB
      (by
        change Nat.card (LinearMap.range (unitsInfl F E M 2).hom) ≤
          Nat.card (LinearMap.range (unitsInfl F (unramifiedLevel F Ω N) M 2).hom)
        rw [hcardA, hcardB])
    intro v hv
    have hv' : v ∈ (LinearMap.range (unitsInfl F E M 2).hom).toAddSubgroup := hv
    rw [← h] at hv'
    exact hv'
  obtain ⟨z, hz⟩ := hBA ⟨y, rfl⟩
  refine ⟨z, ?_⟩
  rw [← brauerInflation_unitsInflationOfLE F Ω hNM, ← brauerInflation_unitsInflationOfLE F Ω hEM]
  exact congrArg (brauerInflation M).hom hz
theorem exists_brauerInflation_unramifiedLevel (x : galoisBrauerGroup F Ω) :
    ∃ (n : ℕ+) (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2),
      (brauerInflation (unramifiedLevel F Ω n)).hom y = x := by
  obtain ⟨E, y, rfl⟩ := exists_brauerInflation_eq x
  obtain ⟨z, hz⟩ := exists_unramifiedLevel_brauerInflation_eq F Ω E.toIntermediateField
    ⟨Module.finrank F E.toIntermediateField, Module.finrank_pos⟩ rfl y
  exact ⟨_, z, hz⟩
noncomputable def brauerInv : galoisBrauerGroup F Ω →+ QZ where
  toFun := brauerInvFun F Ω
  map_zero' := by
    have h := brauerInvFun_brauerInflation F Ω 1 0
    rwa [map_zero, map_zero] at h
  map_add' x₁ x₂ := by
    obtain ⟨m, y, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω x₁
    obtain ⟨n, z, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω x₂
    have hm : (m : ℕ) ∣ ((m * n : ℕ+) : ℕ) := ⟨n, by simp⟩
    have hn : (n : ℕ) ∣ ((m * n : ℕ+) : ℕ) := ⟨m, by simp [mul_comm]⟩
    rw [← brauerInflation_unitsInflationOfLE F Ω (unramifiedLevel_le F Ω hm) y,
      ← brauerInflation_unitsInflationOfLE F Ω (unramifiedLevel_le F Ω hn) z,
      ← LinearMap.map_add]
    simp only [brauerInvFun_brauerInflation]
    exact map_add _ _ _
theorem brauerInv_brauerInflation (n : ℕ+)
    (y : groupCohomology (galUnits F (unramifiedLevel F Ω n)) 2) :
    brauerInv F Ω ((brauerInflation (unramifiedLevel F Ω n)).hom y) = unramifiedLevelInv F Ω n y :=
  brauerInvFun_brauerInflation F Ω n y
theorem unramifiedLevelInv_injective (n : ℕ+) : Function.Injective (unramifiedLevelInv F Ω n) :=
  (unramifiedInv_injective F (unramifiedLevel F Ω n)).comp (h2GalUnitsAddEquiv F _).injective
theorem brauerInv_injective : Function.Injective (brauerInv F Ω) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨n, y, rfl⟩ := exists_brauerInflation_unramifiedLevel F Ω x
  rw [brauerInv_brauerInflation] at hx
  have hy : y = 0 := unramifiedLevelInv_injective F Ω n (hx.trans (map_zero _).symm)
  rw [hy, map_zero]
theorem brauerInv_surjective : Function.Surjective (brauerInv F Ω) := by
  intro a
  obtain ⟨n, hna⟩ : ∃ n : ℕ+, (n : ℕ) • a = 0 := by
    obtain ⟨k, hk, hka⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.1 (isAddTorsion_QZ a)
    exact ⟨⟨k, hk⟩, hka⟩
  have hmem : a ∈ (unramifiedInv F (unramifiedLevel F Ω n)).range := by
    rw [mem_range_unramifiedInv_iff, finrank_unramifiedLevel]
    exact hna
  obtain ⟨w, hw⟩ := hmem
  refine ⟨(brauerInflation (unramifiedLevel F Ω n)).hom ((h2GalUnitsAddEquiv F _).symm w), ?_⟩
  rw [brauerInv_brauerInflation, unramifiedLevelInv_apply, AddEquiv.apply_symm_apply, hw]
theorem brauerInv_bijective : Function.Bijective (brauerInv F Ω) :=
  ⟨brauerInv_injective F Ω, brauerInv_surjective F Ω⟩
noncomputable def brauerInvEquiv : galoisBrauerGroup F Ω ≃+ QZ :=
  AddEquiv.ofBijective (brauerInv F Ω) (brauerInv_bijective F Ω)
end GroundTheory.ProfCoh


