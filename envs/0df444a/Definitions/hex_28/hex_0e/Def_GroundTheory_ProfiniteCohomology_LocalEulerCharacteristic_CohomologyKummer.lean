-- Prove2me | Definitions.hex_28.hex_0e.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyKummer
-- name    : GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyKummer
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:53:03.460676+00:00
-- url     : https://prove2.me/theorems/280e4127-274d-5242-a234-f01a075c1b75
-- title:
--   Cohomology Kummer
-- statement:
--   Definitions and structural lemmas for Cohomology Kummer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalEulerCharacteristic/CohomologyKummer.lean

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Definitions.hex_ca.hex_9b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveDefs
import Theorems.hex_99.hex_70.Thm_GroundTheory_Brauer_BrauerGroup_baseChange_mk
import Theorems.hex_2c.hex_10.Thm_GroundTheory_Brauer_CrossedProduct_basis_apply
import Theorems.hex_29.hex_77.Thm_GroundTheory_Brauer_CrossedProduct_toMatrix_incl
import Theorems.hex_1b.hex_d4.Thm_GroundTheory_Brauer_CrossedProduct_toMatrix_u
import Theorems.hex_b6.hex_bc.Thm_GroundTheory_Brauer_H2mul_coe_relBrauerEquiv
import Theorems.hex_f8.hex_e4.Thm_GroundTheory_Brauer_H2mul_coe_toRelBrauer
import Theorems.hex_e8.hex_31.Thm_GroundTheory_Brauer_H2mul_mulEquivH2_mk
import Theorems.hex_55.hex_65.Thm_GroundTheory_Brauer_H2mul_toBrauerHom_apply
import Theorems.hex_ff.hex_04.Thm_GroundTheory_Brauer_H2mul_toBrauer_mk
import Theorems.hex_e6.hex_46.Thm_GroundTheory_Brauer_SkolemNoether_Twist_of_val
import Theorems.hex_f4.hex_b8.Thm_GroundTheory_Brauer_SkolemNoether_Twist_val_of
import Theorems.hex_da.hex_84.Thm_GroundTheory_Brauer_baseChangeTensor_tmul
import Theorems.hex_80.hex_f2.Thm_GroundTheory_Brauer_degree_baseChangeCSA
import Theorems.hex_4f.hex_ed.Thm_GroundTheory_Brauer_degree_matrixCSA
import Theorems.hex_ed.hex_42.Thm_GroundTheory_Brauer_degree_tensorCSA
import Theorems.hex_b9.hex_1b.Thm_GroundTheory_Brauer_galUnitsRestrictScalars_hom_apply
import Theorems.hex_53.hex_1f.Thm_GroundTheory_Brauer_tensorCSA_carrier
import Theorems.hex_88.hex_e2.Thm_GroundTheory_Brauer_tensorCentralizerAlgEquiv_tmul
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_40.hex_4f.Thm_GroundTheory_LocalField_ramificationQuotientToUnits_mk
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_59.hex_52.Thm_GroundTheory_ProfCoh_H1Iso_hom
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_82.hex_33.Thm_GroundTheory_ProfCoh_brauerInvEquiv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_72.hex_78.Thm_GroundTheory_ProfCoh_coe_galTowerKerEquiv_apply
import Theorems.hex_e5.hex_f0.Thm_GroundTheory_ProfCoh_coe_invariantsConj_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_8e.hex_a0.Thm_GroundTheory_ProfCoh_coe_torsNRep_apply
import Theorems.hex_a7.hex_27.Thm_GroundTheory_ProfCoh_coe_unitsOfLE_hom_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_19.hex_ca.Thm_GroundTheory_ProfCoh_evalCharacterEquiv_apply
import Theorems.hex_e3.hex_36.Thm_GroundTheory_ProfCoh_galUnitsResScalars_hom_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_85.hex_e2.Thm_GroundTheory_ProfCoh_kummerSequenceResRes_shortExact
import Theorems.hex_3d.hex_27.Thm_GroundTheory_ProfCoh_locallyConstantHomQZEquiv_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_ad.hex_3b.Thm_GroundTheory_ProfCoh_modNRep_mk
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_a5.hex_0f.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_one_galUnits_subgroupOf
import Theorems.hex_1d.hex_b9.Thm_GroundTheory_ProfCoh_unitsInflationCochains_f_hom_apply
import Theorems.hex_30.hex_1e.Thm_GroundTheory_ProfCoh_unitsResHom_hom_apply
import Theorems.hex_b3.hex_24.Thm_GroundTheory_ProfCoh_unitsRestrictHom_hom_apply
import Theorems.hex_67.hex_3b.Thm_GroundTheory_ProfCoh_unitsTowerHom_hom_apply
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
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Brauer.BrauerGroup.baseChange_mk
attribute [local simp] GroundTheory.Brauer.CrossedProduct.basis_apply
attribute [local simp] GroundTheory.Brauer.CrossedProduct.toMatrix_incl
attribute [local simp] GroundTheory.Brauer.CrossedProduct.toMatrix_u
attribute [local simp] GroundTheory.Brauer.H2mul.coe_relBrauerEquiv
attribute [local simp] GroundTheory.Brauer.H2mul.coe_toRelBrauer
attribute [local simp] GroundTheory.Brauer.H2mul.mulEquivH2_mk
attribute [local simp] GroundTheory.Brauer.H2mul.toBrauerHom_apply
attribute [local simp] GroundTheory.Brauer.H2mul.toBrauer_mk
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.of_val
attribute [local simp] GroundTheory.Brauer.SkolemNoether.Twist.val_of
attribute [local simp] GroundTheory.Brauer.baseChangeTensor_tmul
attribute [local simp] GroundTheory.Brauer.degree_baseChangeCSA
attribute [local simp] GroundTheory.Brauer.degree_matrixCSA
attribute [local simp] GroundTheory.Brauer.degree_tensorCSA
attribute [local simp] GroundTheory.Brauer.galUnitsRestrictScalars_hom_apply
attribute [local simp] GroundTheory.Brauer.tensorCSA_carrier
attribute [local simp] GroundTheory.Brauer.tensorCentralizerAlgEquiv_tmul
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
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
attribute [local simp] GroundTheory.ProfCoh.brauerInvEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galTowerKerEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.coe_invariantsConj_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_torsNRep_apply
attribute [local simp] GroundTheory.ProfCoh.coe_unitsOfLE_hom_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.evalCharacterEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.galUnitsResScalars_hom_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] GroundTheory.ProfCoh.locallyConstantHomQZEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.modNRep_mk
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
open CategoryTheory IntermediateField
section FixedField
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U)
  [hN : ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).Normal]
include h hN in

theorem inv_mul_mul_mem_of_subgroupOf_normal (g : (U : Subgroup Gal(Ksep/K))) {v : Gal(Ksep/K)}
    (hv : v ∈ (V : Subgroup Gal(Ksep/K))) :
    (g : Gal(Ksep/K))⁻¹ * v * g ∈ (V : Subgroup Gal(Ksep/K)) := by
  have := hN.conj_mem ⟨v, h hv⟩ (Subgroup.mem_subgroupOf.2 hv) g⁻¹
  rw [Subgroup.mem_subgroupOf] at this
  simpa using this
include h hN in

theorem apply_mem_fixedField (g : (U : Subgroup Gal(Ksep/K))) {x : Ksep}
    (hx : x ∈ fixedField (V : Subgroup Gal(Ksep/K))) :
    (g : Gal(Ksep/K)) x ∈ fixedField (V : Subgroup Gal(Ksep/K)) := by
  rw [mem_fixedField_iff] at hx ⊢
  intro v hv
  have e := hx _ (inv_mul_mul_mem_of_subgroupOf_normal h g hv)
  rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, AlgEquiv.aut_inv] at e
  calc v ((g : Gal(Ksep/K)) x) = (g : Gal(Ksep/K)) ((g : Gal(Ksep/K)).symm (v ((g : Gal(Ksep/K)) x))) :=
        ((g : Gal(Ksep/K)).apply_symm_apply _).symm
    _ = (g : Gal(Ksep/K)) x := by rw [e]
def fixedFieldConj (g : (U : Subgroup Gal(Ksep/K))) :
    fixedField (V : Subgroup Gal(Ksep/K)) ≃ₐ[K] fixedField (V : Subgroup Gal(Ksep/K)) where
  toFun x := ⟨(g : Gal(Ksep/K)) (x : Ksep), apply_mem_fixedField h g x.2⟩
  invFun x := ⟨((g⁻¹ : (U : Subgroup Gal(Ksep/K))) : Gal(Ksep/K)) (x : Ksep), apply_mem_fixedField h g⁻¹ x.2⟩
  left_inv x := Subtype.ext (by
    change ((g⁻¹ : (U : Subgroup Gal(Ksep/K))) : Gal(Ksep/K)) ((g : Gal(Ksep/K)) (x : Ksep)) = x
    rw [Subgroup.coe_inv, ← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply])
  right_inv x := Subtype.ext (by
    change (g : Gal(Ksep/K)) (((g⁻¹ : (U : Subgroup Gal(Ksep/K))) : Gal(Ksep/K)) (x : Ksep)) = x
    rw [Subgroup.coe_inv, ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply])
  map_mul' x y := Subtype.ext (map_mul (g : Gal(Ksep/K)) (x : Ksep) y)
  map_add' x y := Subtype.ext (map_add (g : Gal(Ksep/K)) (x : Ksep) y)
  commutes' c := Subtype.ext ((g : Gal(Ksep/K)).commutes c)
@[simp]
theorem coe_fixedFieldConj_apply (g : (U : Subgroup Gal(Ksep/K))) (x : fixedField (V : Subgroup Gal(Ksep/K))) :
    ((fixedFieldConj h g x : fixedField (V : Subgroup Gal(Ksep/K))) : Ksep) = (g : Gal(Ksep/K)) (x : Ksep) :=
  rfl
def fixedFieldConjHom :
    (U : Subgroup Gal(Ksep/K)) →* (fixedField (V : Subgroup Gal(Ksep/K)) ≃ₐ[K] fixedField (V : Subgroup Gal(Ksep/K))) where
  toFun := fixedFieldConj h
  map_one' := AlgEquiv.ext fun _ => Subtype.ext rfl
  map_mul' _ _ := AlgEquiv.ext fun _ => Subtype.ext rfl
@[simp]
theorem fixedFieldConjHom_apply (g : (U : Subgroup Gal(Ksep/K))) :
    fixedFieldConjHom h g = fixedFieldConj h g :=
  rfl
end FixedField
section Invariants
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U)
def unitOfMemFixedField (a : Ksepˣ) (ha : (a : Ksep) ∈ fixedField (V : Subgroup Gal(Ksep/K))) :
    (fixedField (V : Subgroup Gal(Ksep/K)))ˣ :=
  Units.mk0 ⟨a, ha⟩ fun h0 => a.ne_zero (congrArg Subtype.val h0)
@[simp]
theorem coe_unitOfMemFixedField (a : Ksepˣ) (ha : (a : Ksep) ∈ fixedField (V : Subgroup Gal(Ksep/K))) :
    (((unitOfMemFixedField a ha : (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
      fixedField (V : Subgroup Gal(Ksep/K))) : Ksep) = a :=
  rfl
include h in

theorem mem_fixedField_of_forall_subgroupOf {x : Ksep}
    (hx : ∀ n : ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))),
      ((n : (U : Subgroup Gal(Ksep/K))) : Gal(Ksep/K)) x = x) :
    x ∈ fixedField (V : Subgroup Gal(Ksep/K)) :=
  (mem_fixedField_iff _ _).2 fun v hv => hx ⟨⟨v, h hv⟩, Subgroup.mem_subgroupOf.2 hv⟩
theorem subgroupOf_apply_of_mem_fixedField {x : Ksep} (hx : x ∈ fixedField (V : Subgroup Gal(Ksep/K)))
    (n : ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K)))) :
    ((n : (U : Subgroup Gal(Ksep/K))) : Gal(Ksep/K)) x = x :=
  (mem_fixedField_iff _ _).1 hx _ (Subgroup.mem_subgroupOf.1 n.2)
noncomputable def unitsInvariantsOpenEquiv :
    Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ ≃+
      (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep))).ρ.invariants where
  toFun u := ⟨Additive.ofMul (Units.map (algebraMap (fixedField (V : Subgroup Gal(Ksep/K))) Ksep : _ →* Ksep)
      u.toMul), fun n => congrArg Additive.ofMul (Units.ext
        (subgroupOf_apply_of_mem_fixedField ((u.toMul : fixedField (V : Subgroup Gal(Ksep/K)))).2 n))⟩
  invFun v := Additive.ofMul (unitOfMemFixedField (Additive.toMul (v : Additive Ksepˣ))
    (mem_fixedField_of_forall_subgroupOf h fun n => congrArg (fun w : Additive Ksepˣ => ((w.toMul : Ksepˣ) : Ksep))
      (v.2 n)))
  left_inv _ := Additive.toMul.injective (Units.ext (Subtype.ext rfl))
  right_inv _ := Subtype.ext (Additive.toMul.injective (Units.ext rfl))
  map_add' _ _ := Subtype.ext (Additive.toMul.injective (Units.ext rfl))
@[simp]
theorem coe_unitsInvariantsOpenEquiv_apply (u : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
    (((Additive.toMul ((unitsInvariantsOpenEquiv h u : _) : Additive Ksepˣ)) : Ksepˣ) : Ksep) =
      ((u.toMul : (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) : Ksep) :=
  rfl
noncomputable def rootsInvariantsOpenEquiv (l : ℕ) :
    (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))).ρ.invariants ≃+
      TorsN (Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) l where
  toFun ζ := ⟨Additive.ofMul (unitOfMemFixedField ((Additive.toMul (ζ : Additive (rootsOfUnity l Ksep)) :
        rootsOfUnity l Ksep) : Ksepˣ)
      (mem_fixedField_of_forall_subgroupOf h fun n => congrArg
        (fun w : Additive (rootsOfUnity l Ksep) => (((w.toMul : rootsOfUnity l Ksep) : Ksepˣ) : Ksep)) (ζ.2 n))),
    (mem_ker_lsmul_iff l _).2 (Additive.toMul.injective (Units.ext (Subtype.ext (by
      change ((((Additive.toMul (ζ : Additive (rootsOfUnity l Ksep)) : rootsOfUnity l Ksep) : Ksepˣ) ^ l :
        Ksepˣ) : Ksep) = 1
      exact (congrArg Units.val ((mem_rootsOfUnity l _).1
        (Additive.toMul (ζ : Additive (rootsOfUnity l Ksep))).2)).trans Units.val_one))))⟩
  invFun x := ⟨Additive.ofMul ⟨Units.map (algebraMap (fixedField (V : Subgroup Gal(Ksep/K))) Ksep : _ →* Ksep)
        ((x : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ).toMul),
      (mem_rootsOfUnity l _).2 (by
        have hx : l • (x : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) = 0 :=
          (mem_ker_lsmul_iff l _).1 x.2
        rw [← map_pow]
        have : ((x : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ).toMul) ^ l = 1 :=
          congrArg Additive.toMul hx
        rw [this, map_one])⟩,
    fun n => congrArg Additive.ofMul (Subtype.ext (Units.ext
      (subgroupOf_apply_of_mem_fixedField
        (((x : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ).toMul : fixedField (V : Subgroup Gal(Ksep/K)))).2 n)))⟩
  left_inv ζ := Subtype.ext (Additive.toMul.injective (Subtype.ext (Units.ext rfl)))
  right_inv x := Subtype.ext (Additive.toMul.injective (Units.ext (Subtype.ext rfl)))
  map_add' a b := Subtype.ext (Additive.toMul.injective (Units.ext (Subtype.ext rfl)))
@[simp]
theorem coe_rootsInvariantsOpenEquiv_apply (l : ℕ)
    (ζ : (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))).ρ.invariants) :
    ((((rootsInvariantsOpenEquiv h l ζ : TorsN _ l) : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ).toMul :
      fixedField (V : Subgroup Gal(Ksep/K))) : Ksep) =
      (((Additive.toMul (ζ : Additive (rootsOfUnity l Ksep)) : rootsOfUnity l Ksep) : Ksepˣ) : Ksep) :=
  rfl
end Invariants
section Equivariance
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U)
noncomputable def cohomologyZeroRootsEquiv (l : ℕ) :
    cohomology (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))) 0 ≃+
      TorsN (Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) l :=
  (H0Iso _).toLinearEquiv.toAddEquiv.trans (rootsInvariantsOpenEquiv h l)
variable [((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).Normal]
end Equivariance
section Kummer
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U) {l : ℕ} (hl : (l : K) ≠ 0)
noncomputable def kummerOpenHom :
    Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ →+
      cohomology (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))) 1 :=
  ((δ (kummerSequenceResRes_shortExact hl (U : Subgroup Gal(Ksep/K))
      ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K)))) 0 1 rfl).hom.toAddMonoidHom.comp
    (H0Iso (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
      (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)))).inv.hom.toAddMonoidHom).comp
    (unitsInvariantsOpenEquiv h).toAddMonoidHom
theorem kummerOpenHom_apply (u : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
    kummerOpenHom h hl u = (δ (kummerSequenceResRes_shortExact hl (U : Subgroup Gal(Ksep/K))
      ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K)))) 0 1 rfl).hom
      ((H0Iso (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep)))).inv.hom
        (unitsInvariantsOpenEquiv h u)) :=
  rfl
include hl in

theorem kummerOpenHom_surjective : Function.Surjective (kummerOpenHom (l := l) h hl) := by
  intro x
  obtain ⟨v, hv⟩ := exists_δ_H0Iso_inv_eq (kummerSequenceResRes_shortExact hl (U : Subgroup Gal(Ksep/K))
    ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))))
    (subsingleton_cohomology_one_galUnits_subgroupOf h) x
  obtain ⟨u, rfl⟩ := (unitsInvariantsOpenEquiv h).surjective v
  exact ⟨u, hv⟩
include hl in

theorem kummerOpenHom_eq_zero_iff (u : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
    kummerOpenHom h hl u = 0 ↔ ∃ w, l • w = u := by
  rw [kummerOpenHom_apply]
  refine (δ_H0Iso_inv_eq_zero_iff (kummerSequenceResRes_shortExact hl (U : Subgroup Gal(Ksep/K))
    ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K)))) _).trans ⟨?_, ?_⟩
  · rintro ⟨w, hw⟩
    obtain ⟨w, rfl⟩ := (unitsInvariantsOpenEquiv h).surjective w
    refine ⟨w, (unitsInvariantsOpenEquiv h).injective ?_⟩
    rw [← hw, map_nsmul]
    apply Subtype.ext
    exact (nsmul_id_hom_apply (galUnits.{0} K Ksep) l _).symm
  · rintro ⟨w, rfl⟩
    refine ⟨unitsInvariantsOpenEquiv h w, ?_⟩
    rw [map_nsmul]
    apply Subtype.ext
    exact nsmul_id_hom_apply (galUnits.{0} K Ksep) l _
include hl in
theorem range_lsmul_eq_ker_kummerOpenHom :
    LinearMap.range (LinearMap.lsmul ℤ (Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) (l : ℤ)) =
      LinearMap.ker (kummerOpenHom (l := l) h hl).toIntLinearMap := by
  ext u
  rw [LinearMap.mem_range, LinearMap.mem_ker, AddMonoidHom.coe_toIntLinearMap,
    kummerOpenHom_eq_zero_iff]
  simp only [LinearMap.lsmul_apply, natCast_zsmul]
noncomputable def kummerOpenModNHom :
    ModN (Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) l →ₗ[ℤ]
      cohomology (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))) 1 :=
  (LinearMap.range (LinearMap.lsmul ℤ (Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) (l : ℤ))).liftQ
    (kummerOpenHom h hl).toIntLinearMap (range_lsmul_eq_ker_kummerOpenHom h hl).le
include hl in
theorem kummerOpenModNHom_bijective : Function.Bijective (kummerOpenModNHom (l := l) h hl) := by
  constructor
  · rw [← LinearMap.ker_eq_bot, kummerOpenModNHom, Submodule.ker_liftQ_eq_bot']
    exact range_lsmul_eq_ker_kummerOpenHom h hl
  · intro x
    obtain ⟨u, rfl⟩ := kummerOpenHom_surjective h hl x
    exact ⟨Submodule.Quotient.mk u, rfl⟩
noncomputable def cohomologyOneRootsEquiv :
    cohomology (Rep.res ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).subtype
        (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galRootsOfUnity.{0} K Ksep l))) 1 ≃+
      ModN (Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) l :=
  (AddEquiv.ofBijective (kummerOpenModNHom h hl).toAddMonoidHom (kummerOpenModNHom_bijective h hl)).symm
variable [((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).Normal]
end Kummer
end GroundTheory.ProfCoh


