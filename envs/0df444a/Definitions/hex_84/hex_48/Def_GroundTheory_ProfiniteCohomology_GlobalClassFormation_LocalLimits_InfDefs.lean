-- Prove2me | Definitions.hex_84.hex_48.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfDefs
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_InfDefs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T01:01:27.922973+00:00
-- url     : https://prove2.me/theorems/8448a26a-8824-5a8f-873a-3c6caba1042f
-- title:
--   Inf Defs
-- statement:
--   Definitions and structural lemmas for Inf Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LocalLimits/InfDefs.lean

import Mathlib
import Definitions.hex_f7.hex_d2.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalLimits_IsScalarTowerFiniteSubfieldAlgebraicClosure
import Definitions.hex_dd.hex_9e.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Infinite
import Definitions.hex_73.hex_a8.Def_GroundTheory_GlobalFields_IdeleGroups_LocalHerbrandInfinite
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Theorems.hex_4f.hex_da.Thm_GroundTheory_Global_AdeleBaseChange_comap_eq_inv_smul
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_58.hex_b9.Thm_GroundTheory_Global_AdeleBaseChange_infiniteCompletionMap_algebraMap
import Theorems.hex_e4.hex_07.Thm_GroundTheory_Global_IdeleClassLimit_coe_coe_kerEquiv
import Theorems.hex_0a.hex_75.Thm_GroundTheory_Global_IdeleClassLimit_lift_of
import Theorems.hex_13.hex_e3.Thm_GroundTheory_Global_IdeleClassLimit_of_ideleClassMap
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_7b.hex_4e.Thm_GroundTheory_Global_IdeleGroup_coe_smul_sIdeles
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_b1.hex_46.Thm_GroundTheory_Global_decompositionMulEquiv_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_7b.hex_b5.Thm_GroundTheory_Global_infiniteDecompositionMulEquiv_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_0a.hex_50.Thm_GroundTheory_ProfCoh_ClassFormation_invEquiv_apply
import Theorems.hex_16.hex_5c.Thm_GroundTheory_ProfCoh_IdeleLimit_toClassLimit_of
import Theorems.hex_ac.hex_43.Thm_GroundTheory_ProfCoh_IsUnramifiedOutside_map
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_ProfCoh_groupCohomologyPiEquiv_apply
import Theorems.hex_39.hex_7c.Thm_GroundTheory_ProfCoh_idelesCohomologyEquiv_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_51.hex_cd.Thm_GroundTheory_ProfCoh_levelMor_hom_apply
import Theorems.hex_31.hex_9b.Thm_GroundTheory_ProfCoh_localUnitsMor_hom_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f9.hex_80.Thm_GroundTheory_ProfCoh_orbitShapiroIso_hom
import Theorems.hex_12.hex_8b.Thm_GroundTheory_ProfCoh_resResHom_hom_apply
import Theorems.hex_ca.hex_dc.Thm_GroundTheory_ProfCoh_shapiroIso_hom
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.IdeleClassLimit.coe_coe_kerEquiv
attribute [local simp] GroundTheory.Global.IdeleClassLimit.lift_of
attribute [local simp] GroundTheory.Global.IdeleClassLimit.of_ideleClassMap
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_smul_sIdeles
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.decompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.infiniteDecompositionMulEquiv_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.ClassFormation.invEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.IdeleLimit.toClassLimit_of
attribute [local simp] GroundTheory.ProfCoh.QZDual.eval_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.groupCohomologyPiEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.idelesCohomologyEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.levelMor_hom_apply
attribute [local simp] GroundTheory.ProfCoh.localUnitsMor_hom_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.openNormalSubgroupEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.orbitShapiroIso_hom
attribute [local simp] GroundTheory.ProfCoh.resResHom_hom_apply
attribute [local simp] GroundTheory.ProfCoh.shapiroIso_hom
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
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
open CategoryTheory NumberField IntermediateField GroundTheory.Global FiniteSubfield
  NumberField.InfinitePlace.Completion
open scoped TensorProduct Pointwise NumberField.LiesOver
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield} {v : NumberField.InfinitePlace K.1}
  (ι : ℚ̄ →ₐ[K.1] AlgebraicClosure v.Completion)
variable (F : FiniteSubfield) [Fact (K ≤ F)]
def infEmbedLevel : F.1 →ₐ[K.1] AlgebraicClosure v.Completion :=
  ι.comp (IsScalarTower.toAlgHom K.1 F.1 ℚ̄)
@[simp]
theorem infEmbedLevel_apply (x : F.1) : infEmbedLevel ι F x = ι x :=
  rfl
instance (v : NumberField.InfinitePlace K.1) : Finite (v.placesOver F.1) := inferInstance
def infTensorLift :
    GroundTheory.Global.InfinitePlace.PiPlacesOver (L := F.1) v →ₐ[v.Completion]
      AlgebraicClosure v.Completion :=
  (Algebra.TensorProduct.lift (Algebra.ofId _ _) (infEmbedLevel ι F)
    (fun _ _ ↦ Commute.all _ _)).comp
      (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).symm.toAlgHom
theorem infTensorLift_tensorPiEquiv' (t : v.Completion ⊗[K.1] F.1) :
    infTensorLift ι F (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v t) =
      Algebra.TensorProduct.lift (Algebra.ofId _ _) (infEmbedLevel ι F)
        (fun _ _ ↦ Commute.all _ _) t := by
  simp [infTensorLift, -GroundTheory.Global.InfinitePlace.tensorPiEquiv_apply]
theorem infTensorLift_tensorPiEquiv (a : v.Completion) (x : F.1) :
    infTensorLift ι F (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v (a ⊗ₜ x)) =
      algebraMap v.Completion (AlgebraicClosure v.Completion) a * ι x := by
  rw [infTensorLift_tensorPiEquiv', Algebra.TensorProduct.lift_tmul]
  rfl
theorem infTensorLift_algebraMap (x : F.1) :
    infTensorLift ι F (algebraMap F.1 (GroundTheory.Global.InfinitePlace.PiPlacesOver (L := F.1) v) x) =
      ι x := by
  have : algebraMap F.1 (GroundTheory.Global.InfinitePlace.PiPlacesOver (L := F.1) v) x =
      GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v (1 ⊗ₜ x) := by
    funext w
    rw [GroundTheory.Global.InfinitePlace.tensorPiEquiv_apply,
      GroundTheory.Global.InfinitePlace.tensorPiHom_tmul, map_one, one_mul]
    rfl
  rw [this, infTensorLift_tensorPiEquiv, map_one, one_mul]
open Classical in
theorem exists_unique_infTensorLift_single :
    ∃! w : v.placesOver F.1, infTensorLift ι F (Pi.single w 1) = 1 := by
  have := Fintype.ofFinite (v.placesOver F.1)
  exact exists_unique_map_single_one_eq_one (infTensorLift ι F).toRingHom
def infPlaceOfEmbedding : v.placesOver F.1 :=
  (exists_unique_infTensorLift_single ι F).exists.choose
open Classical in
theorem infTensorLift_single_infPlaceOfEmbedding :
    infTensorLift ι F (Pi.single (infPlaceOfEmbedding ι F) 1) = 1 :=
  (exists_unique_infTensorLift_single ι F).exists.choose_spec
open Classical in
theorem eq_infPlaceOfEmbedding_of_infTensorLift {w : v.placesOver F.1}
    (h : infTensorLift ι F (Pi.single w 1) = 1) : w = infPlaceOfEmbedding ι F :=
  (exists_unique_infTensorLift_single ι F).unique h (infTensorLift_single_infPlaceOfEmbedding ι F)
theorem pi_single_algebraMap_eq_infinite {w : v.placesOver F.1} [DecidableEq (v.placesOver F.1)]
    (a : v.Completion) :
    Pi.single w (algebraMap v.Completion (w : NumberField.InfinitePlace F.1).Completion a) =
      algebraMap v.Completion (GroundTheory.Global.InfinitePlace.PiPlacesOver (L := F.1) v) a *
        Pi.single w 1 := by
  funext u
  by_cases hu : u = w
  · subst hu
    simp
  · simp [hu]
open Classical in

def infCompletionEmbedding :
    (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion →ₐ[v.Completion]
      AlgebraicClosure v.Completion where
  toFun x := infTensorLift ι F (Pi.single (infPlaceOfEmbedding ι F) x)
  map_one' := infTensorLift_single_infPlaceOfEmbedding ι F
  map_mul' x y := by rw [Pi.single_mul, map_mul]
  map_zero' := by rw [Pi.single_zero, map_zero]
  map_add' x y := by
    rw [Pi.single_add]
    exact (infTensorLift ι F).toRingHom.map_add _ _
  commutes' a := by
    rw [pi_single_algebraMap_eq_infinite, map_mul, AlgHom.commutes,
      infTensorLift_single_infPlaceOfEmbedding, mul_one]
theorem infTensorLift_eq (y : GroundTheory.Global.InfinitePlace.PiPlacesOver (L := F.1) v) :
    infTensorLift ι F y = infCompletionEmbedding ι F (y (infPlaceOfEmbedding ι F)) := by
  classical
  have := Fintype.ofFinite (v.placesOver F.1)
  exact map_eq_map_single_of_map_single_one (φ := (infTensorLift ι F).toRingHom)
    (infTensorLift_single_infPlaceOfEmbedding ι F) y
@[simp]
theorem infCompletionEmbedding_algebraMap (x : F.1) :
    infCompletionEmbedding ι F
      (algebraMap F.1 (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion x) =
      ι x := by
  rw [← infTensorLift_algebraMap ι F x, infTensorLift_eq]
  rfl
theorem algHom_ext_infCompletion {B : Type*} [Semiring B] [Algebra K.1 B]
    [Algebra v.Completion B] [IsScalarTower K.1 v.Completion B] {w : v.placesOver F.1}
    {f g : (w : NumberField.InfinitePlace F.1).Completion →ₐ[v.Completion] B}
    (h : ∀ x : F.1, f (algebraMap F.1 _ x) = g (algebraMap F.1 _ x)) : f = g := by
  have key : (f.comp (Pi.evalAlgHom _ _ w)).comp
        (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).toAlgHom =
      (g.comp (Pi.evalAlgHom _ _ w)).comp
        (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).toAlgHom := by
    apply Algebra.TensorProduct.ext'
    intro a x
    change f ((GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v (a ⊗ₜ x)) w) =
      g ((GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v (a ⊗ₜ x)) w)
    rw [GroundTheory.Global.InfinitePlace.tensorPiEquiv_apply,
      GroundTheory.Global.InfinitePlace.tensorPiHom_tmul, map_mul, map_mul]
    congr 1
    · rw [AlgHom.commutes, AlgHom.commutes]
    · exact h x
  ext y
  classical
  obtain ⟨t, ht⟩ := (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).surjective
    (Pi.single w y)
  have := DFunLike.congr_fun key t
  simp only [AlgHom.comp_apply, Pi.evalAlgHom_apply] at this
  rw [show (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).toAlgHom t =
    GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v t from rfl, ht,
    Pi.single_eq_same] at this
  exact this
theorem eq_infPlaceOfEmbedding {w : v.placesOver F.1}
    (j : (w : NumberField.InfinitePlace F.1).Completion →ₐ[v.Completion]
      AlgebraicClosure v.Completion)
    (hj : ∀ x : F.1, j (algebraMap F.1 _ x) = ι x) : w = infPlaceOfEmbedding ι F := by
  classical
  have key : infTensorLift ι F = j.comp (Pi.evalAlgHom _ _ w) := by
    have : (infTensorLift ι F).comp
          (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).toAlgHom =
        (j.comp (Pi.evalAlgHom _ _ w)).comp
          (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).toAlgHom := by
      apply Algebra.TensorProduct.ext'
      intro a x
      change infTensorLift ι F (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v (a ⊗ₜ x)) =
        j ((GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v (a ⊗ₜ x)) w)
      rw [infTensorLift_tensorPiEquiv, GroundTheory.Global.InfinitePlace.tensorPiEquiv_apply,
        GroundTheory.Global.InfinitePlace.tensorPiHom_tmul, map_mul, ← hj x]
      congr 1
      exact (j.commutes a).symm
    ext y
    obtain ⟨t, rfl⟩ := (GroundTheory.Global.InfinitePlace.tensorPiEquiv (L := F.1) v).surjective y
    exact DFunLike.congr_fun this t
  apply eq_infPlaceOfEmbedding_of_infTensorLift
  refine (DFunLike.congr_fun key _).trans ?_
  rw [AlgHom.comp_apply, Pi.evalAlgHom_apply, Pi.single_eq_same, map_one]
section Decomposition
theorem infiniteCompletionMap_algebraMap_completion (τ : F.1 ≃ₐ[K.1] F.1)
    (w' : NumberField.InfinitePlace F.1) [w'.LiesOver v]
    [(w'.comap ((τ : F.1 ≃+* F.1) : F.1 →+* F.1)).LiesOver v] (c : v.Completion) :
    AdeleBaseChange.infiniteCompletionMap (τ : F.1 ≃+* F.1) w'
      (algebraMap v.Completion (w'.comap ((τ : F.1 ≃+* F.1) : F.1 →+* F.1)).Completion c) =
      algebraMap v.Completion w'.Completion c := by
  have h := (denseRange_coe v).equalizer
    ((continuous_infiniteCompletionMap _ w').comp (continuous_algebraMap v.Completion
      (w'.comap ((τ : F.1 ≃+* F.1) : F.1 →+* F.1)).Completion))
    (continuous_algebraMap v.Completion w'.Completion) (funext fun a ↦ ?_)
  · exact congrFun h c
  · simp only [Function.comp_apply]
    change AdeleBaseChange.infiniteCompletionMap (τ : F.1 ≃+* F.1) w'
      (algebraMap v.Completion _ (algebraMap K.1 v.Completion (WithAbs.ofAbs a))) =
      algebraMap v.Completion w'.Completion (algebraMap K.1 v.Completion (WithAbs.ofAbs a))
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply K.1 F.1, AdeleBaseChange.infiniteCompletionMap_algebraMap,
      AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]
variable [F.1.fixingSubgroup.Normal]
theorem decompHom_smul_infPlaceOfEmbedding (σ : Gal(AlgebraicClosure v.Completion/v.Completion)) :
    decompHom v.Completion (infEmbedLevel ι F) σ • (infPlaceOfEmbedding ι F :
      NumberField.InfinitePlace F.1) = infPlaceOfEmbedding ι F := by
  set τ := decompHom v.Completion (infEmbedLevel ι F) σ
  set w₀ := infPlaceOfEmbedding ι F
  have hcomap : (w₀ : NumberField.InfinitePlace F.1).comap ((τ : F.1 ≃+* F.1) : F.1 →+* F.1) =
      τ⁻¹ • (w₀ : NumberField.InfinitePlace F.1) :=
    AdeleBaseChange.comap_eq_inv_smul τ w₀
  have hu : ((w₀ : NumberField.InfinitePlace F.1).comap
      ((τ : F.1 ≃+* F.1) : F.1 →+* F.1)).LiesOver v := by
    rw [GroundTheory.Global.InfinitePlace.liesOver_iff_comap_eq, hcomap,
      GroundTheory.Global.InfinitePlace.comap_smul_algebraMap,
      ← GroundTheory.Global.InfinitePlace.liesOver_iff_comap_eq]
    exact w₀.2
  let u : v.placesOver F.1 := ⟨_, hu⟩
  let j : (u : NumberField.InfinitePlace F.1).Completion →ₐ[v.Completion]
      AlgebraicClosure v.Completion :=
    σ.symm.toAlgHom.comp ((infCompletionEmbedding ι F).comp
      { AdeleBaseChange.infiniteCompletionMap (τ : F.1 ≃+* F.1) w₀ with
        commutes' := infiniteCompletionMap_algebraMap_completion F τ w₀ })
  have hj : ∀ x : F.1, j (algebraMap F.1 _ x) = ι x := by
    intro x
    change σ.symm (infCompletionEmbedding ι F (AdeleBaseChange.infiniteCompletionMap
      (τ : F.1 ≃+* F.1) w₀ (algebraMap F.1 _ x))) = ι x
    rw [AdeleBaseChange.infiniteCompletionMap_algebraMap, infCompletionEmbedding_algebraMap]
    have h := decompHom_apply (Kv := v.Completion) (infEmbedLevel ι F) σ x
    rw [infEmbedLevel_apply, infEmbedLevel_apply] at h
    rw [AlgEquiv.coe_ringEquiv, h, AlgEquiv.symm_apply_apply]
  have h := congrArg Subtype.val (eq_infPlaceOfEmbedding ι F j hj)
  change (w₀ : NumberField.InfinitePlace F.1).comap ((τ : F.1 ≃+* F.1) : F.1 →+* F.1) =
    (w₀ : NumberField.InfinitePlace F.1) at h
  rw [hcomap] at h
  calc τ • (w₀ : NumberField.InfinitePlace F.1) = τ • (τ⁻¹ • (w₀ : NumberField.InfinitePlace F.1)) := by
        rw [h]
    _ = w₀ := smul_inv_smul τ _
def infLocalDecompHom :
    Gal(AlgebraicClosure v.Completion/v.Completion) →*
      MulAction.stabilizer Gal(F.1/K.1) (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1) :=
  (decompHom v.Completion (infEmbedLevel ι F)).codRestrict _ fun σ ↦
    MulAction.mem_stabilizer_iff.2 (decompHom_smul_infPlaceOfEmbedding ι F σ)
theorem ι_infLocalDecompHom_apply (σ : Gal(AlgebraicClosure v.Completion/v.Completion)) (x : F.1) :
    ι ((infLocalDecompHom ι F σ : Gal(F.1/K.1)) x : F.1) = σ (ι x) :=
  decompHom_apply (Kv := v.Completion) (infEmbedLevel ι F) σ x
theorem continuous_infLocalDecompHom : Continuous (infLocalDecompHom ι F) :=
  (continuous_decompHom (infEmbedLevel ι F)).subtype_mk _
theorem infCompletionEmbedding_smul (σ : Gal(AlgebraicClosure v.Completion/v.Completion))
    (y : (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion) :
    infCompletionEmbedding ι F (infLocalDecompHom ι F σ • y) = σ (infCompletionEmbedding ι F y) := by
  have : (infCompletionEmbedding ι F).comp (infiniteDecompositionAlgEquiv v
      (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1) (infLocalDecompHom ι F σ)).toAlgHom =
      σ.toAlgHom.comp (infCompletionEmbedding ι F) := by
    apply algHom_ext_infCompletion
    intro x
    change infCompletionEmbedding ι F (infLocalDecompHom ι F σ • algebraMap F.1 _ x) =
      σ (infCompletionEmbedding ι F (algebraMap F.1 _ x))
    have e : infLocalDecompHom ι F σ • algebraMap F.1
        (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion x =
        algebraMap F.1 (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion
          ((infLocalDecompHom ι F σ : Gal(F.1/K.1)) x) :=
      infiniteDecomposition_smul_coe (infLocalDecompHom ι F σ) (WithAbs.toAbs _ x)
    rw [e, infCompletionEmbedding_algebraMap, infCompletionEmbedding_algebraMap,
      ι_infLocalDecompHom_apply]
  exact DFunLike.congr_fun this y
def infLocalUnitsMor :
    Rep.res (infLocalDecompHom ι F) (Rep.ofMulDistribMulAction
      (MulAction.stabilizer Gal(F.1/K.1) (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1))
      ((infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion)ˣ) ⟶
      galUnitsZ v.Completion (AlgebraicClosure v.Completion) :=
  Rep.ofHom ⟨(MonoidHom.toAdditive
      (Units.map (infCompletionEmbedding ι F).toRingHom.toMonoidHom)).toIntLinearMap,
    fun σ ↦ LinearMap.ext fun x ↦
      congrArg Additive.ofMul (Units.ext (infCompletionEmbedding_smul ι F σ
        ((Additive.toMul x : ((infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion)ˣ) :
          (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion)))⟩
def infLocalInfl (n : ℕ) :
    cohomology (Rep.ofMulDistribMulAction
      (MulAction.stabilizer Gal(F.1/K.1) (infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1))
      ((infPlaceOfEmbedding ι F : NumberField.InfinitePlace F.1).Completion)ˣ) n ⟶
      cohomology (galUnitsZ v.Completion (AlgebraicClosure v.Completion)) n :=
  cohomologyMapAlong (infLocalDecompHom ι F) (continuous_infLocalDecompHom ι F)
    (infLocalUnitsMor ι F) n
end Decomposition
end
end GroundTheory.ProfCoh


