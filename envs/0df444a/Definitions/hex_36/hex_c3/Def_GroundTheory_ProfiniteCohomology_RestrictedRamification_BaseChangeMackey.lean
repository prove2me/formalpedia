-- Prove2me | Definitions.hex_36.hex_c3.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
-- name    : GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeMackey
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T13:39:02.056424+00:00
-- url     : https://prove2.me/theorems/36c3a103-4e4e-5f64-88d9-44376eb82d6f
-- title:
--   Base Change Mackey
-- statement:
--   Definitions and structural lemmas for Base Change Mackey, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RestrictedRamification/BaseChangeMackey.lean

import Mathlib
import Definitions.hex_53.hex_a7.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangeDefs
import Definitions.hex_5b.hex_10.Def_GroundTheory_ProfiniteCohomology_RestrictedRamification_BaseChangePlaces
import Definitions.hex_09.hex_97.Def_GroundTheory_ProfiniteCohomology_MackeyFormula_CompactSupport
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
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
import Theorems.hex_6d.hex_43.Thm_GroundTheory_ProfCoh_QZDual_eval_apply
import Theorems.hex_10.hex_59.Thm_GroundTheory_ProfCoh_apply_completionEmbeddingOfAlgHom_of_forall
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_fc.hex_92.Thm_GroundTheory_ProfCoh_coe_mackeyOpenSubgroup
import Theorems.hex_aa.hex_a9.Thm_GroundTheory_ProfCoh_coe_openNormalSubgroupEquiv_symm_apply
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8c.hex_6f.Thm_GroundTheory_ProfCoh_completionEmbeddingOfAlgHom_algebraMap
import Theorems.hex_22.hex_a5.Thm_GroundTheory_ProfCoh_continuous_decompHomS
import Theorems.hex_24.hex_7b.Thm_GroundTheory_ProfCoh_exists_algEquiv_of_placeOfAlgHom_eq
import Theorems.hex_7a.hex_58.Thm_GroundTheory_ProfCoh_exists_eq_comp_of_normal
import Theorems.hex_dc.hex_7c.Thm_GroundTheory_ProfCoh_exists_placeOfAlgHom_eq
import Theorems.hex_4c.hex_3d.Thm_GroundTheory_ProfCoh_groupCohomologyPiEquiv_apply
import Theorems.hex_39.hex_7c.Thm_GroundTheory_ProfCoh_idelesCohomologyEquiv_apply
import Theorems.hex_f4.hex_99.Thm_GroundTheory_ProfCoh_intMulRes_hom_apply
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_51.hex_cd.Thm_GroundTheory_ProfCoh_levelMor_hom_apply
import Theorems.hex_31.hex_9b.Thm_GroundTheory_ProfCoh_localUnitsMor_hom_apply
import Theorems.hex_a2.hex_ba.Thm_GroundTheory_ProfCoh_mackeyProj_hom_apply
import Theorems.hex_13.hex_e1.Thm_GroundTheory_ProfCoh_mem_gsOpenSubgroup_iff
import Theorems.hex_09.hex_57.Thm_GroundTheory_ProfCoh_mem_mackeySubgroup
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_c4.hex_e0.Thm_GroundTheory_ProfCoh_openNormalSubgroupEquiv_apply
import Theorems.hex_f9.hex_80.Thm_GroundTheory_ProfCoh_orbitShapiroIso_hom
import Theorems.hex_be.hex_00.Thm_GroundTheory_ProfCoh_placeOfAlgHom_comp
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
attribute [local simp] GroundTheory.ProfCoh.coe_mackeyOpenSubgroup
attribute [local simp] GroundTheory.ProfCoh.coe_openNormalSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.completionEmbeddingOfAlgHom_algebraMap
attribute [local simp] GroundTheory.ProfCoh.groupCohomologyPiEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.idelesCohomologyEquiv_apply
attribute [local simp] GroundTheory.ProfCoh.intMulRes_hom_apply
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.levelMor_hom_apply
attribute [local simp] GroundTheory.ProfCoh.localUnitsMor_hom_apply
attribute [local simp] GroundTheory.ProfCoh.mackeyProj_hom_apply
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
open IsDedekindDomain NumberField GroundTheory.Global GroundTheory.Global.SemiLocal
universe u
noncomputable section
section Family
variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω] [IsGalois F Ω]
  (S : Set (HeightOneSpectrum (𝓞 F)))
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))
def gsFinFamily (v : S) :
    Gal(AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) /
      (v : HeightOneSpectrum (𝓞 F)).adicCompletion F) →ₜ* galUnramifiedOutside F Ω S :=
  ⟨decompHomS ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) S (ιs v),
    continuous_decompHomS (Kv := (v : HeightOneSpectrum (𝓞 F)).adicCompletion F) S (ιs v)⟩
theorem gsFinFamily_apply (v : S)
    (σ : Gal(AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) /
      (v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) (y : maxUnramifiedOutside F Ω S) :
    ιs v ((gsFinFamily S ιs v σ y : maxUnramifiedOutside F Ω S) : Ω) = σ (ιs v y) :=
  decompHom_apply ((ιs v).comp (maxUnramifiedOutside F Ω S).val) σ y
end Family
section SubgroupCongr
variable {H : Type*} [Group H] [TopologicalSpace H]
def continuousMulEquivOfSubgroupEq {A B : Subgroup H} (h : A = B) : A ≃ₜ* B :=
  { MulEquiv.subgroupCongr h with
    continuous_toFun := continuous_subtype_val.subtype_mk _
    continuous_invFun := continuous_subtype_val.subtype_mk _ }
end SubgroupCongr
section Fixing
variable {F L : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  {v : HeightOneSpectrum (𝓞 F)} (j : L →ₐ[F] AlgebraicClosure (v.adicCompletion F))
def closureEquivOfAlgHom : AlgebraicClosure (v.adicCompletion F) ≃+*
    AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L) :=
  letI : Algebra ((placeOfAlgHom j).1.adicCompletion L) (AlgebraicClosure (v.adicCompletion F)) :=
    (completionEmbeddingOfAlgHom j).toRingHom.toAlgebra
  haveI : IsScalarTower (v.adicCompletion F) ((placeOfAlgHom j).1.adicCompletion L)
      (AlgebraicClosure (v.adicCompletion F)) :=
    IsScalarTower.of_algebraMap_eq fun a => ((completionEmbeddingOfAlgHom j).commutes a).symm
  haveI : Algebra.IsAlgebraic ((placeOfAlgHom j).1.adicCompletion L)
      (AlgebraicClosure (v.adicCompletion F)) :=
    Algebra.IsAlgebraic.tower_top (K := v.adicCompletion F) ((placeOfAlgHom j).1.adicCompletion L)
  haveI : IsAlgClosure ((placeOfAlgHom j).1.adicCompletion L) (AlgebraicClosure (v.adicCompletion F)) :=
    ⟨inferInstance, inferInstance⟩
  (IsAlgClosure.equiv ((placeOfAlgHom j).1.adicCompletion L) (AlgebraicClosure (v.adicCompletion F))
    (AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L))).toRingEquiv
theorem closureEquivOfAlgHom_completionEmbedding (y : (placeOfAlgHom j).1.adicCompletion L) :
    closureEquivOfAlgHom j (completionEmbeddingOfAlgHom j y) =
      algebraMap _ (AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L)) y := by
  let _ : Algebra ((placeOfAlgHom j).1.adicCompletion L) (AlgebraicClosure (v.adicCompletion F)) :=
    (completionEmbeddingOfAlgHom j).toRingHom.toAlgebra
  exact AlgEquiv.commutes _ y
theorem closureEquivOfAlgHom_symm_algebraMap (y : (placeOfAlgHom j).1.adicCompletion L) :
    (closureEquivOfAlgHom j).symm
        (algebraMap _ (AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L)) y) =
      completionEmbeddingOfAlgHom j y :=
  (closureEquivOfAlgHom j).symm_apply_eq.2 (closureEquivOfAlgHom_completionEmbedding j y).symm
def fixingOfAlgHom : Subgroup Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F) where
  carrier := {σ | ∀ l, σ (j l) = j l}
  mul_mem' {a b} ha hb l := by
    change a (b (j l)) = j l
    rw [hb l, ha l]
  one_mem' _ := rfl
  inv_mem' {σ} hσ l := by
    rw [AlgEquiv.aut_inv]
    exact σ.symm_apply_eq.2 (hσ l).symm
def fixingOfAlgHomToAut (σ : fixingOfAlgHom j) :
    Gal(AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L) / (placeOfAlgHom j).1.adicCompletion L) :=
  AlgEquiv.ofRingEquiv (f := ((closureEquivOfAlgHom j).symm.trans σ.1.toRingEquiv).trans
      (closureEquivOfAlgHom j)) fun y => by
    change closureEquivOfAlgHom j (σ.1 ((closureEquivOfAlgHom j).symm (algebraMap _ _ y))) = _
    rw [closureEquivOfAlgHom_symm_algebraMap, apply_completionEmbeddingOfAlgHom_of_forall j σ.1 σ.2,
      closureEquivOfAlgHom_completionEmbedding]
def autToFixingOfAlgHom
    (τ : Gal(AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L) /
      (placeOfAlgHom j).1.adicCompletion L)) : fixingOfAlgHom j :=
  ⟨AlgEquiv.ofRingEquiv (f := ((closureEquivOfAlgHom j).trans τ.toRingEquiv).trans
      (closureEquivOfAlgHom j).symm) fun a => by
    change (closureEquivOfAlgHom j).symm (τ (closureEquivOfAlgHom j (algebraMap _ _ a))) = _
    rw [← (completionEmbeddingOfAlgHom j).commutes a, closureEquivOfAlgHom_completionEmbedding,
      τ.commutes, closureEquivOfAlgHom_symm_algebraMap],
   fun l => by
    change (closureEquivOfAlgHom j).symm (τ (closureEquivOfAlgHom j (j l))) = j l
    rw [← completionEmbeddingOfAlgHom_algebraMap j l, closureEquivOfAlgHom_completionEmbedding,
      τ.commutes, closureEquivOfAlgHom_symm_algebraMap]⟩
def fixingOfAlgHomMulEquiv : fixingOfAlgHom j ≃*
    Gal(AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L) / (placeOfAlgHom j).1.adicCompletion L) where
  toFun := fixingOfAlgHomToAut j
  invFun := autToFixingOfAlgHom j
  left_inv σ := Subtype.ext (AlgEquiv.ext fun z => by
    change (closureEquivOfAlgHom j).symm (closureEquivOfAlgHom j
      (σ.1 ((closureEquivOfAlgHom j).symm (closureEquivOfAlgHom j z)))) = σ.1 z
    simp)
  right_inv τ := AlgEquiv.ext fun z => by
    change closureEquivOfAlgHom j ((closureEquivOfAlgHom j).symm
      (τ (closureEquivOfAlgHom j ((closureEquivOfAlgHom j).symm z)))) = τ z
    simp
  map_mul' σ τ := AlgEquiv.ext fun z => by
    change closureEquivOfAlgHom j (σ.1 (τ.1 ((closureEquivOfAlgHom j).symm z))) =
      closureEquivOfAlgHom j (σ.1 ((closureEquivOfAlgHom j).symm (closureEquivOfAlgHom j
        (τ.1 ((closureEquivOfAlgHom j).symm z)))))
    simp
theorem continuous_coe_fixingOfAlgHomMulEquiv_symm :
    Continuous fun τ : Gal(AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L) /
        (placeOfAlgHom j).1.adicCompletion L) =>
      (((fixingOfAlgHomMulEquiv j).symm τ : fixingOfAlgHom j) :
        Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F)) := by
  let f : Gal(AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L) /
      (placeOfAlgHom j).1.adicCompletion L) →*
      Gal(AlgebraicClosure (v.adicCompletion F) / v.adicCompletion F) :=
    (fixingOfAlgHom j).subtype.comp (fixingOfAlgHomMulEquiv j).symm.toMonoidHom
  change Continuous f
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, map_one]
  intro s hs
  obtain ⟨K, hK, hKs⟩ := (krullTopology_mem_nhds_one_iff (v.adicCompletion F)
    (AlgebraicClosure (v.adicCompletion F)) s).1 hs
  classical
  let b := Module.finBasis (v.adicCompletion F) K
  let K' : IntermediateField ((placeOfAlgHom j).1.adicCompletion L)
      (AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L)) :=
    IntermediateField.adjoin _ (Set.range fun i => closureEquivOfAlgHom j (b i : _))
  have hK' : FiniteDimensional ((placeOfAlgHom j).1.adicCompletion L) K' :=
    IntermediateField.finiteDimensional_adjoin fun y _ => Algebra.IsIntegral.isIntegral y
  rw [Filter.mem_map]
  refine Filter.mem_of_superset ((krullTopology_mem_nhds_one_iff _ _ _).2 ⟨K', hK', le_rfl⟩)
    fun τ hτ => hKs ?_
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff] at hτ ⊢
  have hb : ∀ i, f τ (b i : AlgebraicClosure (v.adicCompletion F)) = b i := fun i => by
    change (closureEquivOfAlgHom j).symm (τ (closureEquivOfAlgHom j (b i : _))) = b i
    rw [hτ _ (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩), RingEquiv.symm_apply_apply]
  intro y hy
  have hlin : ((f τ).toLinearMap ∘ₗ K.val.toLinearMap :
      K →ₗ[v.adicCompletion F] AlgebraicClosure (v.adicCompletion F)) = K.val.toLinearMap :=
    b.ext fun i => hb i
  exact LinearMap.congr_fun hlin ⟨y, hy⟩
def fixingOfAlgHomEquiv : fixingOfAlgHom j ≃ₜ*
    Gal(AlgebraicClosure ((placeOfAlgHom j).1.adicCompletion L) / (placeOfAlgHom j).1.adicCompletion L) :=
  have hc : Continuous (fixingOfAlgHomMulEquiv j).symm :=
    (continuous_coe_fixingOfAlgHomMulEquiv_symm j).subtype_mk _
  let e := hc.homeoOfEquivCompactToT2 (f := (fixingOfAlgHomMulEquiv j).symm.toEquiv)
  { fixingOfAlgHomMulEquiv j with
    continuous_toFun := e.symm.continuous
    continuous_invFun := hc }
end Fixing
section Mackey
variable {F L Ω : Type u} [Field F] [NumberField F] [Field L] [NumberField L] [Field Ω]
  [Algebra F L] [Algebra F Ω] [Algebra L Ω] [IsScalarTower F L Ω] [IsGalois F Ω]
  {S : Set (HeightOneSpectrum (𝓞 F))}
  (hL : ∀ x : L, algebraMap L Ω x ∈ maxUnramifiedOutside F Ω S)
  (ιs : ∀ v : S, Ω →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F))
def gsLocalEmbedding (v : S) (x : galUnramifiedOutside F Ω S) :
    L →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) :=
  ((ιs v).comp ((maxUnramifiedOutside F Ω S).val.comp (x⁻¹ : galUnramifiedOutside F Ω S).toAlgHom)).comp
    (gsEmbedding hL)
theorem gsLocalEmbedding_apply (v : S) (x : galUnramifiedOutside F Ω S) (l : L) :
    gsLocalEmbedding hL ιs v x l =
      ιs v ((((x⁻¹ : galUnramifiedOutside F Ω S) (gsEmbedding hL l)) : maxUnramifiedOutside F Ω S) : Ω) :=
  rfl
theorem mem_mackeySubgroup_gs_iff (v : S) (x : galUnramifiedOutside F Ω S)
    (σ : Gal(AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) /
      (v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) :
    σ ∈ mackeySubgroup (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
        (gsFinFamily S ιs v).toMonoidHom x ↔
      ∀ l : L, σ (gsLocalEmbedding hL ιs v x l) = gsLocalEmbedding hL ιs v x l := by
  rw [mem_mackeySubgroup]
  change _ ∈ gsOpenSubgroup S hL ↔ _
  rw [mem_gsOpenSubgroup_iff]
  refine forall_congr' fun l => ?_
  have key := gsFinFamily_apply S ιs v σ ((x⁻¹ : galUnramifiedOutside F Ω S) (gsEmbedding hL l))
  rw [gsLocalEmbedding_apply, ← key]
  change x (gsFinFamily S ιs v σ (x⁻¹ (gsEmbedding hL l))) = gsEmbedding hL l ↔ _
  constructor
  · intro h
    have h' := congrArg (⇑(x⁻¹ : galUnramifiedOutside F Ω S)) h
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply] at h'
    rw [h']
  · intro h
    have h' := Subtype.ext ((ιs v).injective h)
    rw [h', ← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply]
theorem mackeySubgroup_gs_eq (v : S) (x : galUnramifiedOutside F Ω S) :
    mackeySubgroup (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
        (gsFinFamily S ιs v).toMonoidHom x = fixingOfAlgHom (gsLocalEmbedding hL ιs v x) :=
  Subgroup.ext fun σ => mem_mackeySubgroup_gs_iff hL ιs v x σ
theorem gsLocalEmbedding_mul (v : S) (x : galUnramifiedOutside F Ω S) {u : galUnramifiedOutside F Ω S}
    (hu : u ∈ gsOpenSubgroup S hL)
    (h : Gal(AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) /
      (v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) (l : L) :
    gsLocalEmbedding hL ιs v (u * x * gsFinFamily S ιs v h) l = h⁻¹ (gsLocalEmbedding hL ιs v x l) := by
  have hul := (mem_gsOpenSubgroup_iff S hL u).1 hu l
  have hu' : u⁻¹ (gsEmbedding hL l) = gsEmbedding hL l := by
    rw [AlgEquiv.aut_inv]
    exact u.symm_apply_eq.2 hul.symm
  rw [gsLocalEmbedding_apply, gsLocalEmbedding_apply, mul_inv_rev, mul_inv_rev, ← map_inv,
    AlgEquiv.mul_apply, AlgEquiv.mul_apply, hu']
  exact gsFinFamily_apply S ιs v h⁻¹ _
theorem exists_gsLocalEmbedding_eq (v : S)
    (j : L →ₐ[F] AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) :
    ∃ x, gsLocalEmbedding hL ιs v x = j := by
  let _ : Algebra L (maxUnramifiedOutside F Ω S) := (gsEmbedding hL).toRingHom.toAlgebra
  have : IsScalarTower F L (maxUnramifiedOutside F Ω S) :=
    IsScalarTower.of_algebraMap_eq fun a => ((gsEmbedding hL).commutes a).symm
  let _ : Algebra L (AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) :=
    j.toRingHom.toAlgebra
  have : IsScalarTower F L (AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) :=
    IsScalarTower.of_algebraMap_eq fun a => (j.commutes a).symm
  have : Algebra.IsAlgebraic L (maxUnramifiedOutside F Ω S) :=
    Algebra.IsAlgebraic.tower_top (K := F) L
  let j' : maxUnramifiedOutside F Ω S →ₐ[L]
      AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) := IsAlgClosed.lift
  obtain ⟨g, hg⟩ := exists_eq_comp_of_normal ((ιs v).comp (maxUnramifiedOutside F Ω S).val)
    (j'.restrictScalars F)
  refine ⟨g⁻¹, AlgHom.ext fun l => ?_⟩
  have h1 : j l = j' (gsEmbedding hL l) := (j'.commutes l).symm
  have h2 := DFunLike.congr_fun hg (gsEmbedding hL l)
  rw [h1, gsLocalEmbedding_apply, inv_inv]
  exact h2.symm
abbrev gsLocalPlace (v : S) (x : galUnramifiedOutside F Ω S) :
    PlacesOver L (v : HeightOneSpectrum (𝓞 F)) :=
  placeOfAlgHom (gsLocalEmbedding hL ιs v x)
theorem gsLocalPlace_mul (v : S) (x : galUnramifiedOutside F Ω S) {u : galUnramifiedOutside F Ω S}
    (hu : u ∈ gsOpenSubgroup S hL)
    (h : Gal(AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) /
      (v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) :
    gsLocalPlace hL ιs v (u * x * gsFinFamily S ιs v h) = gsLocalPlace hL ιs v x := by
  have e : gsLocalEmbedding hL ιs v (u * x * gsFinFamily S ιs v h) =
      (((h⁻¹ : Gal(AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) /
        (v : HeightOneSpectrum (𝓞 F)).adicCompletion F)) :
        AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F) →ₐ[(v : HeightOneSpectrum (𝓞 F)).adicCompletion F]
          AlgebraicClosure ((v : HeightOneSpectrum (𝓞 F)).adicCompletion F)).restrictScalars F).comp
        (gsLocalEmbedding hL ιs v x) :=
    AlgHom.ext fun l => gsLocalEmbedding_mul hL ιs v x hu h l
  rw [gsLocalPlace, e, placeOfAlgHom_comp]
variable (S) in

def mackeyPlace (p : MackeyIndex (gsOpenSubgroup S hL) (gsFinFamily S ιs)) :
    (placesOver S : Set (HeightOneSpectrum (𝓞 L))) :=
  ⟨(gsLocalPlace hL ιs p.1 p.2.out).1, p.1.1, p.1.2, (gsLocalPlace hL ιs p.1 p.2.out).2⟩
theorem mackeyPlace_injective : Function.Injective (mackeyPlace S hL ιs) := by
  rintro ⟨v, d⟩ ⟨v', d'⟩ h
  have h1 : (gsLocalPlace hL ιs v d.out).1 = (gsLocalPlace hL ιs v' d'.out).1 := congrArg Subtype.val h
  have hv : v = v' := by
    apply Subtype.ext
    apply HeightOneSpectrum.ext
    have a := (gsLocalPlace hL ιs v d.out).2
    have b := (gsLocalPlace hL ιs v' d'.out).2
    rw [h1] at a
    exact a.over.trans b.over.symm
  subst hv
  have h2 : gsLocalPlace hL ιs v d.out = gsLocalPlace hL ιs v d'.out := Subtype.ext h1
  obtain ⟨g, hg⟩ := exists_algEquiv_of_placeOfAlgHom_eq _ _ h2
  have hmem : d'.out * gsFinFamily S ιs v g * d.out⁻¹ ∈ gsOpenSubgroup S hL := by
    rw [mem_gsOpenSubgroup_iff]
    intro l
    have hinj : d'.out⁻¹ (gsEmbedding hL l) = gsFinFamily S ιs v g (d.out⁻¹ (gsEmbedding hL l)) :=
      Subtype.ext ((ιs v).injective ((hg l).trans (gsFinFamily_apply S ιs v g _).symm))
    rw [AlgEquiv.mul_apply, AlgEquiv.mul_apply, ← hinj, ← AlgEquiv.mul_apply, mul_inv_cancel,
      AlgEquiv.one_apply]
  have hd : d = d' := by
    rw [← DoubleCoset.out_eq' _ _ d, ← DoubleCoset.out_eq' _ _ d', DoubleCoset.eq]
    refine ⟨_, hmem, gsFinFamily S ιs v g⁻¹, ⟨g⁻¹, rfl⟩, ?_⟩
    rw [map_inv]
    group
  rw [hd]
theorem mackeyPlace_surjective : Function.Surjective (mackeyPlace S hL ιs) := by
  rintro ⟨w, v0, hv0, hw⟩
  let v : S := ⟨v0, hv0⟩
  obtain ⟨j, hj⟩ := exists_placeOfAlgHom_eq (⟨w, hw⟩ : PlacesOver L v0)
  obtain ⟨x, hx⟩ := exists_gsLocalEmbedding_eq hL ιs v j
  let d : MackeyDoubleCoset (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
      (gsFinFamily S ιs v).toMonoidHom :=
    DoubleCoset.mk _ _ x
  refine ⟨⟨v, d⟩, ?_⟩
  obtain ⟨a, b, ha, hb, hab⟩ := DoubleCoset.mk_out_eq_mul
    (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S)) (gsFinFamily S ιs v).toMonoidHom.range x
  obtain ⟨h, rfl⟩ := MonoidHom.mem_range.1 hb
  apply Subtype.ext
  change (gsLocalPlace hL ιs v d.out).1 = w
  have e1 : d.out = a * x * gsFinFamily S ιs v h := hab
  rw [e1, gsLocalPlace_mul hL ιs v x ha h, gsLocalPlace, hx, hj]
variable (S) in

def mackeyPlaceEquiv :
    MackeyIndex (gsOpenSubgroup S hL) (gsFinFamily S ιs) ≃ (placesOver S : Set (HeightOneSpectrum (𝓞 L))) :=
  Equiv.ofBijective (mackeyPlace S hL ιs) ⟨mackeyPlace_injective hL ιs, mackeyPlace_surjective hL ιs⟩
omit [IsScalarTower F L Ω] in
variable (S) in

def gsAutLift (x : galUnramifiedOutside F Ω S) : Gal(Ω/F) :=
  (AlgEquiv.restrictNormalHom_surjective (K₁ := maxUnramifiedOutside F Ω S) Ω x).choose
omit [IsScalarTower F L Ω] in
theorem gsAutLift_apply (x : galUnramifiedOutside F Ω S) (y : maxUnramifiedOutside F Ω S) :
    gsAutLift S x (y : Ω) = ((x y : maxUnramifiedOutside F Ω S) : Ω) := by
  have h := (AlgEquiv.restrictNormalHom_surjective (K₁ := maxUnramifiedOutside F Ω S) Ω x).choose_spec
  conv_rhs => rw [← h]
  exact (AlgEquiv.restrictNormal_commutes (gsAutLift S x) (maxUnramifiedOutside F Ω S) y).symm
omit [IsScalarTower F L Ω] in
theorem gsAutLift_inv_apply (x : galUnramifiedOutside F Ω S) (y : maxUnramifiedOutside F Ω S) :
    (gsAutLift S x)⁻¹ (y : Ω) = (((x⁻¹ : galUnramifiedOutside F Ω S) y : maxUnramifiedOutside F Ω S) : Ω) := by
  rw [AlgEquiv.aut_inv, AlgEquiv.symm_apply_eq, gsAutLift_apply, ← AlgEquiv.mul_apply, mul_inv_cancel,
    AlgEquiv.one_apply]
def gsLocalEmbeddingOver (v : S) (x : galUnramifiedOutside F Ω S) :
    Ω →ₐ[L] AlgebraicClosure ((gsLocalPlace hL ιs v x).1.adicCompletion L) :=
  { ((closureEquivOfAlgHom (gsLocalEmbedding hL ιs v x)).toRingHom.comp
      ((ιs v).toRingHom.comp ((gsAutLift S x)⁻¹ : Gal(Ω/F)).toRingEquiv.toRingHom)) with
    commutes' := fun l => by
      change closureEquivOfAlgHom (gsLocalEmbedding hL ιs v x)
        (ιs v ((gsAutLift S x)⁻¹ (((gsEmbedding hL l : maxUnramifiedOutside F Ω S)) : Ω))) = _
      rw [gsAutLift_inv_apply]
      change closureEquivOfAlgHom (gsLocalEmbedding hL ιs v x) (gsLocalEmbedding hL ιs v x l) = _
      rw [← completionEmbeddingOfAlgHom_algebraMap, closureEquivOfAlgHom_completionEmbedding]
      exact (IsScalarTower.algebraMap_apply L ((gsLocalPlace hL ιs v x).1.adicCompletion L) _ l).symm }
def gsMackeyLocalEquiv (v : S) (x : galUnramifiedOutside F Ω S) :
    mackeySubgroup (gsOpenSubgroup S hL : Subgroup (galUnramifiedOutside F Ω S))
        (gsFinFamily S ιs v).toMonoidHom x ≃ₜ*
      Gal(AlgebraicClosure ((gsLocalPlace hL ιs v x).1.adicCompletion L) /
        (gsLocalPlace hL ιs v x).1.adicCompletion L) :=
  (continuousMulEquivOfSubgroupEq (mackeySubgroup_gs_eq hL ιs v x)).trans
    (fixingOfAlgHomEquiv (gsLocalEmbedding hL ιs v x))
variable [IsGalois L Ω]
end Mackey
end
end GroundTheory.ProfCoh


