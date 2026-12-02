-- Prove2me | Definitions.hex_a6.hex_8b.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
-- name    : GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PArchimedeanUnitaryEquiv
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-02T14:24:18.262844+00:00
-- url     : https://prove2.me/theorems/a68b04b1-d628-5eb4-9868-0a06378df73f
-- title:
--   PArchimedean Unitary Equiv
-- statement:
--   Definitions and structural lemmas for PArchimedean Unitary Equiv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PArchimedeanUnitaryEquiv.lean

import Mathlib
import Definitions.hex_81.hex_ec.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StatementsAdelicSplit
import Definitions.hex_92.hex_7b.Def_GroundTheory_HeightsAndTheta_Theta_RealPlace
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_79.hex_6f.Thm_GroundTheory_Automorphic_conjCME_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_ab.hex_12.Thm_GroundTheory_Automorphic_isUnit_det_gram
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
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
import Theorems.hex_32.hex_dd.Thm_GroundTheory_Global_IdeleGroup_finiteProj_infiniteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_7d.hex_23.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_finiteEmbedding
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_f4.hex_50.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_fst
import Theorems.hex_00.hex_61.Thm_GroundTheory_Global_IdeleGroup_standardOpenSubgroupEquiv_apply_snd
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_18.hex_8f.Thm_GroundTheory_Global_coe_decomposition_smul_integerUnits
import Theorems.hex_f5.hex_64.Thm_GroundTheory_Global_coe_decomposition_smul_integers
import Theorems.hex_28.hex_70.Thm_GroundTheory_Global_coe_decomposition_smul_units
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_36.hex_50.Thm_GroundTheory_Global_coe_integerUnitsAddEquiv
import Theorems.hex_bc.hex_8f.Thm_GroundTheory_Global_coeff_permOfFun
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
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_7f.hex_57.Thm_GroundTheory_ProfCoh_coe_galRootsOfUnityHom_apply
import Theorems.hex_a0.hex_65.Thm_GroundTheory_ProfCoh_galEquivDual_apply
import Theorems.hex_b9.hex_08.Thm_GroundTheory_ProfCoh_kummerCorrespondence_apply
import Theorems.hex_f7.hex_6c.Thm_GroundTheory_ProfCoh_kummerCorrespondence_symm_apply
import Theorems.hex_b0.hex_5a.Thm_GroundTheory_ProfCoh_kummerGroupEquivDual_apply
import Theorems.hex_a4.hex_aa.Thm_GroundTheory_ProfCoh_kummerPairingLeft_apply
import Theorems.hex_88.hex_fe.Thm_GroundTheory_ProfCoh_kummerPairingRight_apply
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_39.hex_48.Thm_P2M_GroundTheory_Heights__Theta_isNonsplitAt_iff_869347f4d01a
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
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.conjCME_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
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
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.standardOpenSubgroupEquiv_apply_snd
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integerUnits
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_integers
attribute [local simp] GroundTheory.Global.coe_decomposition_smul_units
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.coe_integerUnitsAddEquiv
attribute [local simp] GroundTheory.Global.coeff_permOfFun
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
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] GroundTheory.ProfCoh.coe_galRootsOfUnityHom_apply
attribute [local simp] GroundTheory.ProfCoh.galEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_apply
attribute [local simp] GroundTheory.ProfCoh.kummerCorrespondence_symm_apply
attribute [local simp] GroundTheory.ProfCoh.kummerGroupEquivDual_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingLeft_apply
attribute [local simp] GroundTheory.ProfCoh.kummerPairingRight_apply
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21


set_option autoImplicit false
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
open NumberField NumberField.InfinitePlace GroundTheory.Automorphic GroundTheory.Heights₂.Theta Module Matrix
  Topology TensorProduct NumberField.InfinitePlace.Completion
open scoped NumberField.AdeleRing
noncomputable section
attribute [local instance] tensorTopology isModuleTopology_tensor isTopologicalRing_tensor
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
theorem isNonsplitAt_of_isTotallyComplex (u : InfinitePlace F) : IsNonsplitAt E u := by
  have hu : u.IsReal := IsTotallyReal.isReal u
  rw [isNonsplitAt_iff hu]
  by_contra hnn
  push Not at hnn
  let ρ := ringEquivRealOfIsReal hu
  letI : Algebra u.Completion ℝ := (ρ : u.Completion →+* ℝ).toAlgebra
  have hs : Real.sqrt (ρ (algebraMap F u.Completion (quadD F E u))) *
      Real.sqrt (ρ (algebraMap F u.Completion (quadD F E u))) =
      algebraMap F u.Completion (quadD F E u) • (1 : ℝ) +
        (0 : u.Completion) • Real.sqrt (ρ (algebraMap F u.Completion (quadD F E u))) := by
    have hnn' : 0 ≤ ρ (algebraMap F u.Completion (quadD F E u)) := hnn
    rw [Real.mul_self_sqrt hnn', zero_smul, add_zero, Algebra.smul_def, mul_one]
    rfl
  let f := QuadraticAlgebra.lift ⟨_, hs⟩
  let σ : E →+* ℂ := Complex.ofRealHom.comp ((f : _ →+* ℝ).comp
    ((realPlaceTensorEquiv (E := E) (w := u)).toRingEquiv.toRingHom.comp
      (Algebra.TensorProduct.includeRight : E →ₐ[F] u.Completion ⊗[F] E).toRingHom))
  apply IsTotallyComplex.complexEmbedding_not_isReal σ
  rw [ComplexEmbedding.isReal_iff]
  ext x
  simp [σ, ComplexEmbedding.conjugate_coe_eq, Complex.conj_ofReal]
def placeEmbedding (u : InfinitePlace F) : E →+* ℂ :=
  (realPlaceEquiv (IsTotallyReal.isReal u)
      (isNonsplitAt_of_isTotallyComplex (E := E) u)).toRingHom.comp
    (Algebra.TensorProduct.includeRight : E →ₐ[F] u.Completion ⊗[F] E).toRingHom
theorem norm_placeEmbedding_algebraMap (u : InfinitePlace F) (x : F) :
    ‖placeEmbedding (E := E) u (algebraMap F E x)‖ = u x := by
  have hu := IsTotallyReal.isReal u
  simp only [placeEmbedding, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    RingEquiv.toRingHom_eq_coe, AlgHom.commutes]
  rw [IsScalarTower.algebraMap_apply F u.Completion (u.Completion ⊗[F] E),
    realPlaceEquiv_algebraMap,
    Complex.norm_real, ringEquivRealOfIsReal_apply]
  erw [extensionEmbeddingOfIsReal_coe hu]
  exact norm_embedding_of_isReal hu x
def placeAbove (u : InfinitePlace F) : InfinitePlace E :=
  InfinitePlace.mk (placeEmbedding u)
theorem comap_placeAbove (u : InfinitePlace F) :
    (placeAbove (E := E) u).comap (algebraMap F E) = u := by
  apply InfinitePlace.ext
  intro x
  rw [placeAbove, comap_mk, InfinitePlace.apply, RingHom.comp_apply]
  exact norm_placeEmbedding_algebraMap u x
theorem placeAbove_injective : Function.Injective (placeAbove (F := F) (E := E)) := by
  intro a b hab
  rw [← comap_placeAbove (E := E) a, ← comap_placeAbove (E := E) b, hab]
theorem card_infinitePlace :
    Fintype.card (InfinitePlace F) = Fintype.card (InfinitePlace E) := by
  have h1 := card_add_two_mul_card_eq_rank F
  have h2 := card_add_two_mul_card_eq_rank E
  have h3 := Module.finrank_mul_finrank ℚ F E
  rw [Algebra.IsQuadraticExtension.finrank_eq_two F E] at h3
  have h4 : nrComplexPlaces F = 0 := IsTotallyReal.nrComplexPlaces_eq_zero F
  have h5 : nrRealPlaces E = 0 := IsTotallyComplex.nrRealPlaces_eq_zero E
  rw [card_eq_nrRealPlaces_add_nrComplexPlaces, card_eq_nrRealPlaces_add_nrComplexPlaces]
  omega
def placeAboveEquiv : InfinitePlace F ≃ InfinitePlace E :=
  Equiv.ofBijective placeAbove
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨placeAbove_injective, card_infinitePlace⟩)
theorem placeAboveEquiv_apply (u : InfinitePlace F) :
    placeAboveEquiv (E := E) u = placeAbove u := rfl
theorem exists_completionTensorEquiv (u : InfinitePlace F) :
    ∃ Ψ : u.Completion ⊗[F] E ≃+* ℂ, Continuous Ψ ∧ Continuous Ψ.symm ∧
      (∀ z, Ψ (conjBase F E u.Completion z) = starRingEnd ℂ (Ψ z)) ∧
      ∀ e, Ψ (Algebra.TensorProduct.includeRight e) = (placeAbove u).embedding e := by
  have hu := IsTotallyReal.isReal u
  have hE := isNonsplitAt_of_isTotallyComplex (E := E) u
  rcases embedding_mk_eq (placeEmbedding (E := E) u) with h | h
  · refine ⟨realPlaceEquiv hu hE, continuous_realPlaceEquiv hu hE,
      continuous_realPlaceEquiv_symm hu hE, realPlaceEquiv_conjBase hu hE, fun e => ?_⟩
    rw [placeAbove, h]
    rfl
  · refine ⟨(realPlaceEquiv hu hE).trans (starRingAut : RingAut ℂ), ?_, ?_, fun z => ?_,
      fun e => ?_⟩
    · exact Complex.continuous_conj.comp (continuous_realPlaceEquiv hu hE)
    · refine ((continuous_realPlaceEquiv_symm hu hE).comp Complex.continuous_conj).congr fun z => ?_
      rfl
    · simp [realPlaceEquiv_conjBase]
    · rw [placeAbove, h, ComplexEmbedding.conjugate_coe_eq]
      rfl
def completionTensorEquiv (u : InfinitePlace F) : u.Completion ⊗[F] E ≃+* ℂ :=
  (exists_completionTensorEquiv u).choose
theorem continuous_completionTensorEquiv (u : InfinitePlace F) :
    Continuous (completionTensorEquiv (E := E) u) :=
  (exists_completionTensorEquiv u).choose_spec.1
theorem continuous_completionTensorEquiv_symm (u : InfinitePlace F) :
    Continuous (completionTensorEquiv (E := E) u).symm :=
  (exists_completionTensorEquiv u).choose_spec.2.1
theorem completionTensorEquiv_conjBase (u : InfinitePlace F) (z : u.Completion ⊗[F] E) :
    completionTensorEquiv u (conjBase F E u.Completion z) =
      starRingEnd ℂ (completionTensorEquiv u z) :=
  (exists_completionTensorEquiv u).choose_spec.2.2.1 z
theorem completionTensorEquiv_includeRight (u : InfinitePlace F) (e : E) :
    completionTensorEquiv u (Algebra.TensorProduct.includeRight e) = (placeAbove u).embedding e :=
  (exists_completionTensorEquiv u).choose_spec.2.2.2 e
section Unitary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [NumberField F] [NumberField E] [IsTotallyReal F] [IsTotallyComplex E] in

def unitaryPointsComplexEquiv {R : Type*} [CommRing R] [Algebra F R] [TopologicalSpace R]
    [IsTopologicalRing R] (H : Matrix ι ι E) (Ψ : R ⊗[F] E ≃+* ℂ) (hc : Continuous Ψ)
    (hc' : Continuous Ψ.symm) (hs : ∀ z, Ψ (conjBase F E R z) = starRingEnd ℂ (Ψ z))
    {H' : Matrix ι ι ℂ}
    (hH : (H.map (Algebra.TensorProduct.includeRight : E →ₐ[F] R ⊗[F] E)).map Ψ = H') :
    unitaryPoints F E H R ≃ₜ* unitaryGroupMatrix (starRingEnd ℂ) H' where
  toMulEquiv := unitaryGroupMatrixCongr Ψ hs hH
  continuous_toFun := by
    have hv : Continuous fun g : unitaryPoints F E H R =>
        ((g : GL ι (R ⊗[F] E)) : Matrix ι ι (R ⊗[F] E)) :=
      Units.continuous_val.comp continuous_subtype_val
    have h1 : Continuous fun g : unitaryPoints F E H R =>
        ((g : GL ι (R ⊗[F] E)) : Matrix ι ι (R ⊗[F] E)).map Ψ :=
      hv.matrix_map hc
    have h2 : Continuous fun g : unitaryPoints F E H R =>
        ((((g : GL ι (R ⊗[F] E))⁻¹ : GL ι (R ⊗[F] E))) : Matrix ι ι (R ⊗[F] E)).map Ψ :=
      ((Units.continuous_coe_inv.comp continuous_subtype_val)).matrix_map hc
    exact Continuous.subtype_mk (Units.continuous_iff.2 ⟨h1, h2⟩) _
  continuous_invFun := by
    have h1 : Continuous fun g : unitaryGroupMatrix (starRingEnd ℂ) H' =>
        ((g : GL ι ℂ) : Matrix ι ι ℂ).map Ψ.symm :=
      (Units.continuous_val.comp continuous_subtype_val).matrix_map hc'
    have h2 : Continuous fun g : unitaryGroupMatrix (starRingEnd ℂ) H' =>
        ((((g : GL ι ℂ))⁻¹ : GL ι ℂ) : Matrix ι ι ℂ).map Ψ.symm :=
      (Units.continuous_coe_inv.comp continuous_subtype_val).matrix_map hc'
    exact Continuous.subtype_mk (Units.continuous_iff.2 ⟨h1, h2⟩) _
variable {W : Type*} [AddCommGroup W] [Module E W]
theorem map_completionTensorEquiv_gram (h : HermitianForm F E W) (v : Basis ι E W)
    (u : InfinitePlace F) :
    ((gram h.toSesq v).map (Algebra.TensorProduct.includeRight : E →ₐ[F] u.Completion ⊗[F] E)).map
      (completionTensorEquiv u) = gramAt h v (placeAboveEquiv u) := by
  ext i j
  simp only [Matrix.map_apply, gramAt, placeAboveEquiv_apply]
  exact completionTensorEquiv_includeRight u _
def unitaryPointsPlaceEquiv (h : HermitianForm F E W) (v : Basis ι E W) (w : InfinitePlace E) :
    unitaryPoints F E (gram h.toSesq v) ((placeAboveEquiv (F := F) (E := E)).symm w).Completion ≃ₜ*
      unitaryGroupMatrix (starRingEnd ℂ) (gramAt h v w) :=
  unitaryPointsComplexEquiv (gram h.toSesq v)
    (completionTensorEquiv ((placeAboveEquiv (F := F) (E := E)).symm w))
    (continuous_completionTensorEquiv _) (continuous_completionTensorEquiv_symm _)
    (completionTensorEquiv_conjBase _)
    (by rw [map_completionTensorEquiv_gram, Equiv.apply_symm_apply])
omit [NumberField F] [IsTotallyReal F] [IsTotallyComplex E] in

def piUnitaryEquivArch (h : HermitianForm F E W) (v : Basis ι E W) :
    (∀ w : InfinitePlace E, unitaryGroupMatrix (starRingEnd ℂ) (gramAt h v w)) ≃ₜ*
      archUnitary h v where
  toFun g := ⟨fun w => (g w : GL ι ℂ), (Subgroup.mem_pi _).2 fun w _ => (g w).2⟩
  invFun g := fun w => ⟨g.1 w, (Subgroup.mem_pi _).1 g.2 w (Set.mem_univ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := Continuous.subtype_mk
    (continuous_pi fun w => continuous_subtype_val.comp (continuous_apply w)) _
  continuous_invFun := continuous_pi fun w =>
    Continuous.subtype_mk ((continuous_apply w).comp continuous_subtype_val) _
def piCongrRightEquiv {α : Type*} {X Y : α → Type*} [∀ a, Mul (X a)] [∀ a, Mul (Y a)]
    [∀ a, TopologicalSpace (X a)] [∀ a, TopologicalSpace (Y a)] (f : ∀ a, X a ≃ₜ* Y a) :
    (∀ a, X a) ≃ₜ* ∀ a, Y a where
  toFun g a := f a (g a)
  invFun g a := (f a).symm (g a)
  left_inv g := funext fun a => (f a).symm_apply_apply (g a)
  right_inv g := funext fun a => (f a).apply_symm_apply (g a)
  map_mul' g g' := funext fun a => map_mul (f a) (g a) (g' a)
  continuous_toFun := continuous_pi fun a => (f a).continuous.comp (continuous_apply a)
  continuous_invFun := continuous_pi fun a => (f a).symm.continuous.comp (continuous_apply a)
def piReindexEquiv {α β : Type*} (e : α ≃ β) (Y : β → Type*) [∀ b, Group (Y b)]
    [∀ b, TopologicalSpace (Y b)] : (∀ b, Y b) ≃ₜ* ∀ a, Y (e a) where
  toFun g a := g (e a)
  invFun := Homeomorph.piCongrLeft e
  left_inv g := (Homeomorph.piCongrLeft e).apply_symm_apply g
  right_inv z := (Homeomorph.piCongrLeft e).symm_apply_apply z
  map_mul' _ _ := rfl
  continuous_toFun := (Homeomorph.piCongrLeft e).symm.continuous
  continuous_invFun := (Homeomorph.piCongrLeft e).continuous
def infiniteUnitaryEquiv (h : HermitianForm F E W) (v : Basis ι E W) :
    unitaryPoints F E (gram h.toSesq v) (InfiniteAdeleRing F) ≃ₜ* archUnitary h v :=
  ((unitaryCongr (gram h.toSesq v) (infiniteAdeleRingEquivPi F) (by exact continuous_id)
      (by exact continuous_id)).trans
    ((unitaryPiEquiv F (gram h.toSesq v) (fun u : InfinitePlace F => u.Completion)
      (isUnit_det_gram h v)).trans
    (piReindexEquiv placeAboveEquiv.symm _))).trans
    ((piCongrRightEquiv (unitaryPointsPlaceEquiv h v)).trans (piUnitaryEquivArch h v))
end Unitary
section Compat
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module E W]
end Compat
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*} [AddCommGroup W] [Module E W]
end
end GroundTheory.Heights₂.Heights.FiniteCovolume


