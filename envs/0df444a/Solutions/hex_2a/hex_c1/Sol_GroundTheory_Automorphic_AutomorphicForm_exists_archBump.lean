-- Prove2me | solution 1 for GroundTheory.Automorphic.AutomorphicForm.exists_archBump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T08:30:20.438495+00:00
-- url     : https://prove2.me/submissions/52d7a87a-bbc9-494f-a3f4-b9cd966c8327

import Mathlib
import Definitions.hex_f2.hex_27.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchPolar
import Definitions.hex_90.hex_b3.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchHaar
import Definitions.hex_0b.hex_03.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity_CartanBasis
import Definitions.hex_28.hex_15.Def_GroundTheory_AutomorphicForms_L2LocalComponents_ArchBump
import Theorems.hex_3e.hex_b8.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_zero
import Theorems.hex_4b.hex_89.Thm_GroundTheory_Automorphic_AutomorphicForm_contDiff_archQuad
import Theorems.hex_4d.hex_d5.Thm_GroundTheory_Automorphic_AutomorphicForm_exists_archQuad_lt
import Theorems.hex_e5.hex_3f.Thm_GroundTheory_Automorphic_AutomorphicForm_isClosedEmbedding_archPair
import Theorems.hex_19.hex_f8.Thm_GroundTheory_Automorphic_AutomorphicForm_archQuad_conj_sub
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_10.hex_5e.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_apply
import Theorems.hex_9b.hex_4d.Thm_GroundTheory_Automorphic_AutomorphicForm_complexCompM_archMatOfComps
import Theorems.hex_7f.hex_59.Thm_GroundTheory_Automorphic_AutomorphicForm_complexComp_apply
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra
import Theorems.hex_7e.hex_79.Thm_GroundTheory_Automorphic_AutomorphicForm_matHom_apply
import Theorems.hex_c2.hex_17.Thm_GroundTheory_Automorphic_AutomorphicForm_mat_lieStar
import Theorems.hex_ec.hex_33.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_apply
import Theorems.hex_bb.hex_50.Thm_GroundTheory_Automorphic_AutomorphicForm_realCompM_archMatOfComps
import Theorems.hex_37.hex_21.Thm_GroundTheory_Automorphic_AutomorphicForm_realComp_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_55.hex_3d.Thm_GroundTheory_Automorphic_MeasurablePartition_IsFine_mono
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_14.hex_cc.Thm_GroundTheory_Automorphic_Reduction_coe_blockOneHom
import Theorems.hex_2d.hex_d9.Thm_GroundTheory_Automorphic_Reduction_coe_diagUnits
import Theorems.hex_74.hex_aa.Thm_GroundTheory_Automorphic_Reduction_finAt_apply
import Theorems.hex_a0.hex_32.Thm_GroundTheory_Automorphic_Reduction_finEval_apply
import Theorems.hex_47.hex_cb.Thm_GroundTheory_Automorphic_Reduction_glNormOneSplitting_symm_apply
import Theorems.hex_44.hex_41.Thm_GroundTheory_Automorphic_Reduction_infAt_apply
import Theorems.hex_d1.hex_45.Thm_GroundTheory_Automorphic_Reduction_infEval_apply
import Theorems.hex_a5.hex_26.Thm_GroundTheory_Automorphic_RestrictedProduct_matrixUnitsEquiv_apply
import Theorems.hex_a1.hex_00.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernelC_apply
import Theorems.hex_e8.hex_2a.Thm_GroundTheory_Automorphic_RightCosetSpace_quotientKernel_mk
import Theorems.hex_f8.hex_c6.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvCLM_apply
import Theorems.hex_dc.hex_fb.Thm_GroundTheory_Automorphic_RightCosetSpace_rconvQ_mk
import Theorems.hex_da.hex_3b.Thm_GroundTheory_Automorphic_RightCosetSpace_rightRegular_apply
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_c9.hex_bd.Thm_GroundTheory_Automorphic_Whittaker_coe_pullL
import Theorems.hex_25.hex_cf.Thm_GroundTheory_Automorphic_Whittaker_sigmaRes_apply
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_b7.hex_a6.Thm_GroundTheory_Global_IdeleClassGroup_ideleModule_mk
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_c7.hex_30.Thm_GroundTheory_Global_IdeleGroup_coe_standardOpenSubgroupEquiv_symm_apply
import Theorems.hex_f7.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_unitsToUnits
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
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_f8.hex_84.Thm_GroundTheory_Global_adeleRing_mul_fst
import Theorems.hex_18.hex_00.Thm_GroundTheory_Global_adeleRing_mul_snd
import Theorems.hex_0c.hex_34.Thm_GroundTheory_Global_coe_finiteSingleUnits
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_0d.hex_5b.Thm_GroundTheory_Global_finiteAdeleEval_apply
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.complexComp_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.matHom_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.mat_lieStar
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_apply
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realCompM_archMatOfComps
attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.realComp_apply
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_blockOneHom
attribute [local simp] GroundTheory.Automorphic.Reduction.coe_diagUnits
attribute [local simp] GroundTheory.Automorphic.Reduction.finAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.finEval_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.glNormOneSplitting_symm_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infAt_apply
attribute [local simp] GroundTheory.Automorphic.Reduction.infEval_apply
attribute [local simp] GroundTheory.Automorphic.RestrictedProduct.matrixUnitsEquiv_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernelC_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.quotientKernel_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvCLM_apply
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rconvQ_mk
attribute [local simp] GroundTheory.Automorphic.RightCosetSpace.rightRegular_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.directSum_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.coe_pullL
attribute [local simp] GroundTheory.Automorphic.Whittaker.sigmaRes_apply
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply
attribute [local simp] GroundTheory.Automorphic.altSum_zero
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one
attribute [local simp] GroundTheory.Global.IdeleClassGroup.ideleModule_mk
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_standardOpenSubgroupEquiv_symm_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_unitsToUnits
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
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.adeleRing_mul_fst
attribute [local simp] GroundTheory.Global.adeleRing_mul_snd
attribute [local simp] GroundTheory.Global.coe_finiteSingleUnits
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleEval_apply
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


attribute [local simp] GroundTheory.Automorphic.AutomorphicForm.archQuad_zero

set_option autoImplicit false
open NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Matrix MeasureTheory Topology Filter
open scoped NumberField.AdeleRing ContDiff Manifold
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.AutomorphicForm
open scoped Classical
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GroundTheory.Automorphic.AutomorphicForm
theorem _root_.solution (ν : Measure (archGroup K n)) [ν.IsHaarMeasure] {N : Set (archGroup K n)}
    (hN : N ∈ 𝓝 (1 : archGroup K n)) :
    ∃ ρ : archGroup K n → ℝ, (∀ a, 0 ≤ ρ a) ∧
      (isExpLieAlgebra K n).IsTestFunction (fun a => (ρ a : ℂ)) ∧ ∫ a, ρ a ∂ν = 1 ∧
      (∀ a, ρ a⁻¹ = ρ a) ∧ (∀ k ∈ archCompact K n, ∀ a, ρ (k * a * k⁻¹) = ρ a) ∧
      (∀ a, ρ a ≠ 0 → a ∈ N) ∧ (∀ a, ρ a ≠ 0 → ∃ X : archLie K n, a = (isExpLieAlgebra K n).expG X) := by
  set E := fun a : archGroup K n => Units.embedProduct (ArchMatrix K n) (a : (ArchMatrix K n)ˣ) with hEdef
  have hE := isClosedEmbedding_archPair (K := K) (n := n)

  obtain ⟨W, hW, hWN⟩ : ∃ W ∈ 𝓝 (E 1), E ⁻¹' W ⊆ N := by
    have := hE.isInducing.nhds_eq_comap (1 : archGroup K n)
    rw [this] at hN
    exact (Filter.mem_comap).1 hN
  obtain ⟨δ₁, hδ₁, hδ₁W⟩ := Metric.mem_nhds_iff.1 hW

  set T := (expPartialHomeomorph ℝ (ArchMatrix K n)).target
  have hT1 : (1 : ArchMatrix K n) ∈ T := by
    have := (expPartialHomeomorph ℝ (ArchMatrix K n)).map_source
      (zero_mem_expPartialHomeomorph_source ℝ (ArchMatrix K n))
    rwa [coe_expPartialHomeomorph, NormedSpace.exp_zero] at this
  obtain ⟨δ₀, hδ₀, hδ₀T⟩ := Metric.isOpen_iff.1 (expPartialHomeomorph ℝ (ArchMatrix K n)).open_target 1 hT1
  set δ := min δ₁ δ₀ with hδdef
  have hδ : 0 < δ := lt_min hδ₁ hδ₀
  obtain ⟨m, hm, hmδ⟩ := exists_archQuad_lt (K := K) (n := n) hδ
  set β : ContDiffBump (0 : ℝ) := ⟨m / 2, m, half_pos hm, half_lt_self hm⟩
  have hβ0 : ∀ x : ℝ, β x ≠ 0 → x < m := by
    intro x hx
    have : x ∈ Function.support β := hx
    rw [β.support_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
    exact lt_of_le_of_lt (le_abs_self x) this
  set ρ₀ : archGroup K n → ℝ := fun a => β (archQuad (archVal a - 1)) * β (archQuad (archVal a⁻¹ - 1))
    with hρ₀def
  have hρ₀nn : ∀ a, 0 ≤ ρ₀ a := fun a => mul_nonneg β.nonneg β.nonneg
  have hρ₀1 : ρ₀ 1 = 1 := by
    have h0 : β 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (half_pos hm).le)
    simp only [hρ₀def, inv_one, archVal, OneMemClass.coe_one, Units.val_one, sub_self, archQuad_zero, h0,
      mul_one]
  have hsmall : ∀ a, ρ₀ a ≠ 0 → ‖archVal a - 1‖ < δ ∧ ‖archVal a⁻¹ - 1‖ < δ := by
    intro a ha
    have h1 : β (archQuad (archVal a - 1)) ≠ 0 := left_ne_zero_of_mul ha
    have h2 : β (archQuad (archVal a⁻¹ - 1)) ≠ 0 := right_ne_zero_of_mul ha
    exact ⟨hmδ _ (hβ0 _ h1), hmδ _ (hβ0 _ h2)⟩

  let _ := (isExpLieAlgebra K n).chartedSpace
  have hsm : ContMDiff 𝓘(ℝ, archLie K n) 𝓘(ℝ, ℝ) ((⊤ : ℕ∞) : WithTop ℕ∞) ρ₀ := by
    rw [(isExpLieAlgebra K n).contMDiff_iff_expG]
    intro g
    have e : (fun Y : archLie K n => ρ₀ (g * (isExpLieAlgebra K n).expG Y)) = fun Y : archLie K n =>
        β (archQuad (archVal g * NormedSpace.exp (Y : ArchMatrix K n) - 1)) *
          β (archQuad (NormedSpace.exp (-(Y : ArchMatrix K n)) * archVal g⁻¹ - 1)) := by
      funext Y
      simp only [hρ₀def, archVal, _root_.mul_inv_rev, Subgroup.coe_mul, Units.val_mul,
        ← IsExpLieAlgebra.expG_neg, IsExpLieAlgebra.coe_expG]
      rfl
    rw [e]
    have hY : ContDiff ℝ (⊤ : ℕ∞) (fun Y : archLie K n => (Y : ArchMatrix K n)) :=
      (Submodule.subtypeL (archLie K n)).contDiff
    have hexp : ContDiff ℝ (⊤ : ℕ∞) (NormedSpace.exp : ArchMatrix K n → ArchMatrix K n) :=
      contDiff_exp ℝ _
    have hq : ContDiff ℝ (⊤ : ℕ∞) (archQuad : ArchMatrix K n → ℝ) := contDiff_archQuad.of_le le_top
    refine ContDiff.mul ?_ ?_
    · exact β.contDiff.comp (hq.comp ((contDiff_const.mul (hexp.comp hY)).sub contDiff_const))
    · exact β.contDiff.comp (hq.comp (((hexp.comp hY.neg).mul contDiff_const).sub contDiff_const))
  have hcont : Continuous ρ₀ := hsm.continuous

  set C : Set (ArchMatrix K n × (ArchMatrix K n)ᵐᵒᵖ) :=
    Metric.closedBall 1 δ ×ˢ (MulOpposite.op '' Metric.closedBall 1 δ)
  have hC : IsCompact C := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).image MulOpposite.continuous_op)
  have hcs : HasCompactSupport ρ₀ := by
    refine HasCompactSupport.intro (hE.isCompact_preimage hC) fun a ha => ?_
    by_contra h0
    obtain ⟨h1, h2⟩ := hsmall a h0
    refine ha ⟨Metric.mem_closedBall.2 ?_, ⟨archVal a⁻¹, Metric.mem_closedBall.2 ?_, rfl⟩⟩
    · rw [dist_eq_norm]; exact h1.le
    · rw [dist_eq_norm]; exact h2.le

  set I := ∫ a, ρ₀ a ∂ν
  have hI : 0 < I := hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcs hρ₀nn
    (x := 1) (by rw [hρ₀1]; exact one_ne_zero)
  refine ⟨fun a => ρ₀ a / I, fun a => div_nonneg (hρ₀nn a) hI.le, ⟨?_, ?_⟩, ?_, fun a => ?_,
    fun k hk a => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp_contMDiff (hsm.div_const I)
  · have hcs' : HasCompactSupport (fun a => ρ₀ a / I) := hcs.mono fun a ha => by
      simp only [Function.mem_support] at ha ⊢
      intro h
      exact ha (by rw [h, zero_div])
    exact hcs'.comp_left Complex.ofReal_zero
  · rw [integral_div, div_self hI.ne']
  · simp only [hρ₀def, inv_inv]
    rw [mul_comm]
  · have e1 := archQuad_conj_sub hk a
    have e2 := archQuad_conj_sub hk a⁻¹
    have e3 : (k * a * k⁻¹)⁻¹ = k * a⁻¹ * k⁻¹ := by group
    simp only [hρ₀def]
    rw [e3, e1, e2]
  · have ha' : ρ₀ a ≠ 0 := fun h => ha (by simp [h])
    obtain ⟨h1, h2⟩ := hsmall a ha'
    refine hWN (hδ₁W ?_)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    refine ⟨?_, ?_⟩
    · show dist (archVal a) 1 < δ₁
      rw [dist_eq_norm]; exact lt_of_lt_of_le h1 (min_le_left _ _)
    · show dist (MulOpposite.op (archVal a⁻¹)) (MulOpposite.op 1) < δ₁
      rw [MulOpposite.dist_op, dist_eq_norm]; exact lt_of_lt_of_le h2 (min_le_left _ _)
  · have ha' : ρ₀ a ≠ 0 := fun h => ha (by simp [h])
    obtain ⟨h1, -⟩ := hsmall a ha'
    have hmem : archVal a ∈ T := hδ₀T (by
      rw [Metric.mem_ball, dist_eq_norm]; exact lt_of_lt_of_le h1 (min_le_right _ _))
    refine ⟨⟨(expPartialHomeomorph ℝ (ArchMatrix K n)).symm (archVal a), Submodule.mem_top⟩, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rw [IsExpLieAlgebra.coe_expG]
    show archVal a = NormedSpace.exp ((expPartialHomeomorph ℝ (ArchMatrix K n)).symm (archVal a))
    rw [← coe_expPartialHomeomorph ℝ (ArchMatrix K n),
      (expPartialHomeomorph ℝ (ArchMatrix K n)).right_inv hmem]
end GroundTheory.Automorphic.AutomorphicForm
