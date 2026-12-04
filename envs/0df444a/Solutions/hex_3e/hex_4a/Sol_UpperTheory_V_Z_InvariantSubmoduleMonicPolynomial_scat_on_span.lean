-- Prove2me | solution 1 for UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial.scat_on_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:04:30.873622+00:00
-- url     : https://prove2.me/submissions/4c8f3005-3dc2-477b-a142-c9763e82d66d

import Definitions.hex_6c.hex_40.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_TruncatedCuspIrreducibility_IsOrthogonalProjectionTwoLines
import Definitions.hex_e4.hex_fc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_InductionEstimates_SpectralOperatorNorms_ScatOnSpan
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_f2.hex_aa.Thm_GroundTheory_Automorphic_CuspidalProjection_IsProperHom_map_zero
import Theorems.hex_08.hex_1d.Thm_GroundTheory_Automorphic_CuspidalProjection_ccStar_apply
import Theorems.hex_9b.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_archConv_apply
import Theorems.hex_52.hex_d1.Thm_GroundTheory_Automorphic_CuspidalSpectrum_finAvg_apply
import Theorems.hex_1a.hex_7d.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInfHom_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_af.Thm_GroundTheory_Automorphic_HarishChandra_canon_zero
import Theorems.hex_42.hex_0c.Thm_GroundTheory_Automorphic_HarishChandra_diagExp_apply
import Theorems.hex_90.hex_86.Thm_GroundTheory_Automorphic_HarishChandra_expand_zero
import Theorems.hex_24.hex_2e.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_left
import Theorems.hex_4f.hex_4f.Thm_GroundTheory_Automorphic_HarishChandra_fischer_zero_right
import Theorems.hex_08.hex_45.Thm_GroundTheory_Automorphic_HarishChandra_harishChandraEquiv_apply
import Theorems.hex_1c.hex_4b.Thm_GroundTheory_Automorphic_HarishChandra_hcEmb_X
import Theorems.hex_56.hex_36.Thm_GroundTheory_Automorphic_HarishChandra_hcProj0_apply
import Theorems.hex_5c.hex_ab.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_cons
import Theorems.hex_e4.hex_c7.Thm_GroundTheory_Automorphic_HarishChandra_iterPd_nil
import Theorems.hex_eb.hex_ae.Thm_GroundTheory_Automorphic_HarishChandra_pbw_apply
import Theorems.hex_55.hex_96.Thm_GroundTheory_Automorphic_HarishChandra_word_append
import Theorems.hex_b2.hex_31.Thm_GroundTheory_Automorphic_HarishChandra_word_cons
import Theorems.hex_20.hex_57.Thm_GroundTheory_Automorphic_HarishChandra_word_nil
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
import Theorems.hex_10.hex_a4.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_adjoint
import Theorems.hex_af.hex_04.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_left
import Theorems.hex_d3.hex_2a.Thm_GroundTheory_Automorphic_IsHilbertSchmidt_comp_right
import Theorems.hex_0f.hex_26.Thm_GroundTheory_Automorphic_IsTraceClass_adjoint
import Theorems.hex_31.hex_1d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_left
import Theorems.hex_fa.hex_9d.Thm_GroundTheory_Automorphic_IsTraceClass_comp_right
import Theorems.hex_82.hex_d8.Thm_GroundTheory_Automorphic_IsTraceClass_exists_comp
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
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
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_72.hex_ec.Thm_GroundTheory_Automorphic_UnitaryRep_directSum_apply
import Theorems.hex_37.hex_7b.Thm_GroundTheory_Automorphic_altSum_zero
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_f2.hex_d7.Thm_GroundTheory_Automorphic_ennreal_mul_le_sq_add_sq
import Theorems.hex_63.hex_7c.Thm_GroundTheory_Automorphic_enorm_inner_le
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_bf.hex_38.Thm_GroundTheory_Automorphic_hasSum_inner_comp_comm
import Theorems.hex_9b.hex_af.Thm_GroundTheory_Automorphic_hsNormSq_eq_tsum
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_7b.hex_b7.Thm_GroundTheory_Automorphic_trace_comp_comm_of_isHilbertSchmidt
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
import Theorems.hex_17.hex_07.Thm_GroundTheory_Global_coe_integerEquivAdicCompletionIntegers
import Theorems.hex_e2.hex_48.Thm_GroundTheory_Global_finiteAdeleInr_fst
import Theorems.hex_ad.hex_96.Thm_GroundTheory_Global_finiteAdeleInr_snd
import Theorems.hex_05.hex_c8.Thm_GroundTheory_Global_finiteAdeleSingleAdd_apply_self
import Theorems.hex_f4.hex_5f.Thm_GroundTheory_Global_infiniteAdeleInl_fst
import Theorems.hex_d3.hex_d5.Thm_GroundTheory_Global_infiniteAdeleInl_snd
import Theorems.hex_73.hex_db.Thm_GroundTheory_Global_infinitePlaceIncl_snd
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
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
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalProjection.ccStar_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.archConv_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.finAvg_apply
attribute [local simp] GroundTheory.Automorphic.CuspidalSpectrum.truncInfHom_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.HarishChandra.canon_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.diagExp_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.expand_zero
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_left
attribute [local simp] GroundTheory.Automorphic.HarishChandra.fischer_zero_right
attribute [local simp] GroundTheory.Automorphic.HarishChandra.harishChandraEquiv_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcEmb_X
attribute [local simp] GroundTheory.Automorphic.HarishChandra.hcProj0_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.iterPd_nil
attribute [local simp] GroundTheory.Automorphic.HarishChandra.pbw_apply
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_append
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_cons
attribute [local simp] GroundTheory.Automorphic.HarishChandra.word_nil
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
attribute [local simp] GroundTheory.Global.coe_integerEquivAdicCompletionIntegers
attribute [local simp] GroundTheory.Global.finiteAdeleInr_fst
attribute [local simp] GroundTheory.Global.finiteAdeleInr_snd
attribute [local simp] GroundTheory.Global.finiteAdeleSingleAdd_apply_self
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_fst
attribute [local simp] GroundTheory.Global.infiniteAdeleInl_snd
attribute [local simp] GroundTheory.Global.infinitePlaceIncl_snd
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a


section
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq PositivityTheory.Rg.Tf.Adel ContinuousLinearMap
open scoped InnerProductSpace
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
private theorem tc_two {A : H →L[ℂ] K} {B : K →L[ℂ] H} (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    IsTraceClass (A ∘L B) := by
  obtain ⟨V, -, -, hV⟩ := exists_polar (A ∘L B)
  let b := stdHilbertBasis ℂ K
  have h1 : IsHilbertSchmidt (adjoint A ∘L V) := hA.adjoint.comp_right V
  refine (traceNorm_le_of_adjoint_comp b hV).trans_lt ?_
  have h2 : ∑' i, ‖⟪V (b i), (A ∘L B) (b i)⟫_ℂ‖ₑ ≤ ∑' i, (‖(adjoint A ∘L V) (b i)‖ₑ ^ 2 + ‖B (b i)‖ₑ ^ 2) := by
    refine ENNReal.tsum_le_tsum fun i => ?_
    rw [comp_apply, ← adjoint_inner_left, comp_apply]
    exact (enorm_inner_le _ _).trans (ennreal_mul_le_sq_add_sq _ _)
  refine h2.trans_lt ?_
  rw [ENNReal.tsum_add, ← hsNormSq_eq_tsum b, ← hsNormSq_eq_tsum b]
  exact ENNReal.add_lt_top.2 ⟨h1, hB⟩
private theorem tr_compress (ι : K →L[ℂ] H) (π : H →L[ℂ] K) {T : H →L[ℂ] H} (hT : IsTraceClass T)
    (hP : (ι ∘L π) ∘L T = T) : IsTraceClass (π ∘L T ∘L ι) ∧ trace (π ∘L T ∘L ι) = trace T := by
  obtain ⟨S, R, hS, hR, rfl⟩ := hT.exists_comp
  have hA : IsHilbertSchmidt (π ∘L S) := hS.comp_left π
  have hB : IsHilbertSchmidt (R ∘L ι) := hR.comp_right ι
  have e : π ∘L (S ∘L R) ∘L ι = (π ∘L S) ∘L (R ∘L ι) := by ext1 x; rfl
  rw [e]
  refine ⟨tc_two hA hB, ?_⟩
  have h1 : trace ((π ∘L S) ∘L (R ∘L ι)) = trace ((R ∘L ι) ∘L (π ∘L S)) :=
     (hasSum_inner_comp_comm (stdHilbertBasis ℂ K) (stdHilbertBasis ℂ H) hA hB).tsum_eq
  have h2 : trace (R ∘L ((ι ∘L π) ∘L S)) = trace (((ι ∘L π) ∘L S) ∘L R) :=
    trace_comp_comm_of_isHilbertSchmidt hR (hS.comp_left _)
  have h4 : (R ∘L ι) ∘L (π ∘L S) = R ∘L ((ι ∘L π) ∘L S) := by ext1 x; rfl
  rw [h1, h4, h2, comp_assoc, hP]
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
private theorem sa_of {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E}
    (h : ∀ x y, ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ) : IsSelfAdjoint A :=
  isSelfAdjoint_iff_isSymmetric.2 h
private theorem sa_to {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] {A : E →L[ℂ] E}
    (h : IsSelfAdjoint A) (x y : E) : ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  isSelfAdjoint_iff_isSymmetric.1 h x y
private theorem core (hM : Main) (J : L V →ₗᵢ[ℂ] H) (J' : L W →ₗᵢ[ℂ] H) (ι : K →L[ℂ] H) (π : H →L[ℂ] K)
    (J₀ : L V →ₗᵢ[ℂ] K) (J₀' : L W →ₗᵢ[ℂ] K) (hJ : ∀ u, ι (J₀ u) = J u) (hJ' : ∀ u, ι (J₀' u) = J' u)
    (hπι : ∀ x, π (ι x) = x) (hadj : ∀ x h, ⟪ι x, h⟫_ℂ = ⟪x, π h⟫_ℂ)
    (hspan : ∀ h, (∀ u, ⟪J u, h⟫_ℂ = 0) → (∀ v, ⟪J' v, h⟫_ℂ = 0) → π h = 0)
    (shift : ∀ (t : ℝ) (u u' : L V) (v v' : L W), (∀ᵐ x : ℝ, u' x = u (x + t)) → (∀ᵐ x : ℝ, v' x = v (x + t)) →
      ⟪J u', J' v⟫_ℂ = ⟪J u, J' v'⟫_ℂ)
    (causal : ∀ (s : ℝ) (u : L V) (v : L W), (∀ᵐ x : ℝ, x ≤ s → u x = 0) → (∀ᵐ x : ℝ, x ≤ 2 * 0 - s → v x = 0) →
      ⟪J u, J' v⟫_ℂ = 0)
    (B : H →L[ℂ] H) (β : ℝ → V →L[ℂ] V) (β' : ℝ → W →L[ℂ] W) (hβ : Ker β) (hβ' : Ker β') (hu : IsUnit (symb β 0))
    (hu' : IsUnit (symb β' 0)) (hB : IsSelfAdjoint B) (hBJ : Conv J J B β) (hBJ' : Conv J' J' B β')
    (hc : ∀ (T : ℝ) (Λ : H →L[ℂ] H), 0 ≤ T → IsTrunc J J' T Λ → IsCompactOperator (Λ ∘L B ∘L (ι ∘L π))) :
    ∃ N : W ≃ₗᵢ[ℂ] V,
      (∀ (Y : H →L[ℂ] H) (β : ℝ → V →L[ℂ] V) (β' : ℝ → W →L[ℂ] W), Ker β → Ker β' → Conv J J Y β → Conv J' J' Y β' →
        ∀ w, N (symb β' 0 w) = symb β 0 (N w)) ∧
      ∀ (X Λ : H →L[ℂ] H) (κ : ℝ → V →L[ℂ] W) (T C : ℝ), Ker κ → Conv J J' X κ → X ∘L (ι ∘L π) = (ι ∘L π) ∘L X → 0 ≤ T →
        IsTrunc J J' T Λ → IsTraceClass (Λ ∘L X ∘L (ι ∘L π) ∘L Λ) →
        (∀ z : ℂ, |z.re| ≤ 1 → ‖symb κ z‖ ≤ C / (1 + |z.im|)) →
        ‖trace (Λ ∘L X ∘L (ι ∘L π) ∘L Λ) -
            (1 / 2 : ℂ) * LinearMap.trace ℂ V ((N.toLinearEquiv : W →ₗ[ℂ] V) ∘ₗ (symb κ 0 : V →ₗ[ℂ] W))‖ ≤
          Module.finrank ℂ V * C * Real.exp (-2 * T) := by
  have hadj' : ∀ x h, ⟪h, ι x⟫_ℂ = ⟪π h, x⟫_ℂ := fun x h => by
    rw [← inner_conj_symm, hadj, inner_conj_symm]
  have hii : ∀ x y, ⟪ι x, ι y⟫_ℂ = ⟪x, y⟫_ℂ := fun x y => by rw [hadj, hπι]
  have hπJ : ∀ u, π (J u) = J₀ u := fun u => by rw [← hJ, hπι]
  have hπJ' : ∀ u, π (J' u) = J₀' u := fun u => by rw [← hJ', hπι]
  have hin : ∀ u v, ⟪J₀ u, J₀' v⟫_ℂ = ⟪J u, J' v⟫_ℂ := fun u v => by rw [← hii, hJ, hJ']
  let D : Datum K V W :=
    { J := J₀
      J' := J₀'
      T₀ := 0
      B := π ∘L B ∘L ι
      β := β
      β' := β'
      span := fun h h1 h2 => by
        rw [← hπι h]
        refine hspan _ (fun u => ?_) fun u => ?_
        · rw [← hJ, hii, h1]
        · rw [← hJ', hii, h2]
      shift := fun t u u' v v' h1 h2 => by rw [hin, hin]; exact shift t u u' v v' h1 h2
      causal := fun s u v h1 h2 => by rw [hin]; exact causal s u v h1 h2
      β_ker := hβ
      β'_ker := hβ'
      β_unit := hu
      β'_unit := hu'
      B_sa := sa_of fun x y => by
        simp only [comp_apply]
        rw [← hadj', ← hadj, sa_to hB]
      B_J := fun u v h => by simp only [comp_apply]; rw [hJ, hBJ u v h, hπJ]
      B_J' := fun u v h => by simp only [comp_apply]; rw [hJ', hBJ' u v h, hπJ']
      compact := fun T Λ hT hΛ => by
        obtain ⟨s1, s2, s3⟩ := hΛ
        have s2' : ∀ x, Λ (Λ x) = Λ x := fun x => congrArg (fun A : K →L[ℂ] K => A x) s2
        have ht : IsTrunc J J' T (ι ∘L Λ ∘L π + (1 - ι ∘L π)) := by
          refine ⟨sa_of fun x y => ?_, ?_, fun h => ?_⟩
          · simp only [add_apply, sub_apply, comp_apply, one_apply_eq_self, inner_add_left, inner_add_right, inner_sub_left,
              inner_sub_right, hadj, hadj', sa_to s1]
          · ext x
            simp [hπι, s2']
          · simp only [add_apply, sub_apply, comp_apply, one_apply_eq_self]
            constructor
            · intro h0
              have h1 : Λ (π h) = 0 := by simpa [hπι] using congrArg π h0
              have h2 : h = ι (π h) := by simpa [h1, sub_eq_zero] using h0
              obtain ⟨u, v, a1, a2, a3⟩ := (s3 _).1 h1
              exact ⟨u, v, a1, a2, by rw [h2, a3, map_add, hJ, hJ']⟩
            · rintro ⟨u, v, a1, a2, rfl⟩
              have h1 := (s3 _).2 ⟨u, v, a1, a2, rfl⟩
              rw [map_add π, hπJ, hπJ', h1, map_add ι, hJ, hJ']
              simp
        have hk := ((hc T _ hT ht).comp_clm (ι ∘L Λ)).clm_comp π
        have e : ⇑(Λ ∘L (π ∘L B ∘L ι) ∘L Λ) =
            ⇑π ∘ ⇑((ι ∘L Λ ∘L π + (1 - ι ∘L π)) ∘L B ∘L ι ∘L π) ∘ ⇑(ι ∘L Λ) := by
          funext x
          simp [hπι]
        rw [e]
        exact hk }
  obtain ⟨N, hN1, hN2⟩ := hM K V W D
  refine ⟨N, fun Y b b' k k' c c' => hN1 (π ∘L Y ∘L ι) b b' k k' (fun u v h => ?_) fun u v h => ?_, ?_⟩
  · change π (Y (ι (J₀ u))) = J₀ v
    rw [hJ, c u v h, hπJ]
  · change π (Y (ι (J₀' u))) = J₀' v
    rw [hJ', c' u v h, hπJ']
  intro X Λ κ T C hκ hX hXP hT hΛ htc hb
  obtain ⟨s1, s2, s3⟩ := hΛ
  have s2' : ∀ x, Λ (Λ x) = Λ x := fun x => congrArg (fun A : H →L[ℂ] H => A x) s2
  have hXP' : ∀ x, X (ι (π x)) = ι (π (X x)) := fun x => congrArg (fun A : H →L[ℂ] H => A x) hXP
  have e1 : ∀ x, ι (π (x - Λ x)) = x - Λ x := fun x => by
    obtain ⟨u, v, -, -, a⟩ := (s3 (x - Λ x)).1 (by simp [s2'])
    rw [a, map_add, map_add, hπJ, hπJ', hJ, hJ']
  have e2 : ∀ x, Λ (ι (π x)) = ι (π (Λ x)) := fun x => by
    have a : ι (π x) - Λ (ι (π x)) = x - Λ x := by
      refine ext_inner_left ℂ fun y => ?_
      have b : ∀ z, ⟪y, z - Λ z⟫_ℂ = ⟪y - Λ y, z⟫_ℂ := fun z => by rw [inner_sub_left, inner_sub_right, sa_to s1]
      rw [b, b, hadj', ← hadj', ← e1 y, hadj, hadj, hπι]
    have a' := e1 x
    rw [map_sub, map_sub, ← a] at a'
    exact (sub_right_injective a').symm
  have e3 : ∀ x, ι (π (Λ (ι x))) = Λ (ι x) := fun x => by rw [← e2, hπι]
  have ht : IsTrunc J₀ J₀' T (π ∘L Λ ∘L ι) := by
    refine ⟨sa_of fun x y => ?_, ?_, fun h => ?_⟩
    · simp only [comp_apply]
      rw [← hadj', ← hadj, sa_to s1]
    · ext1 x
      simp only [comp_apply, e3, s2']
    · simp only [comp_apply]
      constructor
      · intro h0
        have h1 : Λ (ι h) = 0 := by rw [← e3, h0, map_zero]
        obtain ⟨u, v, a1, a2, a3⟩ := (s3 _).1 h1
        exact ⟨u, v, a1, a2, by rw [← hπι h, a3, map_add, hπJ, hπJ']⟩
      · rintro ⟨u, v, a1, a2, rfl⟩
        rw [map_add ι, hJ, hJ', (s3 _).2 ⟨u, v, a1, a2, rfl⟩, map_zero]
  obtain ⟨t1, t2⟩ := tr_compress ι π htc (by
    ext1 x
    simp only [comp_apply]
    rw [← e2, ← hXP', hπι])
  have e4 : (π ∘L Λ ∘L ι) ∘L (π ∘L X ∘L ι) ∘L (π ∘L Λ ∘L ι) = π ∘L (Λ ∘L X ∘L (ι ∘L π) ∘L Λ) ∘L ι := by
    ext1 x
    simp only [comp_apply]
    rw [← hXP', hπι]
  have := hN2 (π ∘L X ∘L ι) (π ∘L Λ ∘L ι) κ T C hκ (fun u v h => by
    change π (X (ι (J₀ u))) = J₀' v
    rw [hJ, hX u v h, hπJ']) hT ht (e4 ▸ t1) hb
  rw [e4, t2] at this
  simpa [D] using this
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
end

set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq PositivityTheory.Rg.Tf.Adel ContinuousLinearMap
open scoped InnerProductSpace
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
namespace UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
theorem _root_.solution (hM : Main) (J : L V →ₗᵢ[ℂ] H) (J' : L W →ₗᵢ[ℂ] H) (P : H →L[ℂ] H) (hP : IsOrthogonalProjectionTwoLines J J' P)
    (shift : ∀ (t : ℝ) (u u' : L V) (v v' : L W), (∀ᵐ x : ℝ, u' x = u (x + t)) → (∀ᵐ x : ℝ, v' x = v (x + t)) →
      ⟪J u', J' v⟫_ℂ = ⟪J u, J' v'⟫_ℂ)
    (causal : ∀ (s : ℝ) (u : L V) (v : L W), (∀ᵐ x : ℝ, x ≤ s → u x = 0) → (∀ᵐ x : ℝ, x ≤ 2 * 0 - s → v x = 0) →
      ⟪J u, J' v⟫_ℂ = 0)
    (B : H →L[ℂ] H) (β : ℝ → V →L[ℂ] V) (β' : ℝ → W →L[ℂ] W) (hβ : Ker β) (hβ' : Ker β') (hu : IsUnit (symb β 0))
    (hu' : IsUnit (symb β' 0)) (hB : IsSelfAdjoint B) (hBJ : Conv J J B β) (hBJ' : Conv J' J' B β')
    (hc : ∀ (T : ℝ) (Λ : H →L[ℂ] H), 0 ≤ T → IsTrunc J J' T Λ → IsCompactOperator (Λ ∘L B ∘L P)) :
    ∃ N : W ≃ₗᵢ[ℂ] V,
      (∀ (Y : H →L[ℂ] H) (β : ℝ → V →L[ℂ] V) (β' : ℝ → W →L[ℂ] W), Ker β → Ker β' → Conv J J Y β → Conv J' J' Y β' →
        ∀ w, N (symb β' 0 w) = symb β 0 (N w)) ∧
      ∀ (X Λ : H →L[ℂ] H) (κ : ℝ → V →L[ℂ] W) (T C : ℝ), Ker κ → Conv J J' X κ → X ∘L P = P ∘L X → 0 ≤ T →
        IsTrunc J J' T Λ → IsTraceClass (Λ ∘L X ∘L P ∘L Λ) →
        (∀ z : ℂ, |z.re| ≤ 1 → ‖symb κ z‖ ≤ C / (1 + |z.im|)) →
        ‖trace (Λ ∘L X ∘L P ∘L Λ) -
            (1 / 2 : ℂ) * LinearMap.trace ℂ V ((N.toLinearEquiv : W →ₗ[ℂ] V) ∘ₗ (symb κ 0 : V →ₗ[ℂ] W))‖ ≤
          Module.finrank ℂ V * C * Real.exp (-2 * T) := by
  obtain ⟨p1, p2, p3⟩ := hP
  have p2' : ∀ x, P (P x) = P x := fun x => congrArg (fun A : H →L[ℂ] H => A x) p2
  let S : Submodule ℂ H := (1 - P : H →L[ℂ] H).ker
  have hS : ∀ x, x ∈ S ↔ P x = x := fun x => by
    simp only [S, LinearMap.mem_ker, coe_coe, sub_apply, one_apply_eq_self, sub_eq_zero]
    exact eq_comm
  haveI : CompleteSpace S := (1 - P : H →L[ℂ] H).isClosed_ker.completeSpace_coe
  have fix : ∀ x, (∀ h, P h = 0 → ⟪x, h⟫_ℂ = 0) → x ∈ S := fun x hx => by
    refine (hS x).2 (ext_inner_right ℂ fun y => ?_)
    have := hx (y - P y) (by simp [p2'])
    rw [inner_sub_right, sub_eq_zero] at this
    rw [sa_to p1, this]
  have m1 : ∀ u, J u ∈ S := fun u => fix _ fun h hh => ((p3 h).1 hh).1 u
  have m2 : ∀ u, J' u ∈ S := fun u => fix _ fun h hh => ((p3 h).1 hh).2 u
  let π : H →L[ℂ] S := P.codRestrict S fun x => (hS _).2 (p2' x)
  have e : S.subtypeL ∘L π = P := by ext1 x; rfl
  have := core hM J J' S.subtypeL π ⟨J.toLinearMap.codRestrict S m1, fun u => J.norm_map u⟩
    ⟨J'.toLinearMap.codRestrict S m2, fun u => J'.norm_map u⟩ (fun _ => rfl) (fun _ => rfl)
    (fun x => Subtype.ext ((hS _).1 x.2))
    (fun x h => by
      change ⟪(x : H), h⟫_ℂ = ⟪(x : H), P h⟫_ℂ
      rw [← sa_to p1, (hS _).1 x.2])
    (fun h h1 h2 => Subtype.ext ((p3 h).2 ⟨h1, h2⟩)) shift causal B β β' hβ hβ' hu hu' hB hBJ hBJ' (by rw [e]; exact hc)
  rwa [e] at this
end UpperTheory.V.Z.InvariantSubmoduleMonicPolynomial
