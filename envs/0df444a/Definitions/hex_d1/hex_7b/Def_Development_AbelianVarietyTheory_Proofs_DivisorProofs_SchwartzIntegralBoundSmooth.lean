-- Prove2me | Definitions.hex_d1.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralBoundSmooth
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzIntegralBoundSmooth
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T07:13:20.544626+00:00
-- url     : https://prove2.me/theorems/d17b7fa3-3adb-5d4a-8ed8-2212bd6fdbd9
-- title:
--   Schwartz Integral Bound Smooth
-- statement:
--   Definitions and structural lemmas for Schwartz Integral Bound Smooth, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzIntegralBoundSmooth.lean

import Mathlib
import Definitions.hex_df.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OnMatInfOfIsUnit
import Definitions.hex_7d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandCLMInfApply
import Definitions.hex_b1.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsArchimedeanRapidKernelOperatorFinsetSum
import Definitions.hex_60.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumNormEntriesMulLe
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_cd.hex_0d.Thm_GlobalTheory_EntryNormProductBound_sum_norm_entries_mul_le
import Theorems.hex_54.hex_e7.Thm_GlobalTheory_JSW_IsTestInf_mul
import Theorems.hex_a3.hex_83.Thm_GlobalTheory_JSW_MirCinf_sandCLMInf_apply
import Theorems.hex_56.hex_87.Thm_GlobalTheory_JSW_MirCinf_val_toGLInf
import Theorems.hex_99.hex_1d.Thm_GlobalTheory_JSW_continuous_htGL
import Theorems.hex_ff.hex_a7.Thm_GlobalTheory_JSW_htGL_inv
import Theorems.hex_15.hex_7a.Thm_GlobalTheory_JSW_htGL_pos
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_JSW_measurable_comp_GL
import Theorems.hex_32.hex_ba.Thm_GlobalTheory_JSW_measurable_dual
import Theorems.hex_40.hex_ff.Thm_GlobalTheory_JSW_norm_entry_le_htGL
import Theorems.hex_d6.hex_4f.Thm_GlobalTheory_JSW_one_le_htGL
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_LFun_Bounded_add
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_b5.hex_96.Thm_GlobalTheory_SplitWeil_HasConductor_continuous
import Theorems.hex_93.hex_70.Thm_GroundTheory_Automorphic_AdelicGLn_diagonal_apply
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_95.hex_1e.Thm_GroundTheory_Automorphic_FourierWhittaker_coe_blockGL
import Theorems.hex_aa.hex_be.Thm_GroundTheory_Automorphic_FourierWhittaker_matEquiv_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_80.hex_04.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_AdL_apply
import Theorems.hex_86.hex_49.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_Ad_one
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_61.hex_e2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_Ad
import Theorems.hex_df.hex_e1.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_bracket
import Theorems.hex_0a.hex_b2.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightDerivEnd
import Theorems.hex_52.hex_ca.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_coe_rightTranslateEnd
import Theorems.hex_b4.hex_f8.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_derivLie_apply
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
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_f7.hex_5f.Thm_GroundTheory_Automorphic_UnitaryRep_coe_restrict_apply
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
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
import Theorems.hex_10.hex_f2.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
import Theorems.hex_2f.hex_f6.Thm_P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
import Theorems.hex_22.hex_07.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
import Theorems.hex_44.hex_1d.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
import Theorems.hex_4f.hex_fd.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
import Theorems.hex_59.hex_ff.Thm_P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GroundTheory.Automorphic.AdelicGLn.diagonal_apply
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.coe_blockGL
attribute [local simp] GroundTheory.Automorphic.FourierWhittaker.matEquiv_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.AdL_apply
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.Ad_one
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_Ad
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_bracket
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightDerivEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.coe_rightTranslateEnd
attribute [local simp] GroundTheory.Automorphic.IsExpLieAlgebra.derivLie_apply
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
attribute [local simp] GroundTheory.Automorphic.UnitaryRep.coe_restrict_apply
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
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
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_07c502f74a67
attribute [local simp] P2M_GroundTheory_Automorphic_AutomorphicForm_gkModule___apply_8b9feb6314fb
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_5d0ada4687d5
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_gkModule___apply_af7e43e2c7fe
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_rightUAction___d9062316eb7b
attribute [local simp] P2M_GroundTheory_Automorphic_IsExpLieAlgebra_uAction___195cbae0e32a
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.JSW GlobalTheory.JSW.MirCinf MeasureTheory
open scoped FourierTransform ContDiff
noncomputable section
namespace GlobalTheory.JSW.MirCinf.SecFamInf
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
theorem sum_norm_mul_le' {α : Type} [NormedRing α] (a b : Matrix (Fin n) (Fin n) α) :
    ∑ i, ∑ j, ‖(a * b) i j‖ ≤ (∑ i, ∑ j, ‖a i j‖) * ∑ i, ∑ j, ‖b i j‖ := by
  first
  | exact @_root_.GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le
  | exact _root_.GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le
  | (apply _root_.GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le <;> assumption)
  | (intros; apply _root_.GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le <;> assumption)
  | (intros; apply @_root_.GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.EntryNormProductBound.sum_norm_entries_mul_le ..)
theorem norm_sandCLMInf_le (A B : Matrix (Fin n) (Fin n) (Cinf E)) :
    ‖sandCLMInf A B‖ ≤ (n : ℝ) ^ 2 * (∑ i, ∑ j, ‖A i j‖) * (∑ i, ∑ j, ‖B i j‖) := by
  have hA : 0 ≤ ∑ i, ∑ j, ‖A i j‖ := by positivity
  have hB : 0 ≤ ∑ i, ∑ j, ‖B i j‖ := by positivity
  have h0 : 0 ≤ (n : ℝ) ^ 2 * (∑ i, ∑ j, ‖A i j‖) * (∑ i, ∑ j, ‖B i j‖) := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ h0 fun x => ?_
  have h1 : 0 ≤ (n : ℝ) ^ 2 * (∑ i, ∑ j, ‖A i j‖) * (∑ i, ∑ j, ‖B i j‖) * ‖x‖ := mul_nonneg h0 (norm_nonneg _)
  have key : ∀ i j, ‖sandCLMInf A B x i j‖ ≤ (n : ℝ) ^ 2 * (∑ i, ∑ j, ‖A i j‖) * (∑ i, ∑ j, ‖B i j‖) * ‖x‖ := by
    intro i j
    rw [sandCLMInf_apply]
    have e1 : ‖(A * Matrix.of x * B) i j‖ ≤ ∑ i, ∑ j, ‖(A * Matrix.of x * B) i j‖ :=
      (Finset.single_le_sum (f := fun j => ‖(A * Matrix.of x * B) i j‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖(A * Matrix.of x * B) i j‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i))
    have e2 := sum_norm_mul_le' (A * Matrix.of x) B
    have e3 := sum_norm_mul_le' A (Matrix.of x)
    have e4 : ∑ i, ∑ j, ‖(Matrix.of x) i j‖ ≤ (n : ℝ) ^ 2 * ‖x‖ := by
      calc ∑ i, ∑ j, ‖(Matrix.of x) i j‖ ≤ ∑ _i : Fin n, ∑ _j : Fin n, ‖x‖ :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              (norm_le_pi_norm (x i) j).trans (norm_le_pi_norm x i)
        _ = _ := by simp; ring
    calc ‖(A * Matrix.of x * B) i j‖ ≤ (∑ i, ∑ j, ‖(A * Matrix.of x) i j‖) * ∑ i, ∑ j, ‖B i j‖ := e1.trans e2
      _ ≤ ((∑ i, ∑ j, ‖A i j‖) * ((n : ℝ) ^ 2 * ‖x‖)) * ∑ i, ∑ j, ‖B i j‖ :=
          mul_le_mul_of_nonneg_right (e3.trans (mul_le_mul_of_nonneg_left e4 hA)) hB
      _ = _ := by ring
  exact (pi_norm_le_iff_of_nonneg h1).2 fun i => (pi_norm_le_iff_of_nonneg h1).2 fun j => key i j
theorem sum_norm_le_of_le (A : Matrix (Fin n) (Fin n) (Cinf E)) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j w, ‖A i j w‖ ≤ c) : ∑ i, ∑ j, ‖A i j‖ ≤ (n : ℝ) ^ 2 * c := by
  calc ∑ i, ∑ j, ‖A i j‖ ≤ ∑ _i : Fin n, ∑ _j : Fin n, c :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          (pi_norm_le_iff_of_nonneg hc).2 fun w => h i j w
    _ = _ := by simp; ring
theorem measurable_sandCLMInf_apply {Y : Type} [MeasurableSpace Y] {A B : Y → Matrix (Fin n) (Fin n) (Cinf E)}
    (hA : ∀ i j, Measurable fun y => A y i j) (hB : ∀ i j, Measurable fun y => B y i j) (c : Fin n → Fin n → Cinf E) :
    Measurable fun y => sandCLMInf (A y) (B y) c := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [sandCLMInf_apply, Matrix.mul_apply, Matrix.of_apply]
  refine Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.mul ?_ (hB l j)
  exact Finset.measurable_sum _ fun k _ => (hA i k).mul measurable_const
theorem measurable_clm_evalInf {Y V : Type} [MeasurableSpace Y] [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] {f : Y → V →L[ℝ] ℝ} {w : Y → V}
    (hf : ∀ e, Measurable fun y => f y e) (hw : Measurable w) : Measurable fun y => f y (w y) := by
  have h1 : Measurable f := measurable_dual hf
  have hc : Continuous fun p : (V →L[ℝ] ℝ) × V => p.1 p.2 := isBoundedBilinearMap_apply.continuous
  exact hc.measurable.comp (h1.prodMk hw)
theorem measurable_htInf_comp {Y : Type} [MeasurableSpace Y] {γ : Y → GL (Fin n) (Cinf E)}
    (hγ : ∀ i j, Measurable fun y => (γ y : Matrix (Fin n) (Fin n) (Cinf E)) i j) :
    Measurable fun y => htInf (γ y) := by
  unfold htInf
  refine Finset.measurable_prod _ fun w _ => ?_
  exact measurable_comp_GL (F := htGL) continuous_htGL fun i j => (measurable_pi_apply w).comp (hγ i j)
theorem isOpen_isUnit_ofInf : IsOpen {x : Fin n → Fin n → Cinf E | IsUnit (Matrix.of x)} := by
  have := (isOpenEmbedding_entriesGLInf (E := E) (n := n)).isOpen_range
  convert this using 1
  ext x
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu⟩, fun ⟨u, hu⟩ => ⟨u, hu⟩⟩
theorem measurable_toGLInf_entry (i j : Fin n) :
    Measurable fun x : Fin n → Fin n → Cinf E => (toGLInf (Matrix.of x) : Matrix (Fin n) (Fin n) (Cinf E)) i j := by
  classical
  have : (fun x : Fin n → Fin n → Cinf E => (toGLInf (Matrix.of x) : Matrix (Fin n) (Fin n) (Cinf E)) i j) =
      fun x => if x ∈ {x : Fin n → Fin n → Cinf E | IsUnit (Matrix.of x)} then x i j
        else (1 : Matrix (Fin n) (Fin n) (Cinf E)) i j := by
    funext x
    by_cases h : IsUnit (Matrix.of x) <;> simp [toGLInf, h]
  rw [this]
  exact Measurable.ite isOpen_isUnit_ofInf.measurableSet (by fun_prop) measurable_const
theorem continuous_jacInf : Continuous (jacInf : Matrix (Fin n) (Fin n) (Cinf E) → ℝ) := by
  unfold jacInf
  refine continuous_finset_prod _ fun w _ => ?_
  exact (Complex.continuous_normSq.comp ((continuous_apply w).comp (continuous_id.matrix_det))).pow n
theorem one_le_htInf' (y : GL (Fin n) (Cinf E)) : 1 ≤ htInf y := by
  unfold htInf
  calc (1 : ℝ) = ∏ _w : InfinitePlace E, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun w _ => one_le_htGL _
theorem htGL_le_htInf' (y : GL (Fin n) (Cinf E)) (w : InfinitePlace E) :
    htGL (Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w) y) ≤ htInf y := by
  classical
  unfold htInf
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w)]
  refine le_mul_of_one_le_right (htGL_pos _).le ?_
  calc (1 : ℝ) = ∏ _w ∈ Finset.univ.erase w, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) fun w _ => one_le_htGL _
theorem norm_entry_le_htInf' (y : GL (Fin n) (Cinf E)) (i j : Fin n) (w : InfinitePlace E) :
    ‖(y : Matrix (Fin n) (Fin n) (Cinf E)) i j w‖ ≤ htInf y ∧
      ‖((y⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) i j w‖ ≤ htInf y := by
  set p : GL (Fin n) (Cinf E) →* GL (Fin n) ℂ :=
    Matrix.GeneralLinearGroup.map (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w)
  refine ⟨(norm_entry_le_htGL (p y) i j).trans (htGL_le_htInf' y w), ?_⟩
  have e : ((y⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) i j w =
      (((p y)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) i j := by
    rw [← map_inv]; rfl
  rw [e]
  exact (norm_entry_le_htGL _ i j).trans ((htGL_inv (p y)).le.trans (htGL_le_htInf' y w))
theorem measurable_secKInf_secEtaInf {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {X : Type} [MeasurableSpace X] (κ : X → ℂ) (τ : X → (Z × (Fin n → Fin n → Cinf E)) →L[ℝ] ℝ)
    (hκ : Measurable κ) (hτ : ∀ z, Measurable fun x => τ x z) (R : ℝ) (σ₀ : Fin n → Fin n → Cinf E)
    (L : Z →L[ℝ] (Fin n → Fin n → Cinf E)) (X₀ : Type) [MeasurableSpace X₀] (γ₀ : X₀ → GL (Fin n) (Cinf E))
    (hγ₀ : ∀ i j, Measurable fun x => (γ₀ x : Matrix (Fin n) (Fin n) (Cinf E)) i j) :
    Measurable (fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => secKInf R σ₀ κ τ (γ₀ p.1) p.2) ∧
      ∀ z, Measurable fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => secEtaInf L τ (γ₀ p.1) p.2 z := by
  letI : MeasurableSpace Z := borel Z
  haveI : BorelSpace Z := ⟨rfl⟩
  have hq : ∀ i j, Measurable fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) =>
      (γ₀ p.1 : Matrix (Fin n) (Fin n) (Cinf E)) i j :=
    fun i j => (hγ₀ i j).comp measurable_fst
  have hinv : ∀ i j, Measurable fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) =>
      (((γ₀ p.1)⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) i j := fun i j =>
    measurable_comp_GLInf
      (F := fun g : GL (Fin n) (Cinf E) => ((g⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) i j)
      (Units.continuous_coe_inv.matrix_elem i j) hq
  have hx1 : Measurable fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => p.2.1 := measurable_fst.comp measurable_snd
  have hx : ∀ i j, Measurable fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => Matrix.of p.2.1 i j :=
    fun i j => (measurable_pi_apply j).comp ((measurable_pi_apply i).comp hx1)
  have hy : Measurable fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => p.2.2 := measurable_snd.comp measurable_snd
  have hτy : ∀ e, Measurable fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => τ p.2.2 e := fun e => (hτ e).comp hy
  refine ⟨?_, fun z => ?_⟩
  · unfold secKInf
    refine Measurable.ite ?_ ?_ measurable_const
    · have e : {p : X₀ × ((Fin n → Fin n → Cinf E) × X) | IsUnit (Matrix.of p.2.1) ∧
          htInf (toGLInf (Matrix.of p.2.1)) ≤ R * htInf (γ₀ p.1)} =
          (fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => p.2.1) ⁻¹' {x | IsUnit (Matrix.of x)} ∩
          {p | htInf (toGLInf (Matrix.of p.2.1)) ≤ R * htInf (γ₀ p.1)} := by
        ext p; simp
      rw [e]
      refine (isOpen_isUnit_ofInf.measurableSet.preimage hx1).inter (measurableSet_le ?_ ?_)
      · exact measurable_htInf_comp (γ := fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => toGLInf (Matrix.of p.2.1))
          (fun i j => (measurable_toGLInf_entry i j).comp hx1)
      · exact (measurable_htInf_comp hq).const_mul R
    · refine Measurable.mul (Measurable.mul ?_ (hκ.comp hy)) ?_
      · exact measurable_comp_GLInf
          (F := fun g : GL (Fin n) (Cinf E) =>
            ((jacInf ((g⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) : ℝ) : ℂ))
          (Complex.continuous_ofReal.comp (continuous_jacInf.comp Units.continuous_coe_inv)) hq
      · exact (continuous_subtype_val.comp Real.continuous_fourierChar).measurable.comp
          (measurable_clm_evalInf hτy (measurable_const.prodMk (measurable_sandCLMInf_apply hinv hx σ₀)))
  · have e : (fun p : X₀ × ((Fin n → Fin n → Cinf E) × X) => secEtaInf L τ (γ₀ p.1) p.2 z) = fun p =>
        τ p.2.2 (z, sandCLMInf (((γ₀ p.1)⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E))
          (Matrix.of p.2.1) (L z)) := by
      funext p; rfl
    rw [e]
    exact measurable_clm_evalInf hτy (measurable_const.prodMk (measurable_sandCLMInf_apply hinv hx (L z)))
theorem jacInf_inv_le (q : GL (Fin n) (Cinf E)) :
    jacInf ((q⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) ≤
      ((((n.factorial : ℝ) * htInf q ^ n) ^ 2) ^ n) ^ Fintype.card (InfinitePlace E) := by
  unfold jacInf
  rw [← Finset.card_univ, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun w _ => pow_nonneg (Complex.normSq_nonneg _) _) fun w _ => ?_
  set M := ((q⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) with hM
  have hdw : M.det w = ((Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w).mapMatrix M).det :=
    RingHom.map_det (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w) M
  have hdet : ‖M.det w‖ ≤ n.factorial * htInf q ^ n := by
    rw [hdw]
    have := Matrix.det_le (abv := NormedField.toAbsoluteValue ℂ)
      (A := (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) w).mapMatrix M) (x := htInf q)
      (fun i j => (norm_entry_le_htInf' q i j w).2)
    rw [Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  refine pow_le_pow_left₀ (Complex.normSq_nonneg _) ?_ n
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_pow_left₀ (norm_nonneg _) hdet 2
theorem secKInf_moment_le {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {X : Type} (κ : X → ℂ)
    (τ : X → (Z × (Fin n → Fin n → Cinf E)) →L[ℝ] ℝ) (R : ℝ) (σ₀ : Fin n → Fin n → Cinf E)
    (L : Z →L[ℝ] (Fin n → Fin n → Cinf E)) (N : ℕ) (q : GL (Fin n) (Cinf E)) (p : (Fin n → Fin n → Cinf E) × X) :
    ‖secKInf R σ₀ κ τ q p‖ * (htInf (toGLInf (Matrix.of p.1)) * (1 + ‖secEtaInf L τ q p‖)) ^ N ≤
      (Metric.closedBall (0 : Fin n → Fin n → Cinf E) (|R| * htInf q)).indicator
        (fun _ => ((((n.factorial : ℝ) * htInf q ^ n) ^ 2) ^ n) ^ Fintype.card (InfinitePlace E) *
          ((|R| * (1 + (n : ℝ) ^ 6 * |R| * ‖L‖)) * htInf q ^ 3) ^ N) p.1 *
        (‖κ p.2‖ * (1 + ‖τ p.2‖) ^ N) := by
  have hh1 := one_le_htInf' q
  have hh0 : 0 ≤ htInf q := by linarith
  have hK0 : 0 ≤ ((((n.factorial : ℝ) * htInf q ^ n) ^ 2) ^ n) ^ Fintype.card (InfinitePlace E) *
      ((|R| * (1 + (n : ℝ) ^ 6 * |R| * ‖L‖)) * htInf q ^ 3) ^ N := by
    have : 0 ≤ |R| * (1 + (n : ℝ) ^ 6 * |R| * ‖L‖) := by positivity
    exact mul_nonneg (pow_nonneg (pow_nonneg (sq_nonneg _) _) _)
      (pow_nonneg (mul_nonneg this (pow_nonneg hh0 _)) _)
  by_cases hc : IsUnit (Matrix.of p.1) ∧ htInf (toGLInf (Matrix.of p.1)) ≤ R * htInf q
  · obtain ⟨hu, hle⟩ := hc
    have hg1 := one_le_htInf' (toGLInf (Matrix.of p.1))
    have hR : 0 ≤ R := by
      by_contra hR
      push_neg at hR
      nlinarith
    have habs : |R| = R := abs_of_nonneg hR
    have hval : (toGLInf (Matrix.of p.1) : Matrix (Fin n) (Fin n) (Cinf E)) = Matrix.of p.1 := val_toGLInf hu
    have hent : ∀ i j w, ‖p.1 i j w‖ ≤ R * htInf q := by
      intro i j w
      have := (norm_entry_le_htInf' (toGLInf (Matrix.of p.1)) i j w).1
      rw [hval] at this
      exact this.trans hle
    have hRh : 0 ≤ R * htInf q := mul_nonneg hR hh0
    have hball : p.1 ∈ Metric.closedBall (0 : Fin n → Fin n → Cinf E) (|R| * htInf q) := by
      rw [mem_closedBall_zero_iff, habs]
      exact (pi_norm_le_iff_of_nonneg hRh).2 fun i => (pi_norm_le_iff_of_nonneg hRh).2 fun j =>
        (pi_norm_le_iff_of_nonneg hRh).2 fun w => hent i j w
    rw [Set.indicator_of_mem hball]
    set D := jacInf ((q⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) with hDdef
    have hD0 : 0 ≤ D := Finset.prod_nonneg fun w _ => pow_nonneg (Complex.normSq_nonneg _) _
    have hK : ‖secKInf R σ₀ κ τ q p‖ = D * ‖κ p.2‖ := by
      simp only [secKInf, if_pos (And.intro hu hle), norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs]
      rw [abs_of_nonneg hD0]
    have hD : D ≤ ((((n.factorial : ℝ) * htInf q ^ n) ^ 2) ^ n) ^ Fintype.card (InfinitePlace E) :=
      jacInf_inv_le q
    set s := sandCLMInf ((q⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) (Matrix.of p.1)
    have hs : ‖s‖ ≤ (n : ℝ) ^ 6 * R * htInf q ^ 2 := by
      refine (norm_sandCLMInf_le _ _).trans ?_
      have e1 := sum_norm_le_of_le ((q⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) hh0
        (fun i j w => (norm_entry_le_htInf' q i j w).2)
      have e2 := sum_norm_le_of_le (Matrix.of p.1) hRh hent
      have e0 : 0 ≤ ∑ i, ∑ j, ‖((q⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) i j‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have e3 : 0 ≤ ∑ i, ∑ j, ‖(Matrix.of p.1) i j‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hn : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
      calc (n : ℝ) ^ 2 * (∑ i, ∑ j, ‖((q⁻¹ : GL (Fin n) (Cinf E)) : Matrix (Fin n) (Fin n) (Cinf E)) i j‖) *
            (∑ i, ∑ j, ‖(Matrix.of p.1) i j‖)
          ≤ (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 * htInf q) * ((n : ℝ) ^ 2 * (R * htInf q)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left e1 hn) e2 e3 (mul_nonneg hn (mul_nonneg hn hh0))
        _ = _ := by ring
    have hη : ‖secEtaInf L τ q p‖ ≤ ‖τ p.2‖ * (1 + ‖s‖ * ‖L‖) := by
      unfold secEtaInf
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      rw [ContinuousLinearMap.opNorm_prod, Prod.norm_def]
      refine max_le ?_ ?_
      · have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Z)
        have : 0 ≤ ‖s‖ * ‖L‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        linarith
      · have := ContinuousLinearMap.opNorm_comp_le s L
        linarith
    set t := ‖τ p.2‖
    set ℓ := ‖L‖
    set h := htInf q
    have ht0 : 0 ≤ t := norm_nonneg _
    have hl0 : 0 ≤ ℓ := norm_nonneg _
    have hc0 : 0 ≤ (n : ℝ) ^ 6 * R * ℓ := by positivity
    have hsl : ‖s‖ * ℓ ≤ (n : ℝ) ^ 6 * R * ℓ * h ^ 2 := by
      calc ‖s‖ * ℓ ≤ ((n : ℝ) ^ 6 * R * h ^ 2) * ℓ := mul_le_mul_of_nonneg_right hs hl0
        _ = _ := by ring
    have hbase : htInf (toGLInf (Matrix.of p.1)) * (1 + ‖secEtaInf L τ q p‖) ≤
        (|R| * (1 + (n : ℝ) ^ 6 * |R| * ℓ)) * h ^ 3 * (1 + t) := by
      rw [habs]
      have h2 : 1 ≤ h ^ 2 := one_le_pow₀ hh1
      have a1 : 1 + ‖secEtaInf L τ q p‖ ≤ (1 + t) * ((1 + (n : ℝ) ^ 6 * R * ℓ) * h ^ 2) := by
        have b1 : 1 + ‖secEtaInf L τ q p‖ ≤ 1 + t * (1 + (n : ℝ) ^ 6 * R * ℓ * h ^ 2) := by
          have := mul_le_mul_of_nonneg_left (add_le_add_left hsl 1) ht0
          linarith
        have b2 : 1 + (n : ℝ) ^ 6 * R * ℓ * h ^ 2 ≤ (1 + (n : ℝ) ^ 6 * R * ℓ) * h ^ 2 := by nlinarith
        have b3 : 1 ≤ (1 + (n : ℝ) ^ 6 * R * ℓ) * h ^ 2 := by nlinarith
        nlinarith
      have a0 : 0 ≤ 1 + ‖secEtaInf L τ q p‖ := by positivity
      calc htInf (toGLInf (Matrix.of p.1)) * (1 + ‖secEtaInf L τ q p‖)
          ≤ (R * h) * ((1 + t) * ((1 + (n : ℝ) ^ 6 * R * ℓ) * h ^ 2)) :=
            mul_le_mul hle a1 a0 (by nlinarith)
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ (mul_nonneg (htInf_pos' _).le (by positivity)) hbase N
    rw [mul_pow _ (1 + t)] at hpow
    rw [hK]
    have k0 : 0 ≤ ‖κ p.2‖ := norm_nonneg _
    calc D * ‖κ p.2‖ * (htInf (toGLInf (Matrix.of p.1)) * (1 + ‖secEtaInf L τ q p‖)) ^ N
        ≤ ((((n.factorial : ℝ) * h ^ n) ^ 2) ^ n) ^ Fintype.card (InfinitePlace E) * ‖κ p.2‖ *
            (((|R| * (1 + (n : ℝ) ^ 6 * |R| * ℓ)) * h ^ 3) ^ N * (1 + t) ^ N) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hD k0) hpow
            (pow_nonneg (mul_nonneg (htInf_pos' _).le (by positivity)) _) (mul_nonneg (hD0.trans hD) k0)
      _ = _ := by ring
  · have : secKInf R σ₀ κ τ q p = 0 := by simp only [secKInf, if_neg hc]
    rw [this, norm_zero, zero_mul]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => hK0) _) (by positivity)
theorem isRapidFamInf_secKInf : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (Z : Type) [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] (X : Type) [MeasurableSpace X] (ν : Measure X) [SFinite ν] (κ : X → ℂ)
    (τ : X → (Z × (Fin n → Fin n → Cinf E)) →L[ℝ] ℝ), Measurable κ → (∀ z, Measurable fun x => τ x z) →
    (∀ N : ℕ, Integrable (fun x => ‖κ x‖ * (1 + ‖τ x‖) ^ N) ν) → ∀ (R : ℝ) (σ₀ : Fin n → Fin n → Cinf E)
    (L : Z →L[ℝ] (Fin n → Fin n → Cinf E)), IsRapidFamInf ((volume : Measure (Fin n → Fin n → Cinf E)).prod ν)
      (secKInf R σ₀ κ τ) (fun p => toGLInf (Matrix.of p.1)) (secEtaInf L τ) := by
  intro E _ _ n Z _ _ _ X _ ν _ κ τ hκ hτ hint R σ₀ L
  have hγ : ∀ i j, Measurable fun p : (Fin n → Fin n → Cinf E) × X =>
      (toGLInf (Matrix.of p.1) : Matrix (Fin n) (Fin n) (Cinf E)) i j :=
    fun i j => (measurable_toGLInf_entry i j).comp measurable_fst
  refine ⟨hγ, fun X₀ _ γ₀ hγ₀ => measurable_secKInf_secEtaInf κ τ hκ hτ R σ₀ L X₀ γ₀ hγ₀, fun N => ?_⟩
  refine ⟨(n.factorial : ℝ) ^ (2 * n * Fintype.card (InfinitePlace E)) *
      (|R| * (1 + (n : ℝ) ^ 6 * |R| * ‖L‖)) ^ N *
      |R| ^ Module.finrank ℝ (Fin n → Fin n → Cinf E) *
      (volume : Measure (Fin n → Fin n → Cinf E)).real (Metric.ball 0 1) * ∫ y, ‖κ y‖ * (1 + ‖τ y‖) ^ N ∂ν,
    n * 2 * n * Fintype.card (InfinitePlace E) + 3 * N + Module.finrank ℝ (Fin n → Fin n → Cinf E), fun q => ?_⟩
  have hm := measurable_secKInf_secEtaInf κ τ hκ hτ R σ₀ L Unit (fun _ => q) (fun _ _ => measurable_const)
  have hu : Measurable fun p : (Fin n → Fin n → Cinf E) × X => (((), p) : Unit × ((Fin n → Fin n → Cinf E) × X)) :=
    measurable_const.prodMk measurable_id
  have hk : Measurable (secKInf R σ₀ κ τ q) := hm.1.comp hu
  have hη : Measurable (secEtaInf L τ q) := measurable_dual fun z => (hm.2 z).comp hu
  have hg : Measurable fun p : (Fin n → Fin n → Cinf E) × X => htInf (toGLInf (Matrix.of p.1)) :=
    measurable_htInf_comp hγ
  have hF : Measurable fun p : (Fin n → Fin n → Cinf E) × X =>
      ‖secKInf R σ₀ κ τ q p‖ * (htInf (toGLInf (Matrix.of p.1)) * (1 + ‖secEtaInf L τ q p‖)) ^ N :=
    hk.norm.mul ((hg.mul (measurable_const.add hη.norm)).pow_const N)
  have h0 : ∀ p : (Fin n → Fin n → Cinf E) × X,
      0 ≤ ‖secKInf R σ₀ κ τ q p‖ * (htInf (toGLInf (Matrix.of p.1)) * (1 + ‖secEtaInf L τ q p‖)) ^ N := fun p =>
    mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg (htInf_pos' _).le (by positivity)) _)
  have hbd := secKInf_moment_le κ τ R σ₀ L N q
  have hr : 0 ≤ |R| * htInf q := mul_nonneg (abs_nonneg _) (htInf_pos' _).le
  set K := ((((n.factorial : ℝ) * htInf q ^ n) ^ 2) ^ n) ^ Fintype.card (InfinitePlace E) *
    ((|R| * (1 + (n : ℝ) ^ 6 * |R| * ‖L‖)) * htInf q ^ 3) ^ N with hK
  have hB : Integrable (fun p : (Fin n → Fin n → Cinf E) × X =>
      (Metric.closedBall (0 : Fin n → Fin n → Cinf E) (|R| * htInf q)).indicator (fun _ => K) p.1 *
        (‖κ p.2‖ * (1 + ‖τ p.2‖) ^ N)) ((volume : Measure (Fin n → Fin n → Cinf E)).prod ν) :=
    Integrable.mul_prod ((integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)) (hint N)
  refine ⟨hB.mono' hF.aestronglyMeasurable (ae_of_all _ fun p => ?_), ?_⟩
  · rw [Real.norm_eq_abs, abs_of_nonneg (h0 p)]
    exact hbd p
  · refine (integral_mono_of_nonneg (ae_of_all _ h0) hB (ae_of_all _ hbd)).trans (le_of_eq ?_)
    rw [integral_prod_mul ((Metric.closedBall (0 : Fin n → Fin n → Cinf E) (|R| * htInf q)).indicator fun _ => K)
      (fun y => ‖κ y‖ * (1 + ‖τ y‖) ^ N), integral_indicator_const _ measurableSet_closedBall, smul_eq_mul]
    simp only [Measure.real, Measure.addHaar_closedBall _ _ hr, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ (|R| * htInf q) ^ Module.finrank ℝ (Fin n → Fin n → Cinf E)), hK]
    simp only [mul_pow, ← pow_mul, pow_add]
    ring
example : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (Z : Type) [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] (X : Type) [MeasurableSpace X] (ν : Measure X) [SFinite ν] (κ : X → ℂ)
    (τ : X → (Z × (Fin n → Fin n → Cinf E)) →L[ℝ] ℝ), Measurable κ → (∀ z, Measurable fun x => τ x z) →
    (∀ N : ℕ, Integrable (fun x => ‖κ x‖ * (1 + ‖τ x‖) ^ N) ν) → ∀ (R : ℝ) (σ₀ : Fin n → Fin n → Cinf E)
    (L : Z →L[ℝ] (Fin n → Fin n → Cinf E)), IsRapidFamInf ((volume : Measure (Fin n → Fin n → Cinf E)).prod ν)
      (secKInf R σ₀ κ τ) (fun p => toGLInf (Matrix.of p.1)) (secEtaInf L τ) := isRapidFamInf_secKInf
end GlobalTheory.JSW.MirCinf.SecFamInf


