-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.PB.first_half_at_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T12:03:16.977075+00:00
-- url     : https://prove2.me/submissions/e07151e7-52ca-448f-a066-f146ec4fdd5f

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_46.hex_68.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AlgebraicSquareBaseIntersectionStatement
import Definitions.hex_9a.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PtsIntegralLogNormRatEqBaseStatement
import Definitions.hex_63.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationPotentialDegreeCompatibilityStatement
import Definitions.hex_2b.hex_84.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ArithmeticIntersectionMultilinearPolarStatement
import Definitions.hex_f4.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MongeAmpereIntegralMultilinearExpansion
import Definitions.hex_53.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AnalyticSystemRegularityProperties
import Definitions.hex_ea.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsC2AtOfIsPotential
import Definitions.hex_c1.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PRFormula
import Definitions.hex_0a.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PZeroSetNull
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_cf.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_IsHomogeneousGrL
import Definitions.hex_f2.hex_59.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SquareSystemPolarVanishing
import Theorems.hex_f9.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_polar_div
import Theorems.hex_a3.hex_e5.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_polar_cons_sub
import Theorems.hex_2b.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_word_map
import Theorems.hex_7e.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pull_comb0
import Theorems.hex_e6.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_fromBase_comb
import Theorems.hex_8c.hex_08.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pull_comb1
import Theorems.hex_71.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_PB_SqAt_pts_eq_polar
import Theorems.hex_68.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_isSmoothHerm_combLine
import Theorems.hex_c8.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_metricLocal
import Theorems.hex_f7.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_resExists
import Theorems.hex_6d.hex_dc.Thm_GlobalTheory_T_algebraic_square_base_intersection
import Theorems.hex_78.hex_68.Thm_GlobalTheory_T_arithmetic_intersection_multilinear_polar
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_13.hex_95.Thm_GroundTheory_Automorphic_IsCongr_trans
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_1e.hex_d7.Thm_GroundTheory_Automorphic_LocCongr_trans
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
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
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_35.hex_64.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DegreePositive_pos_40860eca4d99
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_02.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_exists_mcPts_not_mem_mcPts_dd9f6b21ff26
import Theorems.hex_61.hex_88.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_halfInvLine_h_of_pos_2cba2ddf9fad
import Theorems.hex_be.hex_22.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagRAux_isSmoothHerm_halfInvLine_52cbab56b65e
import Theorems.hex_56.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ProjDegreePositive_pos_6be530f4ed5d
import Theorems.hex_5d.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_LogInt_logNormT_b092fe5ed6e3
import Theorems.hex_09.hex_12.Thm_P2M_GroundTheory_Heights__Heights_PlaneSliceMass_line_ae198cc5be7f
import Theorems.hex_7c.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_SectionInjectivity_deg_eq_b9c28d0b278f
import Theorems.hex_f9.hex_f8.Thm_P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
import Theorems.hex_93.hex_83.Thm_P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
import Theorems.hex_fb.hex_d7.Thm_P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
import Theorems.hex_e6.hex_45.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
import Theorems.hex_83.hex_bc.Thm_P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
import Theorems.hex_43.hex_90.Thm_P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
import Theorems.hex_4a.hex_bf.Thm_P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0a.hex_f8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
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
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddInt___apply_e3c2bd0048b0
attribute [local simp] P2M_GroundTheory_ProfCoh_galAddZ___apply_9150def5d083
attribute [local simp] P2M_GroundTheory_ProfCoh_galAdd___apply_d57b0a2a1b9a
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnityZ___apply_40a7d6b8f2a7
attribute [local simp] P2M_GroundTheory_ProfCoh_galRootsOfUnity___apply_600492b04171
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnitsZ___apply_2d4ee74d5783
attribute [local simp] P2M_GroundTheory_ProfCoh_galUnits___apply_5e27268f2c21
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.SqAt
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II →
    ∀ (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] (d : ℕ) (σ : Type) [Fintype σ]
    (SY : AnSys (d + 1) σ) (P : Ideal (MRing ι)) (Re : Realis SY P) (a₀ : σ) (ε : σ → ℤ)
    (Q : SqSys Re a₀ ε) (n : σ → ℤ), n a₀ = 0 → ∀ t, 0 < t → t ≤ Q.an.SW.t₀ →
    polar (d + 2) (Re.num II t) (fun _ a => (n a : ℝ)) = 0 ∧ ∀ k : ℕ, 1 ≤ k → 2 * k ≤ d + 2 →
      polar (d + 2) (Re.num II t) (mix (2 * k) (fun a => (ε a : ℝ)) fun a => (n a : ℝ)) =
        -∑ i ∈ Finset.range k, polar (d + 2)
          (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t))
          (Q.an.wcoef (fun a => (n a : ℝ)) k i) := by
  intro hI II hII K _ ι _ d σ _ SY P Re a₀ ε Q n hn t ht ht'
  classical
  have htY : t ≤ SY.t₀ := ht'.trans Q.an.t₀_le
  let LY : σ → HermLine ι := fun a => Re.line a t
  let LW : Option σ → HermLine Q.alg.ιW := fun o => Q.ReW.line o t
  have hsY : ∀ a, IsSmoothHerm (LY a) := fun a => Re.line_smooth a t ht htY
  have hsW : ∀ o, IsSmoothHerm (LW o) := fun o => Q.ReW.line_smooth o t ht ht'
  have hne : ∀ k, Nonempty (ι k) := by
    obtain ⟨z, hz, -⟩ := GroundTheory.Heights₂.Heights.HilbertSamuel.exists_mcPts_not_mem_mcPts Re.arith Re.R.nondeg
    intro k
    obtain ⟨i, -⟩ := hz.1 k
    exact ⟨i⟩
  have hdegpos : (Re.deg : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Re.deg_pos.ne'
  have hpol : ∀ c : Fin (d + 2) → σ → ℤ, polar (d + 2) (Re.num II t) (fun r a => (c r a : ℝ)) =
      II K ι P (d + 2) (fun r => combLine LY (c r)) / Re.deg := by
    intro c
    rw [(GlobalTheory.T.arithmetic_intersection_multilinear_polar hI.metricLocal II hII K ι σ P (d + 2) LY c Re.arith hsY).2]
    exact polar_div _ _ _ _
  let Xi : HermLine ι := combLine LY ε
  let A : HermLine ι := combLine LY n
  let X₀ : HermLine Q.alg.ιW := combLine LW (i0 ε)
  let X₁ : HermLine Q.alg.ιW := combLine LW (i1 a₀ ε)
  let A₀ : HermLine Q.alg.ιW := combLine LW (i0 n)
  have hXia : Xi.a = (combLine Re.ref ε).a := by
    funext k
    show ∑ x, ε x * (Re.line x t).a k = ∑ x, ε x * (Re.ref x).a k
    simp only [Re.line_deg]
  have hsXi : IsSmoothHerm Xi := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsY _
  have hsA : IsSmoothHerm A := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsY _
  have hs0 : IsSmoothHerm X₀ := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsW _
  have hs1 : IsSmoothHerm X₁ := GlobalTheory.CompanionTheory.Ar.Cmp.isSmoothHerm_combLine hsW _
  have hp0 : IsPullHerm (Q.alg.κ 0) (Q.alg.v 0) Xi X₀ :=
    pull_comb0 (Q.alg.block 0).1 LY LW ε fun a => Q.pull0 a t
  have hp1 : IsPullHerm (Q.alg.κ 1) (Q.alg.v 1) Xi X₁ :=
    pull_comb1 Q.alg hne LY LW a₀ ε (fun a => Q.pull0 a t) (Q.pull1 t) fun a h => Q.base a h t
  have hpA : IsPullHerm (Q.alg.κ 0) (Q.alg.v 0) A A₀ :=
    pull_comb0 (Q.alg.block 0).1 LY LW n fun a => Q.pull0 a t
  have hbase : FromBase Q.k₀ A := fromBase_comb LY a₀ n hn fun a h => Q.base a h t
  have hF := GlobalTheory.T.algebraic_square_base_intersection hI II hII K ι P d Q.k₀ _ Q.alg Xi X₀ X₁ hXia hsXi hp0 hp1 A A₀ hsA hbase hpA
  refine ⟨?_, fun k hk hk2 => ?_⟩
  · have h := hpol fun _ => n
    rw [h, hF.1, zero_div]

  have hc : ∀ k', 2 * ((Q.alg.dg k' : ℤ) - Q.alg.dh k') = -(X₀.a k' + X₁.a k') := by
    intro k'
    rw [Q.alg.deg_eq k', hp0.1, hp1.1, hXia]
  let Am : HermLine Q.alg.ιW :=
    GroundTheory.Heights₂.Heights.Inter.DiagRAux.halfInvLine X₀ X₁ (fun k' => (Q.alg.dg k' : ℤ) - Q.alg.dh k') hc
  have hAmS : IsSmoothHerm Am := GroundTheory.Heights₂.Heights.Inter.DiagRAux.isSmoothHerm_halfInvLine hs0 hs1 _ hc
  have hRat : IsRatSectionOn Q.alg.PW Am Q.alg.g Q.alg.h :=
    ⟨Q.alg.dg, Q.alg.dh, Q.alg.g_deg, Q.alg.h_deg, Q.alg.g_nmem, Q.alg.h_nmem, fun _ => rfl⟩
  have hAm : ∀ z ∈ mcPts Q.alg.PW, eval z (map (Int.castRingHom ℂ) (Q.alg.g * Q.alg.h)) ≠ 0 →
      logNormRat Am Q.alg.g Q.alg.h z = Q.alg.logNormT Xi z := by
    intro z hz hne'
    rw [map_mul, eval_mul] at hne'
    have hgz : ‖eval z (map (Int.castRingHom ℂ) Q.alg.g)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (left_ne_zero_of_mul hne')
    have hhz : ‖eval z (map (Int.castRingHom ℂ) Q.alg.h)‖ ≠ 0 :=
      norm_ne_zero_iff.2 (right_ne_zero_of_mul hne')
    have h0 := X₀.pos z hz.1
    have h1 := X₁.pos z hz.1
    have hAmz : Am.h z = (X₀.h z * X₁.h z) ^ (-(1 / 2 : ℝ)) :=
      GroundTheory.Heights₂.Heights.Inter.DiagRAux.halfInvLine_h_of_pos _ _ _ _ z hz.1
    unfold logNormRat AlgSq.logNormT
    rw [hAmz, Real.log_div (div_ne_zero hgz hhz) (Real.rpow_pos_of_pos (mul_pos h0 h1) _).ne',
      Real.log_rpow (mul_pos h0 h1), Real.log_mul h0.ne' h1.ne', hp0.2 z, hp1.2 z]
    ring
  have hkey := fun c => SqAt.pts_eq_polar hI.resExists Q ht ht' Am hAmS hRat hAm c

  let cst : (Option σ → ℤ) → Option σ → ℝ := fun f o => (f o : ℝ)
  have hc0 : ∀ c : σ → ℤ, cst (i0 c) = Q.an.pull0 fun a => (c a : ℝ) := by
    intro c
    funext o
    cases o <;> simp [cst, i0, AnSq.pull0]
  have hc1 : cst (i1 a₀ ε) = Q.an.pull1 fun a => (ε a : ℝ) := by
    funext o
    cases o with
    | none => simp [cst, i1, AnSq.pull1]
    | some a =>
      by_cases h : a = a₀ <;> simp [cst, i1, AnSq.pull1, h]
  let Wd : ℕ → Fin (d + 1) → Option σ → ℤ := fun i => word (d + 1) k i (i0 ε) (i1 a₀ ε) (i0 n)
  have hcons : ∀ (x : Option σ → ℤ) (i : ℕ),
      (Fin.cons (combLine LW x) (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW) =
        fun j => combLine LW ((Fin.cons (α := fun _ => Option σ → ℤ) x (Wd i) : Fin (d + 2) → Option σ → ℤ) j) := by
    intro x i
    have e : word (d + 1) k i X₀ X₁ A₀ = fun j => combLine LW (Wd i j) :=
      word_map (combLine LW) (d + 1) k i (i0 ε) (i1 a₀ ε) (i0 n)
    rw [e]
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp
  have hcast : ∀ (x : Option σ → ℤ) (i : ℕ),
      (fun r o => (((Fin.cons (α := fun _ => Option σ → ℤ) x (Wd i) : Fin (d + 2) → Option σ → ℤ) r o : ℤ) : ℝ)) =
        Fin.cons (α := fun _ => Option σ → ℝ) (cst x)
          (word (d + 1) k i (Q.an.pull0 fun a => (ε a : ℝ)) (Q.an.pull1 fun a => (ε a : ℝ))
            (Q.an.pull0 fun a => (n a : ℝ))) := by
    intro x i
    rw [← hc0 ε, ← hc1, ← hc0 n, word_map cst]
    funext r
    refine Fin.cases ?_ (fun j => ?_) r
    · rfl
    · rfl
  have hs : ∀ i, ptsIntegral Q.alg.PW (pot (Fin.cons X₀ (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW))
        (Q.alg.logNormT Xi) -
      ptsIntegral Q.alg.PW (pot (Fin.cons X₁ (word (d + 1) k i X₀ X₁ A₀) : Fin (d + 2) → HermLine Q.alg.ιW))
        (Q.alg.logNormT Xi) =
      (Re.deg : ℝ) * polar (d + 2) (fun w => mInt Q.an.SW.A (fun r => Q.an.SW.potT (w r) t) (Q.an.gT t))
        (Q.an.wcoef (fun a => (n a : ℝ)) k i) := by
    intro i
    rw [hcons (i0 ε) i, hcons (i1 a₀ ε) i, hkey, hkey, hcast, hcast, ← mul_sub, hc0 ε, hc1]
    unfold AnSq.wcoef
    rw [polar_cons_sub]
  have hmix : (mix (2 * k) (fun a => (ε a : ℝ)) fun a => (n a : ℝ) : Fin (d + 2) → σ → ℝ) =
      fun r a => ((mix (2 * k) ε n r : σ → ℤ) a : ℝ) := by
    funext r a
    simp only [mix]
    split_ifs <;> rfl
  have hmixL : (fun r => combLine LY ((mix (2 * k) ε n : Fin (d + 2) → σ → ℤ) r)) = mix (2 * k) Xi A := by
    funext r
    simp only [mix]
    split_ifs <;> rfl
  rw [hmix, hpol, hmixL, hF.2 k hk hk2, Finset.sum_congr rfl fun i _ => hs i, ← Finset.mul_sum]
  field_simp
end GlobalTheory.CompanionTheory.Ar.PB
