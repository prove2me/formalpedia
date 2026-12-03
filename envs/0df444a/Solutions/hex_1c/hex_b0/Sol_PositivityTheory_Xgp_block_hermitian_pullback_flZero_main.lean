-- Prove2me | solution 1 for PositivityTheory.Xgp.block_hermitian_pullback.flZero_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T06:59:22.800086+00:00
-- url     : https://prove2.me/submissions/7768c7a7-ff58-44f9-b450-581aec2cfce4

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_64.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FormPolyIsHomogeneousAndEval
import Definitions.hex_e9.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_KillNoneFormPoly
import Definitions.hex_42.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagHeightPolynomialWeightForm
import Definitions.hex_50.hex_84.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFlArith
import Definitions.hex_4e.hex_f9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHFlProdLinear
import Definitions.hex_b1.hex_c0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_IsBlockMapOmitV
import Theorems.hex_22.hex_a7.Thm_PositivityTheory_Xgp_block_hermitian_pullback_FlZero_isBlockMap_omitV
import Theorems.hex_3c.hex_eb.Thm_PositivityTheory_Xgp_block_hermitian_pullback_FlZero_isPullHerm_fs
import Theorems.hex_80.hex_b5.Thm_PositivityTheory_Xgp_block_hermitian_pullback_FlZero_fs_zero_tensor
import Theorems.hex_84.hex_18.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlLines_deg_abel_smul
import Theorems.hex_a6.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_PB_FlLines_formPoly_eq_toWt
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_7d.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_PB_eval_toWt_gap
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
import Theorems.hex_8d.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_AddBlockBridge_proof_0f55500440ab
import Theorems.hex_0e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AffineChartTrdeg_proof_d2fd3db9293e
import Theorems.hex_5d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_BlockImage_proof_c9ac903e5a49
import Theorems.hex_47.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_BlockSurjectivity_proof_ed86d47a4688
import Theorems.hex_0e.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_BoundedMonomials_proof_7c784f48e4b3
import Theorems.hex_68.hex_02.Thm_P2M_GroundTheory_Heights__Heights_ChartCrossRatio_proof_6ef80343ab6c
import Theorems.hex_ec.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_ChartDenominatorAlt_proof_5da06b6208a9
import Theorems.hex_b0.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_ChartFormsAlt_proof_20f45a120250
import Theorems.hex_c6.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ChartLatNmSection_proof_21d0e7e6fb98
import Theorems.hex_ad.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_ChartLatSection_proof_a1a554adc1f2
import Theorems.hex_e6.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChartMetric_proof_7fe3e6ffea8d
import Theorems.hex_a9.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_ChartPrimality_proof_d40fadf0cfb9
import Theorems.hex_53.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_ChartRingDescription_proof_2ced52265063
import Theorems.hex_18.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_ChartVanishing_proof_d8577fbfa970
import Theorems.hex_a5.hex_04.Thm_P2M_GroundTheory_Heights__Heights_ChowFormBirational_proof_0e59d74b380d
import Theorems.hex_8a.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_ChowFormExists_proof_9f7a68bbdf98
import Theorems.hex_a6.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_ChowFormMultiHomog_proof_0a9ffdd46c66
import Theorems.hex_30.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_ChowFormSection_proof_5b1b05e34c1e
import Theorems.hex_92.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_ConeDimComponent_proof_3c289e5b675c
import Theorems.hex_df.hex_71.Thm_P2M_GroundTheory_Heights__Heights_ConeDimOfChowForm_proof_4902a506838c
import Theorems.hex_a8.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_ConePointsConverse_proof_7beb38a4e1e1
import Theorems.hex_6b.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_ConePoints_proof_cf6adf4458b3
import Theorems.hex_dd.hex_36.Thm_P2M_GroundTheory_Heights__Heights_ConeTrdeg_proof_69ca55d428ae
import Theorems.hex_82.hex_08.Thm_P2M_GroundTheory_Heights__Heights_CoordConeArithVar_proof_c88814975c4f
import Theorems.hex_e3.hex_55.Thm_P2M_GroundTheory_Heights__Heights_DualBasisExists_proof_77e67ff47494
import Theorems.hex_c8.hex_52.Thm_P2M_GroundTheory_Heights__Heights_ExtensionDimension_proof_eaf511157b59
import Theorems.hex_90.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_FGNullstellensatz_proof_bfbcefa7fcd9
import Theorems.hex_e6.hex_da.Thm_P2M_GroundTheory_Heights__Heights_FibreCompDimZ_proof_65597af90fd0
import Theorems.hex_71.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FibrePoints_proof_790197ee5e1c
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRegular_proof_e9bfb864d7e9
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_84.hex_06.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyShift_proof_788f8a1a83b2
import Theorems.hex_b0.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_EventuallyPolyUnique_proof_e0340555c578
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_25.hex_c8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_GradedFinite_proof_4a0254b94345
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbAddBlock_proof_430964d65828
import Theorems.hex_fc.hex_48.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbDegreeBound_proof_bc085c65b8cd
import Theorems.hex_76.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbExactDivide_proof_2cb040962af2
import Theorems.hex_ce.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_HilbIrrelevantZero_proof_ecf8ad090624
import Theorems.hex_38.hex_76.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumAdd_proof_059e7dc472f4
import Theorems.hex_92.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBaseChange_proof_a61ca187712b
import Theorems.hex_c5.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumBase_proof_7031e1a11260
import Theorems.hex_f8.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumSymm_proof_70e6ef43d2f0
import Theorems.hex_b6.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumUnique_proof_a93d885aebf6
import Theorems.hex_a2.hex_00.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_IntNumZeroSlot_proof_c5f44b3a0cb0
import Theorems.hex_ec.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MixedDiffConst_proof_3f3db06eb8f6
import Theorems.hex_a8.hex_46.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_MultEqualsCoeff_proof_7c9b0279ef2d
import Theorems.hex_9f.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_key_d10b44fcabab
import Theorems.hex_70.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PFContracted_proof_c7e248874611
import Theorems.hex_99.hex_19.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PolyOfDiffs_proof_8e68944cb141
import Theorems.hex_1e.hex_02.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_PrimeFiltration_proof_ad209974f87b
import Theorems.hex_1d.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProductWithProjectiveSpace_proof_878b39cc99c3
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659
import Theorems.hex_0a.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameHilbFn_proof_75a7cbad319e
import Theorems.hex_2d.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameIntNum_proof_50f5ecdcc75d
import Theorems.hex_eb.hex_07.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiHomog_proof_0a47e7848016
import Theorems.hex_04.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RenameMultiProjPrime_proof_175cae7f6f64
import Theorems.hex_a9.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_SplitRelDeg_proof_9b289c5f4e63
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_e6.hex_77.Thm_P2M_GroundTheory_Heights__Heights_GeometricArithmeticNumbers_proof_38982a8fd0ce
import Theorems.hex_5d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HadamardGramBound_proof_e888534874b1
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_d6.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HomogGeneratorsExist_proof_a5c999dabf98
import Theorems.hex_65.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_IdealIndexPlaces_proof_dfec9ab124c3
import Theorems.hex_99.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IncIdealBelow_proof_347cc2a95877
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_09.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IncidenceZeroLocus_proof_d2bcebd65e98
import Theorems.hex_9e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_proof_c3395fbafb47
import Theorems.hex_b0.hex_65.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagPivotAlgIndep_proof_44ea948c3225
import Theorems.hex_78.hex_b7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_FlagPivotIdentity_proof_2cf7cdf673c3
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_a1.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LatticeLineExists_proof_e05e923cf719
import Theorems.hex_17.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LatticePacking_proof_d694c453e837
import Theorems.hex_32.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LatticePointCount_proof_b7aa27ceaf98
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_a4.hex_30.Thm_P2M_GroundTheory_Heights__Heights_LineIdealDual_proof_47ff3c513dc1
import Theorems.hex_9d.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_proof_f8c994b2caa3
import Theorems.hex_d6.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_trdeg_int_adjoin_8d447366e02f
import Theorems.hex_0d.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagArithVar_trdeg_int_eq_rat_7b6efab1639e
import Theorems.hex_29.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagHeightMultilinear_I_fsHerm_sum_c920ea789a43
import Theorems.hex_d3.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FlagRatioTrdeg_proof_5bb56f385632
import Theorems.hex_dd.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HFlProdLinear_proof_64f9c94d5b0c
import Theorems.hex_1d.hex_24.Thm_P2M_GroundTheory_Heights__Heights_MinimalPrimeHomog_proof_bf27ffa11a53
import Theorems.hex_1b.hex_d5.Thm_P2M_GroundTheory_Heights__Heights_MonomialMapNorm_proof_092e0f3b512a
import Theorems.hex_40.hex_88.Thm_P2M_GroundTheory_Heights__Heights_MonomialMap_proof_bbfb667d17d0
import Theorems.hex_07.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_AssociatedMultiHomogPrime_proof_749a219c930b
import Theorems.hex_57.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlockAdjoinPrime_proof_5bce0e875870
import Theorems.hex_f2.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ColonMultiHomog_proof_89514dc80a8c
import Theorems.hex_9c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumberLE_proof_387d54420c16
import Theorems.hex_26.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_ConservationOfNumber_proof_6bf074de633c
import Theorems.hex_79.hex_b0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutByForm_proof_b44260dcf444
import Theorems.hex_54.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_CutPieces_proof_0d2ae38a67a0
import Theorems.hex_12.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTClosure_proof_64088810f424
import Theorems.hex_13.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTEventuallyConst_proof_42eb709a2798
import Theorems.hex_1d.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DegLTOfUnitSteps_proof_41122ca94b7b
import Theorems.hex_f9.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DiffStepExpansion_proof_58c438165979
import Theorems.hex_e8.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DimStrictDrop_proof_15777780f510
import Theorems.hex_09.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_EventualValueFacts_proof_11bc4474d04d
import Theorems.hex_11.hex_72.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepHilb_proof_9860939069fd
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FiltrationStepLength_proof_86d6f2aa590e
import Theorems.hex_88.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericCycleCorresp_proof_721ec022f47c
import Theorems.hex_d5.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericPieceRank_proof_7cb93377162e
import Theorems.hex_ad.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceFree_proof_1de8e556616d
import Theorems.hex_8f.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedPieceQuot_proof_ce5357543371
import Theorems.hex_a3.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbDegBound_proof_217df29a6fd6
import Theorems.hex_79.hex_05.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnCut_proof_a651fe2909d2
import Theorems.hex_51.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_HilbFnVanishBlock_proof_30f55825ab61
import Theorems.hex_5e.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumAssoc_proof_dc97b3a45d1b
import Theorems.hex_5e.hex_88.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumOfFiltration_proof_3beeaac7352f
import Theorems.hex_88.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumPoint_proof_19b16af12153
import Theorems.hex_a3.hex_99.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_IntNumVanish_proof_7f139f099c8c
import Theorems.hex_ca.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MixedDiffLinear_proof_c8fa9d60a210
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53
import Theorems.hex_62.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultiHomogPrimeCriterion_proof_5052a3ab7930
import Theorems.hex_21.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PrimeFiltration_proof_b2d01b14f6ac
import Theorems.hex_c6.hex_16.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_RelevantDimGe_proof_edf5b5ec95d4
import Theorems.hex_94.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialCycleEval_proof_017382fa96cd
import Theorems.hex_23.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialDimBound_proof_548075edbce9
import Theorems.hex_27.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealCorresp_proof_bd738eb41ba7
import Theorems.hex_77.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealMultiHomog_proof_41306882bd1b
import Theorems.hex_79.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialIdealSurj_proof_5a2bf0b15861
import Theorems.hex_32.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialMultAt_proof_48501fc8ffc0
import Theorems.hex_70.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SpecialPieceRank_proof_72f9ec9b0a7a
import Theorems.hex_07.hex_32.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_TopDimMinimal_proof_02dfc18e0d04
import Theorems.hex_09.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_OneBlockModel_proof_dbba04e4af05
import Theorems.hex_02.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_OneBlockPoints_proof_635331ed52de
import Theorems.hex_1b.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_OneBlockStandard_proof_86583f6dbece
import Theorems.hex_a5.hex_64.Thm_P2M_GroundTheory_Heights__Heights_OrdPolynomialLocalization_proof_d5922d801c8e
import Theorems.hex_b1.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_PlurisubharmonicMetric_proof_de6730ae6bdf
import Theorems.hex_64.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_PointHeightDegree_proof_7e9af8e52ee3
import Theorems.hex_93.hex_91.Thm_P2M_GroundTheory_Heights__Heights_ProjNullstellensatz_proof_e8c42df3799a
import Theorems.hex_2a.hex_67.Thm_P2M_GroundTheory_Heights__Heights_ReadsMul_proof_58b9d991dba4
import Theorems.hex_5c.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_SectionCycle_proof_3828a064ad7c
import Theorems.hex_21.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_SectionInjectivity_proof_6840946bc339
import Theorems.hex_8b.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_SectionNorm_proof_feadc2837ee9
import Theorems.hex_60.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_SectionOrder_proof_bddbab880594
import Theorems.hex_f4.hex_49.Thm_P2M_GroundTheory_Heights__Heights_SectionSmall_proof_2216872fd496
import Theorems.hex_a3.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_SmallSections_proof_c35f9e518aa3
import Theorems.hex_8a.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_SpanningAtDominantWeight_proof_b383ce6a628c
import Theorems.hex_c8.hex_19.Thm_P2M_GroundTheory_Heights__Heights_SupNormEquality_proof_85d812e34c8f
import Theorems.hex_0c.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Targets_ImageCoord_proof_ddd24dd5c8df
import Theorems.hex_d1.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartDomain_proof_21ce6d6c2573
import Theorems.hex_78.hex_25.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChartTorsion_proof_5ea1ab7636cd
import Theorems.hex_80.hex_28.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormFormGeneric_proof_fa4fec175ea3
import Theorems.hex_69.hex_e9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowNormForm_proof_f6470eb724c4
import Theorems.hex_b3.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDegree_proof_68e50720dc8e
import Theorems.hex_43.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ChowSecDvd_proof_c26640242149
import Theorems.hex_26.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Vertical_CodimOnePrimeAvoid_proof_831a604c3c86
import Theorems.hex_cc.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreClosedComponent_proof_f184af0dda16
import Theorems.hex_ba.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCompDim_proof_408f77c658d7
import Theorems.hex_32.hex_cf.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FibreCut_proof_03cffe778f86
import Theorems.hex_02.hex_f7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_FiniteOrd_proof_116ce7704fa7
import Theorems.hex_5d.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussDVR_proof_7cec4fb464b7
import Theorems.hex_9c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GaussEq_proof_40345398bcfa
import Theorems.hex_f4.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenChowIrreducible_proof_c7ec941a8f81
import Theorems.hex_f8.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecDomain_proof_c1a222b85f9e
import Theorems.hex_e9.hex_60.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecKer_proof_655d92c77234
import Theorems.hex_23.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenSecSeparable_proof_6e94edb29636
import Theorems.hex_c3.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_GenericFibreDrop_proof_17e85410d2f3
import Theorems.hex_21.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_IncidenceNull_proof_16442ed8c79d
import Theorems.hex_f8.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_Vertical_LengthDecomp_proof_ad84518a0f0a
import Theorems.hex_0d.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_Vertical_Main_proof_672bfefe9f51
import Theorems.hex_92.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormDvd_proof_fe9f2267a875
import Theorems.hex_1b.hex_8e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormEval_proof_90bb5aef2d2d
import Theorems.hex_3c.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormIrreducible_proof_dc3d921e3e2c
import Theorems.hex_4e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormFormLocalization_proof_32fc6cd719d5
import Theorems.hex_be.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormIdentity_proof_a9df3967635c
import Theorems.hex_83.hex_80.Thm_P2M_GroundTheory_Heights__Heights_Vertical_NormLength_proof_f28ebae2fbe8
import Theorems.hex_5f.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_OrdEq_proof_dc4e6a51d451
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParAlgIndep_proof_e1c5efead5be
import Theorems.hex_0e.hex_26.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParDVRIsDVR_proof_89ccb0a7b1eb
import Theorems.hex_9a.hex_95.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ParFracIsFractionRing_proof_ca1b5eb77810
import Theorems.hex_ce.hex_02.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveScale_proof_a7a57f4f44d3
import Theorems.hex_4f.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Vertical_PrimitiveUnit_proof_387162804e13
import Theorems.hex_73.hex_87.Thm_P2M_GroundTheory_Heights__Heights_Vertical_ResidueAlgIndep_proof_508eb810a7fa
import Theorems.hex_34.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFieldChange_proof_8385afe2af7e
import Theorems.hex_7b.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgField_proof_730301ea002c
import Theorems.hex_a3.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecAlgFinite_proof_274e432fb2b0
import Theorems.hex_c8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBFinite_proof_7dd2ab686244
import Theorems.hex_d4.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBGeneric_proof_871bb7272d80
import Theorems.hex_fe.hex_12.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBLinInj_proof_7e8f3cf8cc60
import Theorems.hex_ed.hex_19.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecBTorsionFree_proof_5499ef21601c
import Theorems.hex_c1.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecIdealOfPrime_proof_7b1f67fe69a9
import Theorems.hex_08.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SecLinNZD_proof_78ad207adbde
import Theorems.hex_d0.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecCompDim_proof_172508824a98
import Theorems.hex_43.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecFirstNeField_proof_780325c50d42
import Theorems.hex_3e.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecLength_proof_5a3f61a13b5b
import Theorems.hex_fb.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecMax_proof_cbb06f69eb13
import Theorems.hex_da.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Vertical_SpecResidue_proof_62605cd37d88
import Theorems.hex_67.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertSpec_proof_5605baf82bc9
import Theorems.hex_ba.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Vertical_VertTermEq_proof_84fc7ba4561c
import Theorems.hex_8d.hex_80.Thm_P2M_GroundTheory_Heights__Heights_WeightedDegree_proof_85eb495056d9
import Theorems.hex_c4.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_YPlusArithVar_proof_8dcae79f5f9d
import Theorems.hex_cd.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_YPlusMetric_proof_7c82270e8502
import Theorems.hex_b3.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_YPlusSec_proof_31d80310769a
import Theorems.hex_0b.hex_05.Thm_P2M_GroundTheory_Heights__Heights_YPlusSmall_proof_e4400d312741
import Theorems.hex_fd.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_YPlusSupSmall_proof_81abc59a4dca
import Theorems.hex_70.hex_4a.Thm_PositivityTheory_Xgp_fl_arith_arith_of_trdeg
import Theorems.hex_42.hex_04.Thm_PositivityTheory_Xgp_fl_arith_ev_lead
import Theorems.hex_00.hex_f8.Thm_PositivityTheory_Xgp_fl_arith_ev_next
import Theorems.hex_c8.hex_81.Thm_PositivityTheory_Xgp_fl_arith_subF_alg
import Theorems.hex_e1.hex_bb.Thm_PositivityTheory_Xgp_fl_arith_sub_yP
import Theorems.hex_2b.hex_c5.Thm_PositivityTheory_Xgp_fl_arith_trdeg_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b


section
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
namespace PositivityTheory.Xgp.block_hermitian_pullback
namespace FlZero
section Block
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
end Block
section Triv
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
end Triv
end FlZero
open FlZero FlLines
private theorem imageZ_mCoordIdeal' {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type} {Ω : Type}
    [Field Ω] (κ : K → K') (v : (Σ k, ι k) → Σ k', ι' k') (hκ : Function.Injective κ)
    (hv : ∀ p, (v p).1 = κ p.1) (y : (Σ k', ι' k') → Ω) :
    imageZ v (mCoordIdeal y) = mCoordIdeal (y ∘ v) := by
  ext g
  simp only [imageZ, mCoordIdeal, Ideal.mem_comap, RingHom.mem_ker]
  have h : (mConeMap y) (rename v g) = rename κ (mConeMap (y ∘ v) g) := by
    induction g using MvPolynomial.induction_on with
    | C a => simp [mConeMap]
    | add f g hf hg => simp only [map_add, hf, hg]
    | mul_X f p hf =>
      simp only [map_mul, rename_X, hf]
      simp [mConeMap, hv]
  change (mConeMap y) (rename v g) = 0 ↔ (mConeMap (y ∘ v)) g = 0
  rw [h]
  constructor
  · intro h'
    exact rename_injective κ hκ (by rw [h', map_zero])
  · intro h'
    rw [h', map_zero]
private theorem II_fsHerm_yDeg_eq_zero_of_ne (II : IntersectionSystem) (hII : IsFullIntersectionSystem II)
    (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] [Nonempty Ψ] (N : ℕ) (hN : 2 ≤ N)
    (p : Ψ × Fin N) (hp : (p.2 : ℕ) + 1 < N)
    (w : Fin (antisymDegree Ψ N + 1) → Ψ × Fin N) (hw : ∀ j, w j ≠ p) :
    II (FlBlock Ψ N) (FlIdx Ψ N) (PFl Ψ N) (antisymDegree Ψ N + 1)
      (fun r => fsHerm (FlIdx Ψ N) (yDeg Ψ N (w r))) = 0 := by
  have hdim : dimFl Ψ N = antisymDegree Ψ N := by
    simp [dimFl, antisymDegree, Nat.choose_two_right]
  have hP : IsArithVar (PFl Ψ N) (antisymDegree Ψ N + 1) := by
    rw [← hdim]
    exact FlagArithVar.proof Ψ N hN
  have hq : (p.2 : ℕ) < N - 1 := by omega
  have hz : ∀ j, yDeg Ψ N (w j) (p.1, ⟨p.2, hq⟩) = 0 := by
    intro j
    unfold FlLines.yDeg
    split_ifs with h
    · exact absurd (Prod.ext h.1.symm (Fin.ext h.2.symm)) (hw j)
    · rfl
  generalize ((p.1, ⟨p.2, hq⟩) : FlBlock Ψ N) = q₀ at hz
  by_cases hK : Nonempty {q : FlBlock Ψ N // q ≠ q₀}
  · have hNe : Nonempty (FlBlock Ψ N) := ⟨(Classical.arbitrary Ψ, ⟨0, by omega⟩)⟩
    have hnz : ∀ k : FlBlock Ψ N, yFl Ψ N ⟨k, FlagArithVar.leadIdx Ψ N k⟩ ≠ 0 := by
      intro k h
      have h1 := PositivityTheory.Xgp.fl_arith.ev_lead k (0 : ℚ)
      have h2 : PositivityTheory.Xgp.fl_arith.yP ⟨k, FlagArithVar.leadIdx Ψ N k⟩ = 0 :=
        IsFractionRing.to_map_eq_zero_iff.mp h
      rw [h2, map_zero, map_zero] at h1
      exact zero_ne_one h1
    have hfinL : ∃ D : ℕ, Algebra.trdeg ℤ
        (Subfield.closure (coneRatios (yFl Ψ N) (FlagArithVar.leadIdx Ψ N))) = D := by
      have hs : (coneRatios (yFl Ψ N) (FlagArithVar.leadIdx Ψ N)).Finite := Set.finite_range _
      haveI : Algebra.EssFiniteType ℚ
          (IntermediateField.adjoin ℚ (coneRatios (yFl Ψ N) (FlagArithVar.leadIdx Ψ N))) :=
        IntermediateField.essFiniteType_iff.mpr (IntermediateField.fg_adjoin_of_finite hs)
      have hlt := _root_.trdeg_lt_aleph0 ℚ
        (IntermediateField.adjoin ℚ (coneRatios (yFl Ψ N) (FlagArithVar.leadIdx Ψ N)))
      rw [← FlagArithVar.trdeg_int_eq_rat, FlagArithVar.trdeg_int_adjoin] at hlt
      exact Cardinal.lt_aleph0.mp hlt
    obtain ⟨D, hD⟩ := hfinL
    have hA := PositivityTheory.Xgp.fl_arith.arith_of_trdeg hNe (yFl Ψ N) (FlagArithVar.leadIdx Ψ N) hnz D hD
    have hDn : D = antisymDegree Ψ N := by
      have h := hA.2.2.2.symm.trans hP.2.2.2
      have h' : D + 1 + Fintype.card (FlBlock Ψ N) =
          antisymDegree Ψ N + 1 + Fintype.card (FlBlock Ψ N) := by exact_mod_cast h
      omega
    have hle : Subfield.closure (coneRatios
          (fun p : (Σ k : {q : FlBlock Ψ N // q ≠ q₀}, FlIdx Ψ N k.1) => yFl Ψ N (omitV q₀ p))
          (fun k => FlagArithVar.leadIdx Ψ N k.1)) ≤
        Subfield.closure (coneRatios (yFl Ψ N) (FlagArithVar.leadIdx Ψ N)) := by
      apply Subfield.closure_mono
      rintro _ ⟨p, rfl⟩
      exact ⟨⟨p.1.1, p.2⟩, rfl⟩
    have hfix1 : ∀ (c : ℚ) (p : Σ k : {q : FlBlock Ψ N // q ≠ q₀}, FlIdx Ψ N k.1),
        PositivityTheory.Xgp.fl_arith.subF q₀ c (yFl Ψ N (omitV q₀ p)) = yFl Ψ N (omitV q₀ p) := by
      intro c p
      show PositivityTheory.Xgp.fl_arith.subF q₀ c (algebraMap _ (ΩFl Ψ N) (PositivityTheory.Xgp.fl_arith.yP ⟨p.1.1, p.2⟩)) =
        algebraMap _ (ΩFl Ψ N) (PositivityTheory.Xgp.fl_arith.yP ⟨p.1.1, p.2⟩)
      rw [PositivityTheory.Xgp.fl_arith.subF_alg, PositivityTheory.Xgp.fl_arith.sub_yP _ _ _ p.1.2]
    have hfix : ∀ (m : ℕ), ∀ x ∈ Subfield.closure (coneRatios
          (fun p : (Σ k : {q : FlBlock Ψ N // q ≠ q₀}, FlIdx Ψ N k.1) => yFl Ψ N (omitV q₀ p))
          (fun k => FlagArithVar.leadIdx Ψ N k.1)),
        PositivityTheory.Xgp.fl_arith.subF q₀ (m : ℚ) x = x := by
      intro m x hx
      have hsub : Subfield.closure (coneRatios
            (fun p : (Σ k : {q : FlBlock Ψ N // q ≠ q₀}, FlIdx Ψ N k.1) => yFl Ψ N (omitV q₀ p))
            (fun k => FlagArithVar.leadIdx Ψ N k.1)) ≤
          RingHom.eqLocusField (PositivityTheory.Xgp.fl_arith.subF q₀ (m : ℚ)) (RingHom.id _) := by
        rw [Subfield.closure_le]
        rintro _ ⟨p, rfl⟩
        show PositivityTheory.Xgp.fl_arith.subF q₀ (m : ℚ) (yFl Ψ N (omitV q₀ p) /
            yFl Ψ N (omitV q₀ ⟨p.1, FlagArithVar.leadIdx Ψ N p.1.1⟩)) =
          yFl Ψ N (omitV q₀ p) / yFl Ψ N (omitV q₀ ⟨p.1, FlagArithVar.leadIdx Ψ N p.1.1⟩)
        rw [map_div₀, hfix1, hfix1]
      exact hsub hx
    have ht : yFl Ψ N ⟨q₀, PositivityTheory.Xgp.fl_arith.nextIdx q₀⟩ / yFl Ψ N ⟨q₀, FlagArithVar.leadIdx Ψ N q₀⟩ ∈
        Subfield.closure (coneRatios (yFl Ψ N) (FlagArithVar.leadIdx Ψ N)) :=
      Subfield.subset_closure ⟨⟨q₀, PositivityTheory.Xgp.fl_arith.nextIdx q₀⟩, rfl⟩
    have hinj : Function.Injective fun m : ℕ => PositivityTheory.Xgp.fl_arith.subF q₀ (m : ℚ)
        (yFl Ψ N ⟨q₀, PositivityTheory.Xgp.fl_arith.nextIdx q₀⟩ / yFl Ψ N ⟨q₀, FlagArithVar.leadIdx Ψ N q₀⟩) := by
      have key : ∀ c : ℚ, PositivityTheory.Xgp.fl_arith.subF q₀ c
          (yFl Ψ N ⟨q₀, PositivityTheory.Xgp.fl_arith.nextIdx q₀⟩ / yFl Ψ N ⟨q₀, FlagArithVar.leadIdx Ψ N q₀⟩) =
          algebraMap _ (ΩFl Ψ N) (PositivityTheory.Xgp.fl_arith.sub q₀ c
            (PositivityTheory.Xgp.fl_arith.yP ⟨q₀, PositivityTheory.Xgp.fl_arith.nextIdx q₀⟩)) /
          algebraMap _ (ΩFl Ψ N) (PositivityTheory.Xgp.fl_arith.sub q₀ c
            (PositivityTheory.Xgp.fl_arith.yP ⟨q₀, FlagArithVar.leadIdx Ψ N q₀⟩)) := by
        intro c
        rw [map_div₀]
        exact congrArg₂ (· / ·) (PositivityTheory.Xgp.fl_arith.subF_alg q₀ c _) (PositivityTheory.Xgp.fl_arith.subF_alg q₀ c _)
      have hB : ∀ c : ℚ, algebraMap _ (ΩFl Ψ N) (PositivityTheory.Xgp.fl_arith.sub q₀ c
          (PositivityTheory.Xgp.fl_arith.yP ⟨q₀, FlagArithVar.leadIdx Ψ N q₀⟩)) ≠ 0 := by
        intro c h
        have h0 := PositivityTheory.Xgp.fl_arith.ev_lead q₀ c
        rw [IsFractionRing.to_map_eq_zero_iff.mp h, map_zero] at h0
        exact zero_ne_one h0
      intro a b hab
      simp only at hab
      rw [key, key, div_eq_div_iff (hB _) (hB _), ← map_mul, ← map_mul] at hab
      have h2 := congrArg PositivityTheory.Xgp.fl_arith.ev1 (IsFractionRing.injective _ (ΩFl Ψ N) hab)
      simp only [map_mul, PositivityTheory.Xgp.fl_arith.ev_next, PositivityTheory.Xgp.fl_arith.ev_lead, mul_one] at h2
      exact_mod_cast h2
    obtain ⟨d, hd, hdL⟩ := PositivityTheory.Xgp.fl_arith.trdeg_lt _ _ hle _ ht
      (fun m => PositivityTheory.Xgp.fl_arith.subF q₀ (m : ℚ)) hfix hinj D hD
    have hA' := PositivityTheory.Xgp.fl_arith.arith_of_trdeg hK
      (fun p : (Σ k : {q : FlBlock Ψ N // q ≠ q₀}, FlIdx Ψ N k.1) => yFl Ψ N (omitV q₀ p))
      (fun k => FlagArithVar.leadIdx Ψ N k.1) (fun k => hnz k.1) d hdL
    have himg : IsArithVar (imageZ (omitV q₀) (PFl Ψ N)) (d + 1) := by
      have hb := isBlockMap_omitV (Ψ := Ψ) (N := N) q₀
      rw [show PFl Ψ N = mCoordIdeal (yFl Ψ N) from rfl, imageZ_mCoordIdeal' _ _ hb.1 hb.2.2.1]
      exact hA'
    have hc := hII.2.2.2 {q : FlBlock Ψ N // q ≠ q₀} (fun q => FlIdx Ψ N q.1) (FlBlock Ψ N) (FlIdx Ψ N)
      Subtype.val (omitV q₀) (PFl Ψ N) (d + 1) (antisymDegree Ψ N + 1) 0
      (fun r => fsHerm (fun q : {q : FlBlock Ψ N // q ≠ q₀} => FlIdx Ψ N q.1) (fun k => yDeg Ψ N (w r) k.1))
      (fun r => fsHerm (FlIdx Ψ N) (yDeg Ψ N (w r))) Fin.elim0 (isBlockMap_omitV q₀) hP himg (by omega)
      (fun _ => FlagHeightMultilinear.isSmoothHerm_fsHerm _) (fun r => isPullHerm_fs q₀ _ (hz r))
      (fun j => j.elim0)
    rw [Fin.append_elim0] at hc
    exact hc
  · have hall : ∀ q : FlBlock Ψ N, q = q₀ := fun q => by_contra fun h => hK ⟨⟨q, h⟩⟩
    have hL : (fun r => fsHerm (FlIdx Ψ N) (yDeg Ψ N (w r))) = fun _ => fsHerm (FlIdx Ψ N) 0 := by
      funext r
      congr 1
      funext q
      rw [hall q]
      exact hz r
    rw [hL]
    have hu : Function.update (fun _ : Fin (antisymDegree Ψ N + 1) => fsHerm (FlIdx Ψ N) (0 : FlBlock Ψ N → ℤ)) 0
        (fsHerm (FlIdx Ψ N) 0) = fun _ => fsHerm (FlIdx Ψ N) 0 := by
      funext i
      simp [Function.update_apply]
    have hm := hII.2.1 (FlBlock Ψ N) (FlIdx Ψ N) (PFl Ψ N) (antisymDegree Ψ N + 1)
      (fun _ => fsHerm (FlIdx Ψ N) 0) 0 (fsHerm (FlIdx Ψ N) 0) (fsHerm (FlIdx Ψ N) 0) hP
      (fun _ => FlagHeightMultilinear.isSmoothHerm_fsHerm _) (FlagHeightMultilinear.isSmoothHerm_fsHerm _)
      (FlagHeightMultilinear.isSmoothHerm_fsHerm _)
    rw [fs_zero_tensor, hu] at hm
    linarith
end PositivityTheory.Xgp.block_hermitian_pullback
end
end

set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.block_hermitian_pullback
open FlZero FlLines
namespace PositivityTheory.Xgp.block_hermitian_pullback
theorem _root_.solution : Inputs → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ (Ψ : Type) [Fintype Ψ] [DecidableEq Ψ] [Nonempty Ψ] (N : ℕ), 2 ≤ N → ∀ (lam : Ψ × Fin N → ℝ) (p : Ψ × Fin N), (p.2 : ℕ) + 1 < N → gap lam p = 0 → eval lam (hFlPoly Ψ N II) = 0 := by
  intro _ II hII Ψ _ _ _ N hN lam p hp hgap
  have hdim : dimFl Ψ N = antisymDegree Ψ N := by
    simp [dimFl, antisymDegree, Nat.choose_two_right]
  have hP : IsArithVar (PFl Ψ N) (antisymDegree Ψ N + 1) := by
    rw [← hdim]
    exact FlagArithVar.proof Ψ N hN
  have hfam := hII.1 (FlBlock Ψ N) (FlIdx Ψ N)
  have hpoly : hFlPoly Ψ N II = toWt (formPoly (antisymDegree Ψ N + 1) fun w =>
      II (FlBlock Ψ N) (FlIdx Ψ N) (PFl Ψ N) (antisymDegree Ψ N + 1)
        fun r => fsHerm (FlIdx Ψ N) (yDeg Ψ N (w r))) := by
    apply FlLines.formPoly_eq_toWt
    intro μ
    have h1 := FlagHeightMultilinear.I_fsHerm_sum hfam hP (fun _ => μ) (xDeg Ψ N)
    have h2 := FlagHeightMultilinear.I_fsHerm_sum hfam hP (fun _ => gapZ μ) (yDeg Ψ N)
    try simp only [] at h1 h2
    simp only [xLine]
    rw [← h1, ← h2, FlLines.deg_abel_smul]
  rw [hpoly, eval_toWt_gap]
  simp only [formPoly, map_sum, map_mul, map_prod, eval_C, eval_X]
  apply Finset.sum_eq_zero
  intro w _
  by_cases hw : ∃ j, w j = p
  · obtain ⟨j, hj⟩ := hw
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [hj]; exact hgap)
  · push_neg at hw
    apply mul_eq_zero_of_left
    exact II_fsHerm_yDeg_eq_zero_of_ne II hII Ψ N hN p hp w hw
end PositivityTheory.Xgp.block_hermitian_pullback
