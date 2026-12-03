-- Prove2me | solution 1 for PositivityTheory.Xgp.c_sqsys.graph_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T04:02:16.609154+00:00
-- url     : https://prove2.me/submissions/5ee036be-107b-4778-a445-c3c71f834b05

import Mathlib
import Definitions.hex_49.hex_23.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticNinth
import Definitions.hex_21.hex_64.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverTransferIdealEq
import Definitions.hex_91.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticEighth
import Definitions.hex_1e.hex_55.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LocalAnalyticSectionCoords
import Definitions.hex_49.hex_95.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_BlockFnFieldCompLe
import Theorems.hex_95.hex_25.Thm_PositivityTheory_Xgp_c_sqsys_ideal_ptOf
import Theorems.hex_8b.hex_7f.Thm_PositivityTheory_Xgp_c_sqsys_exists_genLow
import Theorems.hex_85.hex_0d.Thm_PositivityTheory_Xgp_c_sqsys_IsGenLow_restrict
import Theorems.hex_0b.hex_be.Thm_P2M_PositivityTheory_Xgp_c_sqsys_wCo_v__727b5a9611b5
import Theorems.hex_f9.hex_ec.Thm_P2M_PositivityTheory_Xgp_c_sqsys_Sw_wCo_v__1a33a3ceabf9
import Theorems.hex_66.hex_52.Thm_PositivityTheory_Xgp_c_sqsys_transPt_eq
import Theorems.hex_1c.hex_c9.Thm_PositivityTheory_Xgp_c_sqsys_isValueAt_pull
import Theorems.hex_1d.hex_38.Thm_PositivityTheory_Xgp_c_sqsys_blockFnField_comp_le
import Theorems.hex_9c.hex_6c.Thm_PositivityTheory_Xgp_c_sqsys_val_img
import Theorems.hex_ae.hex_6a.Thm_PositivityTheory_Xgp_c_sqsys_ratio_mem
import Theorems.hex_fc.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_imageZ_inl
import Theorems.hex_1e.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_imageZ_inr
import Theorems.hex_fb.hex_78.Thm_GlobalTheory_CompanionTheory_Ar_PB_CovMap_LocImg_Pt_isValueAt_pull
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_56.hex_fd.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_same_summand
import Theorems.hex_8d.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_snd_mem
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_snd_self
import Theorems.hex_33.hex_ae.Thm_GlobalTheory_T_coordinate_ratio_value_at_point
import Theorems.hex_35.hex_bb.Thm_GlobalTheory_T_scaled_coordinates_value_at_point
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans
import Theorems.hex_1e.hex_d1.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Pts_isBlockMap_v__575f371c1ad8
import Theorems.hex_fd.hex_c7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_v__self_3dfec9f712a6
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
import Theorems.hex_e9.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_GenericLinearTrdeg_proof_3fe709757bc3
import Theorems.hex_e6.hex_77.Thm_P2M_GroundTheory_Heights__Heights_GeometricArithmeticNumbers_proof_38982a8fd0ce
import Theorems.hex_5d.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_HadamardGramBound_proof_e888534874b1
import Theorems.hex_b0.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_HeightAsIntersection_proof_9d47be4786fd
import Theorems.hex_c9.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_nonzero_of_relevant_a7807c583d25
import Theorems.hex_8e.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_CoordArithOfFnField_proof_0b345c655c4f
import Theorems.hex_d6.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HomogGeneratorsExist_proof_a5c999dabf98
import Theorems.hex_65.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_IdealIndexPlaces_proof_dfec9ab124c3
import Theorems.hex_99.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IncIdealBelow_proof_347cc2a95877
import Theorems.hex_c2.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_IncIdealDim_proof_c6937941cb1e
import Theorems.hex_3a.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_IncIdealPrime_proof_d634d984bcca
import Theorems.hex_41.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_IncidenceGeneric_proof_e4472f073e25
import Theorems.hex_09.hex_47.Thm_P2M_GroundTheory_Heights__Heights_IncidenceZeroLocus_proof_d2bcebd65e98
import Theorems.hex_9e.hex_25.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_proof_c3395fbafb47
import Theorems.hex_61.hex_40.Thm_P2M_GroundTheory_Heights__Heights_IntDomainDim_proof_5fd7126bc8a9
import Theorems.hex_4f.hex_62.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFormDiv_proof_5cc71afa969d
import Theorems.hex_ea.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagOrd_proof_97d006bd705e
import Theorems.hex_ae.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagR_proof_441a1a0d7a6f
import Theorems.hex_13.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_Inter_MobiusAlgIndep_proof_89ce1ff95f12
import Theorems.hex_a1.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_LatticeLineExists_proof_e05e923cf719
import Theorems.hex_17.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_LatticePacking_proof_d694c453e837
import Theorems.hex_32.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LatticePointCount_proof_b7aa27ceaf98
import Theorems.hex_09.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_LengthQuotientDet_proof_3ec1c6b761f0
import Theorems.hex_a4.hex_30.Thm_P2M_GroundTheory_Heights__Heights_LineIdealDual_proof_47ff3c513dc1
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
import Theorems.hex_80.hex_90.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivCycleMul_proof_5282581d8898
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
import Theorems.hex_96.hex_ee.Thm_P2M_PositivityTheory_Xgp_c_algsq_isBlockMap_v__997b00cbfa29
import Theorems.hex_93.hex_5b.Thm_PositivityTheory_Xgp_W_IsPt_comp
import Theorems.hex_85.hex_3e.Thm_PositivityTheory_Xgp_c_sqsys_Sw_arith
import Theorems.hex_90.hex_66.Thm_PositivityTheory_Xgp_c_sqsys_Sw_snd_mem
import Theorems.hex_0c.hex_a5.Thm_PositivityTheory_Xgp_c_sqsys_fst_mem
import Theorems.hex_36.hex_26.Thm_PositivityTheory_Xgp_c_sqsys_ideal_W_eq
import Theorems.hex_f9.hex_c0.Thm_ReciprocityTheory_ChartRestriction_G_AI_I4_isBlockMap_inr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.CovMap GlobalTheory.CompanionTheory.Ar.PB.CovGraph PositivityTheory.Xgp.c_algsq
noncomputable section
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_sqsys
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {y : (Σ k, ι k) → Φ}
  {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N j : ℕ}
variable {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Φ' : Type} [Field Φ'] {y' : (Σ k, ι' k) → Φ'}
namespace PositivityTheory.Xgp.c_sqsys
theorem _root_.solution {M : FlagModel y Ψ N j} {M' : FlagModel y' Ψ N j} (Cv : FlagCover M' M) {τ : Ψ} {a b : Fin N} {k₀ : K}
    {k₀' : K'} {ca cb : Fin N} {d : ℕ} (S : Sw M τ a b k₀ ca cb) (S' : Sw M' τ a b k₀' ca cb)
    (hy : IsArithVar (mCoordIdeal y) (d + 2)) (hy' : IsArithVar (mCoordIdeal y') (d + 2)) :
    ∃ Pt : Ideal (MRing (Sum.elim (fun o : Option K => ι (o.getD k₀)) fun o : Option K' => ι' (o.getD k₀'))),
      IsArithVar Pt (d + 2 + 1) ∧ imageZ inlV Pt = mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X) ∧
      imageZ inrV Pt = mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X) ∧
      ∀ z ∈ mcPts (mCoordIdeal (M'.wCo (τ, a) k₀' ca cb RatFunc.X)),
        ∀ w ∈ mcPts (mCoordIdeal (M.wCo (τ, a) k₀ ca cb RatFunc.X)), RelW Cv k₀ k₀' z w → pairV w z ∈ mcPts Pt := by
  haveI : CharZero Φ' := charZero_of_injective_algebraMap (algebraMap M'.Ω Φ').injective
  haveI : CharZero (RatFunc Φ') := charZero_of_injective_algebraMap (algebraMap Φ' (RatFunc Φ')).injective
  obtain ⟨G, hG⟩ := exists_genLow M'
  have hG₀ := hG.flag₀
  have hG₁ := hG.flag₁ τ S.hcb (Pts.same_summand S.hb S.hab S.hca S.hcb)
  let ML := reModel M' _ G hG
  let MT := reModel M _ G (hG.restrict Cv.φ)
  have SL : Sw ML τ a b k₀' ca cb := ⟨S.hb, S.hab, S'.hk, S.hca, S.hcb, S.wa⟩
  have ST : Sw MT τ a b k₀ ca cb := ⟨S.hb, S.hab, S.hk, S.hca, S.hcb, S.wa⟩
  have eL := ideal_W_eq S' SL hy' (ideal_ptOf M' _ G hG)
  have eT := ideal_W_eq S ST hy (ideal_ptOf M _ G (hG.restrict Cv.φ))
  let C₀ := reCover Cv _ _ hG₀
  let C₁ := reCover Cv _ _ hG₁
  have e₀ := ideal_ptOf M' _ _ hG₀
  have e₁ := ideal_ptOf M' _ _ hG₁
  set w' := ML.wCo (τ, a) k₀' ca cb RatFunc.X with hw'
  set wT := MT.wCo (τ, a) k₀ ca cb RatFunc.X with hwT
  have l₀ : w' ∘ v₀ k₀' = ptOf M' ((algebraMap Φ' (RatFunc Φ')).comp (algebraMap M'.Ω Φ')) (flag₀ G) :=
    wCo_v₀ ML _ _ _ _
  have l₁ : w' ∘ v₁ k₀' = ptOf M' ((algebraMap Φ' (RatFunc Φ')).comp (algebraMap M'.Ω Φ')) (flag₁ G τ ca cb) :=
    SL.wCo_v₁
  have t₀ : wT ∘ v₀ k₀ = transPt C₀ := (wCo_v₀ MT (τ, a) k₀ ca cb).trans (transPt_eq C₀)
  have t₁ : wT ∘ v₁ k₀ = transPt C₁ := ST.wCo_v₁.trans (transPt_eq C₁)
  have t₀' : ∀ k m, wT ⟨some k, m⟩ = transPt C₀ ⟨k, m⟩ := fun k m => congrFun t₀ ⟨k, m⟩
  have t₁' : ∀ m, wT ⟨none, m⟩ = transPt C₁ ⟨k₀, m⟩ := fun m => by
    rw [← t₁, Function.comp, v₁_self]
  have aL : IsArithVar (mCoordIdeal w') (d + 2 + 1) := by rw [eL]; exact S'.arith hy'
  have aT : IsArithVar (mCoordIdeal wT) (d + 2 + 1) := by rw [eT]; exact S.arith hy
  have nz := fun {Kx : Type} [Fintype Kx] {ιx : Kx → Type} [∀ k, Fintype (ιx k)] (u : (Σ k, ιx k) → RatFunc Φ')
      (h : IsRelevant (mCoordIdeal u)) (k : Kx) => (show ∃ i, u ⟨k, i⟩ ≠ 0 from by
    obtain ⟨c, hc⟩ := HilbertSamuel.CoordArithOfFnField.nonzero_of_relevant u h
    exact ⟨c k, hc k⟩)
  have hnz : ∀ kk, ∃ i, pairV wT w' ⟨kk, i⟩ ≠ 0 := by
    rintro (k | k)
    · exact nz wT aT.2.1.2.2 k
    · exact nz w' aL.2.1.2.2 k
  have r₁ : ∀ m m' : ι k₀, wT ⟨none, m⟩ / wT ⟨none, m'⟩ ∈ blockFnField w' := fun m m' => by
    rw [t₁', t₁']
    refine blockFnField_comp_le (isBlockMap_v₁ k₀') w' ?_
    rw [l₁]
    exact ratio_mem C₁ (nz _ (by rw [e₁]; exact hy'.2.1.2.2)) k₀ m m'
  have r₀ : ∀ k (m m' : ι k), wT ⟨some k, m⟩ / wT ⟨some k, m'⟩ ∈ blockFnField w' := fun k m m' => by
    rw [t₀', t₀']
    refine blockFnField_comp_le (Pts.isBlockMap_v₀ k₀') w' ?_
    rw [l₀]
    exact ratio_mem C₀ (nz _ (by rw [e₀]; exact hy'.2.1.2.2)) k m m'
  refine ⟨mCoordIdeal (pairV wT w'), ?_, by rw [imageZ_inl, eT], by rw [imageZ_inr, eL], fun z hz w hw hr => ?_⟩
  · refine HilbertSamuel.CoordArithOfFnField.proof _ _ _ _ (RatFunc Φ') w' (pairV wT w') _ ⟨Sum.inr none⟩ hnz
      (le_antisymm (blockFnField_comp_le isBlockMap_inr (pairV wT w')) ?_) aL
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro t ⟨⟨k, m⟩, ⟨k', m'⟩, h, rfl⟩
    obtain rfl : k = k' := h
    rcases k with (_ | k) | k
    · exact r₁ m m'
    · exact r₀ k m m'
    · exact IntermediateField.subset_adjoin _ _ ⟨⟨k, m⟩, ⟨k, m'⟩, rfl, rfl⟩
  · have hzL : z ∈ mcPts (mCoordIdeal w') := by rw [eL]; exact hz
    have hblk : ∀ kk, ∃ (e : RatFunc Φ') (s : Sum.elim (fun o : Option K => ι (o.getD k₀))
        (fun o : Option K' => ι' (o.getD k₀')) kk → RatFunc Φ') (t : ℂ), e ≠ 0 ∧ t ≠ 0 ∧ ∀ i,
        pairV wT w' ⟨kk, i⟩ = e * s i ∧ IsValueAt w' (s i) z (t * pairV w z ⟨kk, i⟩) := by
      rintro ((_ | k) | k)
      · obtain ⟨e, s, t, he, ht, hs⟩ := val_img C₁ (z := sndPt k₀' z) (by rw [e₁]; exact S'.snd_mem hy' hz) hr.2 k₀
        refine ⟨e, s, t, he, ht, fun i => ⟨(t₁' i).trans (hs i).1, isValueAt_pull (isBlockMap_v₁ k₀') ?_⟩⟩
        have := (hs i).2
        rw [← l₁] at this
        exact (congrArg (fun r => IsValueAt (w' ∘ v₁ k₀') (s i) (z ∘ v₁ k₀') (t * r)) (Pts.snd_self w i)).mp this
      · obtain ⟨e, s, t, he, ht, hs⟩ := val_img C₀ (z := fstPt k₀' z) (by rw [e₀]; exact fst_mem hz) hr.1 k
        refine ⟨e, s, t, he, ht, fun i => ⟨(t₀' k i).trans (hs i).1, isValueAt_pull (Pts.isBlockMap_v₀ k₀') ?_⟩⟩
        have := (hs i).2
        rw [← l₀] at this
        exact this
      · obtain ⟨c, hc⟩ := hz.1 k
        obtain ⟨hy0, hval⟩ := GlobalTheory.T.coordinate_ratio_value_at_point _ _ _ w' z k c hzL hc
        exact ⟨w' ⟨k, c⟩, fun i => w' ⟨k, i⟩ / w' ⟨k, c⟩, (z ⟨k, c⟩)⁻¹, hy0, inv_ne_zero hc,
          fun i => ⟨(mul_div_cancel₀ _ hy0).symm, hval i⟩⟩
    choose e s t he ht hs using hblk
    refine GlobalTheory.T.scaled_coordinates_value_at_point _ _ _ _ _ (pairV wT w') w' z (pairV w z) e (fun q => s q.1 q.2) t hzL ?_ he ht
      (fun q => (hs q.1 q.2).1) (fun q => (hs q.1 q.2).2)
    rintro (k | k)
    · exact hw.1 k
    · exact hz.1 k
end PositivityTheory.Xgp.c_sqsys
