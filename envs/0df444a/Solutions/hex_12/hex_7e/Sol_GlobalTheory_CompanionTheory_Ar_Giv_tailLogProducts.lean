-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.tailLogProducts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:27:25.907622+00:00
-- url     : https://prove2.me/submissions/45c339bd-5af6-4427-94c9-1ee1fda60ca6

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_25.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_TailBound
import Definitions.hex_d7.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Assembly
import Definitions.hex_95.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PListTailLogSmooth
import Definitions.hex_02.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LemmaETailMass
import Definitions.hex_df.hex_32.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MixedEnergyUniformBound
import Theorems.hex_87.hex_91.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Giv_tailLogBound_of___eq_e19870844e96
import Theorems.hex_55.hex_95.Thm_GlobalTheory_CompanionTheory_Ar_Giv_lemmaETailMass
import Theorems.hex_e4.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticDerivBound_proof_c4dc9482a97a
import Theorems.hex_c6.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_AgreementOnBase_proof_f087b8a0d83e
import Theorems.hex_ff.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceC2_full_4ad254e6484d
import Theorems.hex_da.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceC2_proof_4a6c20ab161b
import Theorems.hex_95.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdCocycle_proof_1939a6401901
import Theorems.hex_c0.hex_91.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdComparison_proof_c1db31e08c0c
import Theorems.hex_b1.hex_f1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdDivides_proof_c0e4ba8a6a3b
import Theorems.hex_13.hex_34.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdEqHolo_proof_c4d675f29157
import Theorems.hex_db.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdMetric_proof_d67afcc0edb7
import Theorems.hex_8d.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdNormCont_proof_24f6a2158d7b
import Theorems.hex_e0.hex_67.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdPartition_proof_adb190f953a3
import Theorems.hex_03.hex_53.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdSectionProps_proof_3b84eaaf128f
import Theorems.hex_fc.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdTransition_proof_448825b219c5
import Theorems.hex_fd.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdWeight_proof_238f97819502
import Theorems.hex_fd.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BddOnInner_proof_bd9bc93a40cd
import Theorems.hex_0e.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_full_0cf692359dda
import Theorems.hex_e2.hex_33.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BoundingKaehler_proof_d930c8e4e1f9
import Theorems.hex_fb.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_full_623b9f4def13
import Theorems.hex_ba.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_C2ConvergencePullback_proof_0c8fb9e5ac31
import Theorems.hex_33.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ChartCont_proof_6c6a36e601a3
import Theorems.hex_ad.hex_14.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_full_da7af2f67abb
import Theorems.hex_24.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a
import Theorems.hex_6a.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_full_ccb4425305d0
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_68.hex_7b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_full_ceee044a6fbb
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_3a.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Convergence_full_14a4700c11f1
import Theorems.hex_bd.hex_da.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Convergence_proof_691af8b7568f
import Theorems.hex_ba.hex_88.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoordDivDivisible_proof_b38c10e5f4e0
import Theorems.hex_2e.hex_20.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_full_99e2d55520c1
import Theorems.hex_44.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_proof_760188f596ab
import Theorems.hex_ed.hex_8d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_full_53ba66544960
import Theorems.hex_dd.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergyStep_proof_a673b9071a38
import Theorems.hex_dc.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_full_9b71f9bfb205
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_61.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GluedLocal_full_51f2942cf274
import Theorems.hex_ba.hex_56.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GluedLocal_proof_1f9a6e3b0adb
import Theorems.hex_ec.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_full_fa419761903f
import Theorems.hex_e9.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_proof_7944c6e6857e
import Theorems.hex_31.hex_39.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_full_7cc72cb62e03
import Theorems.hex_23.hex_78.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassReplace_proof_677063f20d22
import Theorems.hex_ae.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_full_67cf88d0483f
import Theorems.hex_ea.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassStep_proof_df79366f62ba
import Theorems.hex_14.hex_72.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassZero_full_b3b87a5f75ec
import Theorems.hex_f2.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassZero_proof_49a86321ab0c
import Theorems.hex_2e.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_HyperplaneDivisible_proof_ecafc15bc32a
import Theorems.hex_87.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_IndicatorSmooth_proof_61ec985811eb
import Theorems.hex_0d.hex_09.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_KaehlerBound_full_7c9aaf9aaadf
import Theorems.hex_d2.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_KaehlerBound_proof_2363d5ba854f
import Theorems.hex_40.hex_73.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEEnergy_proof_2beeb7265b6f
import Theorems.hex_6d.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEScale_proof_d168d9ba0178
import Theorems.hex_fc.hex_64.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailLog_proof_94fe24983c2c
import Theorems.hex_b1.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETailMass_proof_72174bf87da1
import Theorems.hex_d8.hex_3a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncMass_proof_8e474d5f0b00
import Theorems.hex_a6.hex_86.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETruncTail_proof_c044bae51908
import Theorems.hex_ad.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaETrunc_proof_5212c3b3aba7
import Theorems.hex_45.hex_af.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LemmaEWeight_proof_3971fc7b5784
import Theorems.hex_c6.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_full_8bd60ca3c879
import Theorems.hex_92.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LinearWeights_proof_f4b36411ee7f
import Theorems.hex_24.hex_66.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMonoDens_proof_9a701aa400ac
import Theorems.hex_eb.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMonoRaise_proof_be7c24407282
import Theorems.hex_d1.hex_26.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListMono_proof_5d9fed4503cb
import Theorems.hex_5c.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListProductMass_full_dffa5b942199
import Theorems.hex_49.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListProductMass_proof_daec4b32ad5d
import Theorems.hex_af.hex_94.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLogSmooth_proof_fb4ea2d2fb1f
import Theorems.hex_90.hex_90.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ListTailLog_proof_0a958d35ec83
import Theorems.hex_66.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LocDensContOnOpen_proof_af105f7e9a66
import Theorems.hex_5b.hex_30.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormHolo_full_6c7970ef4215
import Theorems.hex_f5.hex_57.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormHolo_proof_643c939e1b41
import Theorems.hex_85.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_LogNormSecIntegrable_proof_371e8573084f
import Theorems.hex_0c.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_MIntMonoOfDensLe_proof_e24f26440b1e
import Theorems.hex_7d.hex_15.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_MIntegrableOfDensLe_proof_a4ac331657bb
import Theorems.hex_d1.hex_69.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_NormSqSmooth_proof_cc9bd976bb33
import Theorems.hex_32.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PolynomialInWeights_full_60da7c58dc60
import Theorems.hex_f5.hex_db.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PolynomialInWeights_proof_a5f6052fbb41
import Theorems.hex_8f.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0
import Theorems.hex_77.hex_56.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_full_e007faf540c1
import Theorems.hex_ff.hex_08.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_PropertyF_proof_b406e2a1545b
import Theorems.hex_e2.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegRCont_proof_93931a289ddd
import Theorems.hex_03.hex_59.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegSection_proof_404a69e555fe
import Theorems.hex_02.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegYoDense_proof_80c89e6be72f
import Theorems.hex_c4.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularisedMonotone_full_37ae1453b676
import Theorems.hex_b8.hex_74.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularisedMonotone_proof_5ddbb8bc7102
import Theorems.hex_7f.hex_ec.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_full_a734cf60b7c5
import Theorems.hex_95.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_RegularizedMaxConvergenceC2_proof_f4030eb08b08
import Theorems.hex_ea.hex_19.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemIndependence_proof_6ba6312758e1
import Theorems.hex_76.hex_23.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_full_3edd5257ccf4
import Theorems.hex_6c.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_SystemPullback_proof_4482fdd949f5
import Theorems.hex_5e.hex_27.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailBound_proof_a533f54de78b
import Theorems.hex_b8.hex_76.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_proof_a186afd20113
import Theorems.hex_89.hex_62.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailShift_proof_4face5c3e8e3
import Theorems.hex_1c.hex_81.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_full_2003903f1098
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_d8.hex_b8.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_full_7905c8f8e61c
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5
import Theorems.hex_9f.hex_81.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_full_a4e1fea282db
import Theorems.hex_70.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_UniformIntegrability_proof_c7184929e6f3
import Theorems.hex_f6.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_full_4d4b42707e60
import Theorems.hex_4f.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_proof_048721d1c844
import Theorems.hex_6a.hex_88.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_regChartData_continuousOn_r_dd95a88779f0
import Theorems.hex_2a.hex_97.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tailLogBound_of_le_af519714a6f5
import Theorems.hex_3f.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_ChartBounds_proof_40793fde9b4d
import Theorems.hex_a1.hex_81.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_LemmaETailLog_of_lemmaETailMass_94da205b90a9
import Theorems.hex_6c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_ListMono_full_29b660ed5eb8
import Theorems.hex_dd.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_ListTailLog_of_lemmaETailMass_bf92addff497
import Theorems.hex_ce.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_RegSection_full_e2fdc64b6326
import Theorems.hex_24.hex_df.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_TailBound_of_lemmaETailMass_16e990dbe037
import Theorems.hex_d5.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_TailShift_full_3999b216d812
import Theorems.hex_aa.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_GramEntryDeriv_proof_6d21669f8b15
import Theorems.hex_61.hex_82.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Regular_ChartLeviThGe_proof_8dd34c3fa381
import Theorems.hex_6f.hex_23.Thm_P2M_GroundTheory_Heights__Heights_Inter_PFHoriz_proof_6881e5826e1b
import Theorems.hex_b4.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Inter_PushforwardProjLineFlag_proof_0ad55c9298fb
import Theorems.hex_6c.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_InvEntryBound_proof_a14a7dfcd888
import Theorems.hex_06.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_InvEntryDeriv_proof_53682d2e3ca1
import Theorems.hex_7d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_LogDetGramDeriv_proof_744363b5faa9
import Theorems.hex_6f.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PushDown_proof_4c1d2e47dc3b
import Theorems.hex_9e.hex_62.Thm_P2M_GroundTheory_Heights__Heights_MatrixDetDeriv_proof_956b2a556dd4
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_ce.hex_d8.Thm_P2M_GroundTheory_Heights__Heights_Regular_ChartComparison_proof_cb37c5d74969
import Theorems.hex_27.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_full_b72b8c5abd7e
import Theorems.hex_90.hex_71.Thm_P2M_GroundTheory_Heights__Heights_Regular_CutoffsExist_proof_f4ff773d4377
import Theorems.hex_c1.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Regular_ExpQuadMonomial_proof_22b86a7bc476
import Theorems.hex_7a.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_full_df930b4dcf3b
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8
import Theorems.hex_33.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Regular_HodgeDerivative_proof_27abaefb27c3
import Theorems.hex_f7.hex_9a.Thm_P2M_GroundTheory_Heights__Heights_Regular_ImTauBounds_proof_397d8edaeedc
import Theorems.hex_7c.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_full_d0178664207b
import Theorems.hex_6a.hex_da.Thm_P2M_GroundTheory_Heights__Heights_Regular_KernelPositive_proof_687b7bbd009c
import Theorems.hex_e7.hex_98.Thm_P2M_GroundTheory_Heights__Heights_Regular_LogLogRegularisation_proof_3bd5ae614b76
import Theorems.hex_d1.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_full_c3e604badf01
import Theorems.hex_ae.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Regular_MollifiedLowerBound_proof_5068d8d26e40
import Theorems.hex_13.hex_03.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxLowerBound_proof_6d4135254189
import Theorems.hex_29.hex_21.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_full_d24d8bc940bf
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_Regular_PolyMaxOscillation_proof_a78a3cff7a91
import Theorems.hex_19.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_Regular_Tau0Holomorphic_proof_f5a6b6c21e9e
import Theorems.hex_20.hex_b6.Thm_P2M_GroundTheory_Heights__Heights_Regular_TruncPsh_proof_d6e40ba6d28d
import Theorems.hex_f7.hex_a4.Thm_P2M_GroundTheory_Heights__Heights_Regular_TruncTransfer_proof_7e8a7e57ed7a
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights.AnalyticLimit
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X] [T2Space X] (A : FinHolAtlas e X) (R : GroundTheory.Heights₂.Heights.Regular.RegChartData A) (Θ : LocPot X), IsPotential A Θ → IsPosPot A Θ → ∀ (P : Fin e → LocPot X) (C : ℝ), (∀ i, IsPotential A (P i)) → ∃ CE : ℝ, ∀ f : Fin e → X → ℝ, (∀ i, A.Smooth (f i)) → (∀ i, IsPsh A (P i + LocPot.ofFun (f i))) → (∀ i, ∀ x ∈ R.Yo, |f i x| ≤ C + C * Real.log (R.r x)) → (∀ i, ∀ x ∈ R.Yo, f i x ≤ C) → GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogBound A R.Yo R.r (fun i => P i + LocPot.ofFun (f i)) CE := by
  intro e X _ _ _ A R Θ hΘ hΘp P C hP
  have hSmooth : ListTailLogSmooth.Statement :=
    ListTailLogSmooth.proof
      (GroundTheory.Heights₂.Heights.ForSecondHalf.ListTailLog.of_lemmaETailMass lemmaETailMass)
  let R₁ := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.RegChartData.ofRegular R Θ hΘ hΘp
  let R' := regChartShift R₁
  have hconst : A.Smooth (fun _ : X => C) := fun j => contDiffOn_const
  let th : Fin e → LocPot X := fun i => P i + LocPot.ofFun (fun _ => C)
  have hth : ∀ i, IsPotential A (th i) := fun i =>
    isPotentialAdd A _ _ (hP i) (isPotential_ofFun A _ hconst)
  obtain ⟨Om, hOm⟩ := BoundingKaehler.full e A ⟨Θ, hΘ, hΘp⟩ e th hth
  obtain ⟨CE, hCE⟩ := hSmooth A R' Om (3 * |C|)
  refine ⟨CE, fun f hf hpsh habs hle => ?_⟩
  let u : Fin e → X → ℝ := fun i x => f i x - C
  have hu : ∀ i, A.Smooth (u i) := fun i j => (hf i j).sub contDiffOn_const
  have hφ : ∀ i, (potForm (th i) (u i)).φ = (P i + LocPot.ofFun (f i)).φ := by
    intro i
    funext x y
    show (P i).φ x y + C + (f i y - C) = (P i).φ x y + f i y
    ring
  have hnn : ∀ i, FormNonneg A R.Yo (P i + LocPot.ofFun (f i)) := fun i x k y hy w =>
    hpsh i x k y ⟨hy.1, hy.2.2⟩ w
  have hform : ∀ i, IsSmoothPotForm A R'.Yo R'.r Om (3 * |C|) (th i) (u i) := by
    intro i
    refine ⟨⟨hth i, (hOm i).1, (hOm i).2, ?_, ?_, ?_, ?_, Or.inl (hu i)⟩, hu i⟩
    · exact fun j => (hu i j).mono fun y hy => ⟨hy.1, trivial⟩
    · intro x hx
      have := hle i x hx
      show f i x - C ≤ 0
      linarith
    · intro x hx
      have hx' : x ∈ R.Yo := hx
      have h1 : 1 ≤ R.r x := R.one_le_r x hx'
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have := Real.add_one_le_exp (1 : ℝ)
        linarith
      have hL : Real.log (R.r x) ≤ Real.log (R.r x + (Real.exp 1 - 1)) :=
        Real.log_le_log (by linarith) (by linarith)
      have hL1 : 1 ≤ Real.log (R.r x + (Real.exp 1 - 1)) := by
        have h2 : Real.log (Real.exp 1) ≤ Real.log (R.r x + (Real.exp 1 - 1)) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith)
        rwa [Real.log_exp] at h2
      have hL0 := Real.log_nonneg h1
      have hf' : -(C + C * Real.log (R.r x)) ≤ f i x := by
        have := (neg_abs_le (f i x))
        linarith [habs i x hx']
      have hc1 : C * Real.log (R.r x) ≤ |C| * Real.log (R.r x + (Real.exp 1 - 1)) :=
        mul_le_mul (le_abs_self C) hL hL0 (abs_nonneg C)
      have hc2 : |C| ≤ |C| * Real.log (R.r x + (Real.exp 1 - 1)) :=
        le_mul_of_one_le_right (abs_nonneg _) hL1
      have hc3 := le_abs_self C
      show -(3 * |C| * Real.log (R.r x + (Real.exp 1 - 1))) ≤ f i x - C
      linarith
    · intro x k y hy w
      have := hnn i x k y ⟨hy.1, hy.2.1, hy.2.2.1⟩ w
      rw [hφ i]
      exact this
  have hB := hCE th u hform
  have hpot : ∀ i, IsPotential A (P i + LocPot.ofFun (f i)) := fun i =>
    isPotentialAdd A _ _ (hP i) (isPotential_ofFun A _ (hf i))
  have hB' : TailLogBound A R.Yo R'.r (fun i => P i + LocPot.ofFun (f i)) CE :=
    tailLogBound_of_φ_eq A _ _ hφ CE hB
  exact tailLogBound_of_le (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.isOpen_Yo_regular R)
    (regChartData_continuousOn_r R₁) (r' := R'.r)
    (fun x _ => by
      show R.r x ≤ R.r x + (Real.exp 1 - 1)
      linarith [Real.add_one_le_exp (1 : ℝ)])
    hpot hnn hB'
end GlobalTheory.CompanionTheory.Ar.Giv
