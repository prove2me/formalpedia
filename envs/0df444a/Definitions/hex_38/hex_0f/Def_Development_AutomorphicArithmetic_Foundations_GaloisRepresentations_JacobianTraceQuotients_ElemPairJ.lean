-- Prove2me | Definitions.hex_38.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_ElemPairJ
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_JacobianTraceQuotients_ElemPairJ
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T02:35:25.348585+00:00
-- url     : https://prove2.me/theorems/380f73a0-62a6-5c1c-afc9-a69ca8e3df70
-- title:
--   Elem Pair J
-- statement:
--   Definitions and structural lemmas for Elem Pair J, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/JacobianTraceQuotients/ElemPairJ.lean

import Definitions.hex_93.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_PowerMatchingTraces_MatchCut
import Definitions.hex_93.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalDoubleCosets_SgMemUnipB
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_e1.hex_a2.Thm_Formalism_BasicNotions_DGamMink_fact
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_22.hex_2b.Thm_Formalism_GM_M_SSD_Good_prod
import Theorems.hex_99.hex_fb.Thm_Formalism_GM_M_SSD_SFree_prod
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_62.hex_01.Thm_Formalism_L2_Col_CoordAt_comp
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_c2.hex_ac.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_prod
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_7b.hex_e8.Thm_Formalism_L2_Geo_Def_G1_IsFrame_map
import Theorems.hex_5a.hex_22.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_sat
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_3e.hex_5c.Thm_Formalism_L2_SG_Pf_NormUnitsOrthogonality_NU_prod
import Theorems.hex_e5.hex_86.Thm_Formalism_L2_Th1_E_Tor_restrict
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_43.hex_07.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_prod
import Theorems.hex_a7.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_prod
import Theorems.hex_28.hex_36.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_prod
import Theorems.hex_78.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_prod
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_7b.hex_29.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_prod
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_20.hex_5b.Thm_Formalism_MainNotions_LevelRaisingOperators_LogD_prod
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_d9.hex_11.Thm_Formalism_MainNotions_N_K_Norm_IsConjM_comp
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_a2.hex_0e.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_prod
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_a9.hex_3b.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_prod
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8e.hex_68.Thm_GlobalTheory_EndCalc_Rep_cmp
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_Fc_Row_map
import Theorems.hex_b0.hex_c5.Thm_GlobalTheory_FinWeilO_IsLatRep_cont
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_f4.hex_c1.Thm_GlobalTheory_FrameCmp_Bas_cmp
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_78.hex_d2.Thm_GlobalTheory_GalChar_IsGal_cont
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_83.hex_4f.Thm_GlobalTheory_LamTie_IsLam_range
import Theorems.hex_ad.hex_fe.Thm_GlobalTheory_LastSteps_Good_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_6d.hex_47.Thm_GlobalTheory_MoveCalc_Carry_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_e5.hex_36.Thm_GlobalTheory_QNormal_IntHom_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_12.hex_6b.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_up
import Theorems.hex_5a.hex_24.Thm_GlobalTheory_TripleGlue_DensePart_restrict
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_7b.hex_64.Thm_GlobalTheory_UT_CoefVal_HV_cmp
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_ba.hex_13.Thm_GlobalTheory_VB_IsVB_restrict
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6b.hex_d5.Thm_GlobalTheory_WeilMul_CommV_restrict
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_5f.hex_88.Thm_GlobalTheory_ZM_CycBase_cyc
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_2f.hex_f6.Thm_GroundTheory_Automorphic_HarishChandra_TopClose_prod
import Theorems.hex_55.hex_b0.Thm_GroundTheory_Automorphic_Sobolev_HasOrder_comp
import Theorems.hex_9a.hex_48.Thm_GroundTheory_Automorphic_Sobolev_IsLocal_comp
import Theorems.hex_a5.hex_9a.Thm_GroundTheory_Automorphic_Sobolev_OpBound_comp
import Theorems.hex_5b.hex_5a.Thm_GroundTheory_Automorphic_Whittaker_GoodPiece_up
import Theorems.hex_5e.hex_ab.Thm_P2M_Formalism_BasicNotions_Examples__NZ_IsZPow_prod_eef26cbcc0b2
import Theorems.hex_55.hex_7d.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdHom_comp_e56caf253ac3
import Theorems.hex_a8.hex_91.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdNice_comp_05c907947cd1
import Theorems.hex_f2.hex_83.Thm_P2M_Formalism_MainNotions_BridgeLemma__wdPin_comp_f04e52f7cbd6
import Theorems.hex_91.hex_c5.Thm_PI_LocLatSat_UnitaryGroupMassFormula_sat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_23.hex_0d.Thm_ReciprocityTheory_L2DbarEstimates_I_fixed
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
import Theorems.hex_8d.hex_8d.Thm_ReciprocityTheory_MultiplicativeHeights_BlockPoly_restrict
import Theorems.hex_a9.hex_54.Thm_ReciprocityTheory_PGsh_Up_MulStable_prod
import Theorems.hex_df.hex_47.Thm_UpperTheory_CBC_SatakeParameterExistence_cx
import Theorems.hex_98.hex_41.Thm_UpperTheory_Reformulated_B_Gr23_abs
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Filter ValuativeRel
open GroundTheory.Automorphic (GLnLocal.integralGL)
open GroundTheory.Global GroundTheory.Global.SemiLocal
open UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.C UpperTheory.ConvolutionTheory.Loc GlobalTheory.PRep GlobalTheory.CuspRep GlobalTheory.SmGL GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.V.Published UpperTheory.CBC
open UpperTheory.Gal.LocD UpperTheory.Gal.InertialTypesAlt.G
open scoped Classical
namespace UpperTheory.Gal.Join
section Local
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
def Dom (t : Fin n → kˣ) : Prop := ∀ i j, i < j → valuation k (t i : k) ≤ valuation k (t j : k)
structure IwLev (K : Subgroup (GL (Fin n) k)) : Prop where
  co : CO K
  fact : ∀ g ∈ K, ∃ u ∈ K ⊓ unipB k (Fin n), ∃ d, diagT k (Fin n) d ∈ K ∧ ∃ c ∈ K ⊓ unipBLower k (Fin n),
    g = u * diagT k (Fin n) d * c
  up : ∀ t, Dom t → ∀ u ∈ K ⊓ unipB k (Fin n), diagT k (Fin n) t * u * (diagT k (Fin n) t)⁻¹ ∈ K
  low : ∀ t, Dom t → ∀ c ∈ K ⊓ unipBLower k (Fin n), (diagT k (Fin n) t)⁻¹ * c * diagT k (Fin n) t ∈ K
def dcos (K : Subgroup (GL (Fin n) k)) (t : Fin n → kˣ) : Set (GL (Fin n) k) :=
  {g | ∃ a ∈ K, ∃ b ∈ K, g = a * diagT k (Fin n) t * b}
def el (K : Subgroup (GL (Fin n) k)) (t : Fin n → kˣ) : GL (Fin n) k → ℂ := (dcos K t).indicator fun _ => 1
variable {V : Type} [AddCommGroup V] [Module ℂ V]
def imK (π : Representation ℂ (GL (Fin n) k) V) (K : Subgroup (GL (Fin n) k)) : Submodule ℂ (Jacquet π (unipB k (Fin n))) :=
  (fixed π K).map (twKer π (unipB k (Fin n)) 1).mkQ
def IsExp (π : Representation ℂ (GL (Fin n) k) V) (μ : (Fin n → kˣ) →* ℂˣ) : Prop :=
  ∃ y : Jacquet π (unipB k (Fin n)), y ≠ 0 ∧ ∀ t, jacB π t y = (μ t : ℂ) • y
end Local
def trIn {X : Type} [AddCommGroup X] [Module ℂ X] (P : Submodule ℂ X) (T : X →ₗ[ℂ] X) : ℂ :=
  if h : ∀ y ∈ P, T y ∈ P then LinearMap.trace ℂ P (T.restrict h) else 0
structure IsNorm {k k' : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    [Field k'] [ValuativeRel k'] [TopologicalSpace k'] [IsNonarchimedeanLocalField k'] (ι : k →+* k') (σ : k' ≃+* k') (l : ℕ)
    (N : k'ˣ →* kˣ) : Prop where
  cyc : Cyc σ l
  prod : ∀ x, ι (N x : k) = ∏ i ∈ Finset.range l, σ^[i] (x : k')
  cont : Continuous N
  abs : ∀ x, GlobalTheory.SplitWeil.nabs k (N x) = GlobalTheory.SplitWeil.nabs k' x
def nT {A B : Type} [CommGroup A] [CommGroup B] (n : ℕ) (N : A →* B) : (Fin n → A) →* (Fin n → B) := N.compLeft (Fin n)
def ForInert (p : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (_ : E ≃ₐ[F] E) (_ : ℕ) (v : Pl F) (w : PlacesOver E v) (_ : w.1.adicCompletion E ≃+* w.1.adicCompletion E)
    (_ : (w.1.adicCompletion E)ˣ →* (v.adicCompletion F)ˣ), Prop) : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime → ∀ n : ℕ, 0 < n →
    ∀ (v : Pl F) (w : PlacesOver E v), ¬ GM.Split E v → ∀ σw N, IsLocGal (n := n) σ w (Loc.sg σw) →
      IsNorm (completionMap v w.1) σw (Module.finrank F E) N → p F E σ n v w σw N
def LocGal : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [IsGalois F E] [IsTotallyComplex F]
    [IsTotallyComplex E] (σ : E ≃ₐ[F] E), (∀ τ, τ ∈ Subgroup.zpowers σ) → (Module.finrank F E).Prime →
    ∀ (v : Pl F) (w : PlacesOver E v), ¬ GM.Split E v → ∃ σw N, (∀ n, IsLocGal (n := n) σ w (Loc.sg σw)) ∧
      IsNorm (completionMap v w.1) σw (Module.finrank F E) N ∧
      ∀ x, (N x : v.adicCompletion F) = (letI := (completionMap v w.1).toAlgebra; Algebra.norm (v.adicCompletion F) (x : w.1.adicCompletion E))
def ElemPairJ : Prop := ForInert fun _ E _ _ _ _ _ _ _ σ n v w σw N =>
  ∀ (U' : Subgroup (Gw n w.1)) (U : Subgroup (Gw n v)), IsOpen (U' : Set (Gw n w.1)) → IsOpen (U : Set (Gw n v)) →
    ∃ K' ≤ U', ∃ K ≤ U, IwLev K' ∧ IwLev K ∧ (∀ g, Loc.sg σw g ∈ K' ↔ g ∈ K') ∧ ∃ (c : ℂ) (t₀ : Fin n → (w.1.adicCompletion E)ˣ),
      c ≠ 0 ∧ Strict t₀ ∧ ∀ t, Dom t → GM.MatchAt σ v c (fun g => el K' (t₀ * t) (GM.cmp w g)) (el K (nT n N (t₀ * t))) ∧
        dcos K (nT n N (t₀ * t)) ⊆ normSet E n v
def ForLift (p : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (n : ℕ) (v : Pl F)
    (w : PlacesOver E v) (_ : w.1.adicCompletion E ≃+* w.1.adicCompletion E)
    (_ : (w.1.adicCompletion E)ˣ →* (v.adicCompletion F)ˣ) (_ : SmIrr (Gw n v)) (_ : SmIrr (Gw n w.1)), Prop) : Prop :=
  ForInert fun F E _ _ _ _ _ _ _ _ n v w σw N =>
    ∀ (π : CuspSub F n) (P : CuspSub E n), (∀ g : E ≃ₐ[F] E, (Cusp.cx P).ConjIso g.toRingEquiv) →
      WeakBC (Cusp.cx π).sat (Cusp.cx P).sat → ∀ τ τ', (Cusp.cx π).locComp v τ → (Cusp.cx P).locComp w.1 τ' → p F E n v w σw N τ τ'
def CoreId : Prop := ForLift fun _ E _ _ _ _ _ n v w σw N τ τ' =>
  ∃ (A : τ'.V →ₗ[ℂ] τ'.V) (hA : Semi σw τ'.ρ A), A ≠ 0 ∧
    ∀ (U' : Subgroup (Gw n w.1)) (U : Subgroup (Gw n v)), IsOpen (U' : Set (Gw n w.1)) → IsOpen (U : Set (Gw n v)) →
      ∃ K' ≤ U', ∃ K ≤ U, IwLev K' ∧ IwLev K ∧ (∀ g, Loc.sg σw g ∈ K' ↔ g ∈ K') ∧ ∃ (c : ℂ) (t₀ : Fin n → (w.1.adicCompletion E)ˣ),
        c ≠ 0 ∧ ∀ t, Dom t → trIn (imK τ'.ρ K') (jacB τ'.ρ (t₀ * t) ∘ₗ jacA hA) = c * trIn (imK τ.ρ K) (jacB τ.ρ (nT n N (t₀ * t)))
def LiftExp : Prop := ForLift fun _ _ _ _ _ _ _ n _ _ _ N τ τ' => ∀ μ, IsExp τ.ρ μ → IsExp τ'.ρ (μ.comp (nT n N))
def DescExp : Prop := ForLift fun _ E _ _ _ _ _ n _ w σw N τ τ' =>
  ∀ ω' : Fin n → (w.1.adicCompletion E)ˣ →* ℂˣ, (∀ i, IsSmoothChar (ω' i)) → (∀ i, Inv σw (ω' i)) →
    IsSubquotient τ'.ρ (prinSeries ω') → ∀ μ', IsExp τ'.ρ μ' → ∃ μ, IsExp τ.ρ μ ∧ μ.comp (nT n N) = μ'
def LiftGood : Prop := ForLift fun F _ _ _ _ _ _ n v _ _ N τ τ' =>
  ∀ ω : Fin n → (v.adicCompletion F)ˣ →* ℂˣ, (∀ i, IsSmoothChar (ω i)) → IsSubquotient τ.ρ (prinSeries ω) →
    IsSubquotient τ'.ρ (prinSeries fun i => (ω i).comp N)
def DescGood : Prop := ForLift fun F E _ _ _ _ _ n v w σw N τ τ' =>
  ∀ ω' : Fin n → (w.1.adicCompletion E)ˣ →* ℂˣ, (∀ i, IsSmoothChar (ω' i)) → (∀ i, Inv σw (ω' i)) →
    IsSubquotient τ'.ρ (prinSeries ω') → ∃ ω : Fin n → (v.adicCompletion F)ˣ →* ℂˣ, (∀ i, IsSmoothChar (ω i)) ∧
      (∀ i, (ω i).comp N = ω' i) ∧ IsSubquotient τ.ρ (prinSeries ω)
end UpperTheory.Gal.Join


