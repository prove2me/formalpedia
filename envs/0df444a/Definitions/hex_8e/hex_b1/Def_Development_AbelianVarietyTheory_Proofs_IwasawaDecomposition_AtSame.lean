-- Prove2me | Definitions.hex_8e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtSame
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AtSame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T12:50:27.623883+00:00
-- url     : https://prove2.me/theorems/8eb18ded-e299-5ffa-b4bb-6dd1e1aa3d08
-- title:
--   At Same
-- statement:
--   Definitions and structural lemmas for At Same, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AtSame.lean

import Mathlib
import Definitions.hex_02.hex_71.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WithLocPre
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_c5.hex_70.Thm_Formalism_CyclotomicNorms_PrismSpan_comm
import Theorems.hex_28.hex_40.Thm_Formalism_DivisionValues_GluingInclusion_sep
import Theorems.hex_22.hex_62.Thm_Formalism_FG_FormalGroupCoefficients_comm
import Theorems.hex_d3.hex_6e.Thm_Formalism_FG_FormalGroupCoefficients_inj
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_33.hex_58.Thm_Formalism_FourierDecayAlt_P_ClosureOperators_gen
import Theorems.hex_d9.hex_44.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_ch
import Theorems.hex_13.hex_35.Thm_Formalism_FourierDecayAlt_P_Dual_alg
import Theorems.hex_4a.hex_94.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Far_arith
import Theorems.hex_88.hex_41.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_arith
import Theorems.hex_2f.hex_00.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_psi_eq
import Theorems.hex_ac.hex_17.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_split
import Theorems.hex_bf.hex_c2.Thm_Formalism_FourierDecayAlt_P_G9_gen
import Theorems.hex_02.hex_7c.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_sep
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_51.hex_a5.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_one
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_06.hex_96.Thm_Formalism_FourierDecayAlt_P_MAx1_ec
import Theorems.hex_29.hex_03.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_ringSpec_normalisedCharacter_eq
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_c4.hex_15.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_ringSpec_normalisedCharacter_eq
import Theorems.hex_25.hex_98.Thm_Formalism_FourierDecayAlt_P_MAx3_R_Side_inj
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_a0.hex_c6.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_one
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_89.hex_57.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_sep
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_fb.hex_60.Thm_Formalism_FourierDecayAlt_P_Qx8_GoodOp_rep
import Theorems.hex_76.hex_a2.Thm_Formalism_FourierDecayAlt_P_Qx8_Sm_comm
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_dc.hex_c5.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_one
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_23.hex_9b.Thm_Formalism_G0_TypeIIUpP_arith
import Theorems.hex_4b.hex_cf.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_one
import Theorems.hex_b7.hex_4a.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_prod
import Theorems.hex_52.hex_35.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_one
import Theorems.hex_b9.hex_7f.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_prod
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_5d.hex_b5.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_prod
import Theorems.hex_c9.hex_d0.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_SpanImageLemmas_split
import Theorems.hex_a9.hex_74.Thm_Formalism_L2_Col_IsOver_conj
import Theorems.hex_ba.hex_e7.Thm_Formalism_L2_Col_KernelArgumentHypothesisScalar_prod
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_25.hex_38.Thm_Formalism_L2_DIV_QLocJoint_div
import Theorems.hex_fa.hex_66.Thm_Formalism_L2_G_Cmp_ValRat_all
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_a1.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_div
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_01.hex_4b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SC_gen
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta
import Theorems.hex_68.hex_0d.Thm_Formalism_L2_Ker_IntOff_one
import Theorems.hex_af.hex_79.Thm_Formalism_L2_Ker_U_eq
import Theorems.hex_cc.hex_6e.Thm_Formalism_L2_NChoiceTied_Q_eq
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_02.hex_c3.Thm_Formalism_L2_S_del_eq
import Theorems.hex_dd.hex_a1.Thm_Formalism_L2_Th1_D_FormalExponential_inj
import Theorems.hex_f5.hex_cf.Thm_Formalism_L2_Th1_F_EndoZ_T_prod
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_af.hex_9e.Thm_Formalism_LT_CoeffP_Bd_one
import Theorems.hex_b2.hex_5f.Thm_Formalism_LatticeIndexTer_LatticeIndexDeterminant_arith
import Theorems.hex_68.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_LocGen_one
import Theorems.hex_ad.hex_98.Thm_Formalism_MainNotions_ExistsIdealDenominator_ConjPl_inj
import Theorems.hex_64.hex_c8.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_prod
import Theorems.hex_3c.hex_75.Thm_Formalism_MainNotions_ExistsIdealDenominator_Per_prod
import Theorems.hex_0b.hex_b9.Thm_Formalism_MainNotions_LemmaBAlt_HomD_one
import Theorems.hex_f9.hex_a7.Thm_Formalism_MainNotions_N_KillingConditions_WildPf_IsWild_one
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_PlaneGram_CostOK_prod
import Theorems.hex_d5.hex_77.Thm_Formalism_MainNotions_PlaneGram_Slope_one
import Theorems.hex_30.hex_2c.Thm_Formalism_MainNotions_PlaneGram_Slope_prod
import Theorems.hex_46.hex_4c.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_split
import Theorems.hex_b1.hex_af.Thm_Formalism_MainNotions_TwConjAt_twI_conj
import Theorems.hex_b2.hex_9c.Thm_Formalism_MainNotions_TwGoodAll_one
import Theorems.hex_e2.hex_67.Thm_Formalism_NG_QuotientPowerLengths_split
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_b3.hex_40.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_one
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_1c.hex_09.Thm_Formalism_QuantumDeterminants_GBasic_sig_inj
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_38.hex_7f.Thm_GlobalTheory_ActValues_psi_eq
import Theorems.hex_53.hex_37.Thm_GlobalTheory_AffineThickening_Lifts_one
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_4c.hex_96.Thm_GlobalTheory_ConstLie_Tr_inj
import Theorems.hex_6b.hex_fd.Thm_GlobalTheory_CuspGL_psi_eq
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_DatumLaw_IsMul_div
import Theorems.hex_af.hex_8e.Thm_GlobalTheory_EX_HostVal_split
import Theorems.hex_36.hex_cd.Thm_GlobalTheory_EX_OB_ChGood_level
import Theorems.hex_a1.hex_12.Thm_GlobalTheory_EndCalc_Rep_one
import Theorems.hex_82.hex_55.Thm_GlobalTheory_Ex_FamVal_psi_eq
import Theorems.hex_06.hex_30.Thm_GlobalTheory_Ex_OneGen_UnivBasis_inj
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_e1.hex_7d.Thm_GlobalTheory_FrameCmp_Rel_one
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_ce.hex_ee.Thm_GlobalTheory_GLq_LabelModel_level
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_26.hex_6d.Thm_GlobalTheory_GenericIso_GenericRel_one
import Theorems.hex_4e.hex_42.Thm_GlobalTheory_Glob_PerTie_data
import Theorems.hex_6e.hex_e7.Thm_GlobalTheory_GroupGlue_MulCompat_one
import Theorems.hex_63.hex_ca.Thm_GlobalTheory_HasUnitLeadingExpansion_one
import Theorems.hex_2c.hex_25.Thm_GlobalTheory_HermFrame_IsHermFrame_one
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_8f.hex_b9.Thm_GlobalTheory_KeyFam_PerLev_level
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_80.hex_1c.Thm_GlobalTheory_LamTie_TeichTriv_one
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_38.hex_b8.Thm_GlobalTheory_LocDerExt_sep
import Theorems.hex_81.hex_93.Thm_GlobalTheory_MemLoc_CrisUnique_sep
import Theorems.hex_f8.hex_5e.Thm_GlobalTheory_Mem_Chr_HChar_HasInfQ_div
import Theorems.hex_e3.hex_2a.Thm_GlobalTheory_Mem_Chr_HChar_HasInf_div
import Theorems.hex_71.hex_25.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_div
import Theorems.hex_f9.hex_cc.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_xi_inj
import Theorems.hex_44.hex_a7.Thm_GlobalTheory_Mem_Col2_LevOk_level
import Theorems.hex_23.hex_a5.Thm_GlobalTheory_Mem_Col2_Reads_inj
import Theorems.hex_40.hex_9b.Thm_GlobalTheory_Mem_R3_GoodSet_irr
import Theorems.hex_5b.hex_5d.Thm_GlobalTheory_Mem_Top_Ctx_Good_level
import Theorems.hex_6e.hex_30.Thm_GlobalTheory_MulSupp_level
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_93.hex_95.Thm_GlobalTheory_QBox_SV_prod
import Theorems.hex_63.hex_88.Thm_GlobalTheory_RelExp_HolAt_one
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_05.hex_56.Thm_GlobalTheory_SecRingIso_FnCorresp_one
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_59.hex_4d.Thm_GlobalTheory_SeriesTie_CellTie_thU_empty
import Theorems.hex_17.hex_d7.Thm_GlobalTheory_SeriesTie_ExportTie_delU_ine
import Theorems.hex_b2.hex_87.Thm_GlobalTheory_SeriesTie_ExportTie_thU_empty
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_68.hex_76.Thm_GlobalTheory_ShFam_UnfFam_U_eq
import Theorems.hex_08.hex_e4.Thm_GlobalTheory_SmGL_IsProductIso_comm
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_06.hex_70.Thm_GlobalTheory_Specialise_Specializes_one
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_ThetaAlgebraic_Gen_prod
import Theorems.hex_d4.hex_19.Thm_GlobalTheory_ThetaBundleSym_HasFactor_level
import Theorems.hex_e2.hex_86.Thm_GlobalTheory_ThetaConj_IsLat_conj
import Theorems.hex_a0.hex_33.Thm_GlobalTheory_ThetaConj_ProdLin_Rel_prod
import Theorems.hex_94.hex_61.Thm_GlobalTheory_ThetaInversion_chi
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_c5.hex_10.Thm_GlobalTheory_UT_CoefField_HE_one
import Theorems.hex_77.hex_af.Thm_GlobalTheory_UT_CoefVal_HV_one
import Theorems.hex_fb.hex_e2.Thm_GlobalTheory_UT_CoefVal_sep
import Theorems.hex_5c.hex_c0.Thm_GlobalTheory_UT_MixedConv_level
import Theorems.hex_26.hex_a9.Thm_GlobalTheory_UT_PhiOrder_Rep_one
import Theorems.hex_ac.hex_b8.Thm_GlobalTheory_UT_PhiOrder_Rep_prod
import Theorems.hex_14.hex_3a.Thm_GlobalTheory_UT_ProdConv_level
import Theorems.hex_0a.hex_1a.Thm_GlobalTheory_UT_SymFrame_eta_eq
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_79.hex_1a.Thm_GlobalTheory_UnivCharIne_delU_ine
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_19.hex_d0.Thm_GlobalTheory_WeightTwo_level
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split
import Theorems.hex_5a.hex_e7.Thm_PI_StabSplit_Alg_comm
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_bd.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_inj
import Theorems.hex_42.hex_d6.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Nb_irr
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_c3.hex_bf.Thm_ReciprocityTheory_L2DbarEstimates_F_choice
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_e2.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_Y_LeviFormQuadraticSums_arith
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw
import Theorems.hex_6a.hex_84.Thm_ReciprocityTheory_ReducedBases_T2_Q_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
open GlobalTheory.HeightCounting GlobalTheory.Mem.R3.Tr
noncomputable section
namespace GlobalTheory.LayerMove
set_option maxHeartbeats 4000000
variable {D : D7} (m : Mv D) {hL : GlobalTheory.Published.LocalLanglandsGL}
def Mv.all {C : NChoice D} (a : NAllC D C) : NAllC m.D (m.ch C) := @_root_.GlobalTheory.HeightCounting.NAllC.mk (_) (_)
    (gal := @_root_.Formalism.L2.NGalTied.mk (_)
      (fr := @_root_.Formalism.L2.OmFrame.mk (_)
        (jE := (by with_unfolding_all exact (a.gal.fr.jE :)))
        (eOm := (by with_unfolding_all exact (a.gal.fr.eOm :)))
        (comm := (by with_unfolding_all exact (a.gal.fr.comm :))))
      (lp := @_root_.Formalism.L2.LPTiedPlaceholder.mk (_))
      (mt := @fun x1 => @fun x2 => @fun x3 => @fun x4 => @_root_.Formalism.L2.MtReal.mk (_) (_) (_)
        (wt := (by with_unfolding_all exact ((@_root_.Formalism.L2.NGalTied.mt (_) a.gal ((x1)) ((x2)) ((x3)) ((x4))).wt : _)))
        (J := (by with_unfolding_all exact ((@_root_.Formalism.L2.NGalTied.mt (_) a.gal ((x1)) ((x2)) ((x3)) ((x4))).J : _)))
        (χ := (by with_unfolding_all exact ((@_root_.Formalism.L2.NGalTied.mt (_) a.gal ((x1)) ((x2)) ((x3)) ((x4))).χ : _)))
        (J_open := (by with_unfolding_all exact ((@_root_.Formalism.L2.NGalTied.mt (_) a.gal ((x1)) ((x2)) ((x3)) ((x4))).J_open : _)))
        (real := (by with_unfolding_all exact ((@_root_.Formalism.L2.NGalTied.mt (_) a.gal ((x1)) ((x2)) ((x3)) ((x4))).real : _)))
        (real_inj := (by with_unfolding_all exact ((@_root_.Formalism.L2.NGalTied.mt (_) a.gal ((x1)) ((x2)) ((x3)) ((x4))).real_inj : _)))
        (real_range := (by with_unfolding_all exact ((@_root_.Formalism.L2.NGalTied.mt (_) a.gal ((x1)) ((x2)) ((x3)) ((x4))).real_range : _))))
      (hecke := @_root_.Formalism.L2.HeckeTied.mk (_) (_)
        (J_hyp := (by with_unfolding_all exact (a.gal.hecke.J_hyp :)))
        (hT := (by with_unfolding_all exact (a.gal.hecke.hT :)))
        (sameO := (by with_unfolding_all exact (a.gal.hecke.sameO :)))
        (sep := (by with_unfolding_all exact (a.gal.hecke.sep :)))
        (Q_conj := (by with_unfolding_all exact (a.gal.hecke.Q_conj :)))
        (Q_same := (by with_unfolding_all exact (a.gal.hecke.Q_same :))))
      (av := @_root_.Formalism.L2.AVTied.mk (_) (_)
        (S := (by with_unfolding_all exact (a.gal.av.S :)))
        (irr := (by with_unfolding_all exact (a.gal.av.irr :)))
        (inj := (by with_unfolding_all exact (a.gal.av.inj :)))
        (surj := (by with_unfolding_all exact (a.gal.av.surj :)))
        (typeV := (by with_unfolding_all exact (a.gal.av.typeV :)))
        (ptV := (by with_unfolding_all exact (a.gal.av.ptV :))))
      (au := @_root_.Formalism.L2.AUTied.mk (_) (_) (_) (_)
        (cls := (by with_unfolding_all exact (a.gal.au.cls :)))
        (surj := (by with_unfolding_all exact (a.gal.au.surj :)))
        (iso := (by with_unfolding_all exact (a.gal.au.iso :)))
        (mult := (by with_unfolding_all exact (a.gal.au.mult :)))
        (sph := (by with_unfolding_all exact (a.gal.au.sph :)))
        (sat := (by with_unfolding_all exact (a.gal.au.sat :)))
        (clsWt := (by with_unfolding_all exact (a.gal.au.clsWt :)))
        (surjWt := (by with_unfolding_all exact (a.gal.au.surjWt :)))
        (isoWt := (by with_unfolding_all exact (a.gal.au.isoWt :)))
        (wt := (by with_unfolding_all exact (a.gal.au.wt :)))
        (infW := (by with_unfolding_all exact (a.gal.au.infW :)))
        (emb := (by with_unfolding_all exact (a.gal.au.emb :))))
      (rational := (by with_unfolding_all exact (a.gal.rational :)))
      (tup := (by with_unfolding_all exact (a.gal.tup :)))
      (level := @_root_.Formalism.L2.LevelTied.mk (_) (_) (_)
        (prod := (by with_unfolding_all exact (a.gal.level.prod :)))
        (para := (by with_unfolding_all exact (a.gal.level.para :)))
        (uni := (by with_unfolding_all exact (a.gal.level.uni :)))
        (wt := (by with_unfolding_all exact (a.gal.level.wt :)))
        (hyp := (by with_unfolding_all exact (a.gal.level.hyp :)))))
    (n := @_root_.Formalism.L2.NormalizedHeckeDataPlaceholder.mk (_))
    (loc := @_root_.Formalism.L2.LocTied.mk (_)
      (arith := (by with_unfolding_all exact (a.loc.arith :)))
      (nbr := (by with_unfolding_all exact (a.loc.nbr :)))
      (ntwbr := (by with_unfolding_all exact (a.loc.ntwbr :))))
    (data := @_root_.Formalism.L2.NormalizedDataCompatibility.mk (_)
      (bj := (by with_unfolding_all exact (a.data.bj :)))
      (bj_span := (by with_unfolding_all exact (a.data.bj_span :)))
      (bj_rel := (by with_unfolding_all exact (a.data.bj_rel :))))
    (cover := @_root_.Formalism.L2.NormalizedLocalCompatibility.mk (_) (_)
      (B := @_root_.Formalism.L2.NLocBase.mk (_) (_)
        (Oc := (by with_unfolding_all exact (a.cover.B.Oc :)))
        (ringOc := (by with_unfolding_all exact (a.cover.B.ringOc :)))
        (domOc := (by with_unfolding_all exact (a.cover.B.domOc :)))
        (dvrOc := (by with_unfolding_all exact (a.cover.B.dvrOc :)))
        (ec := (by with_unfolding_all exact (a.cover.B.ec :)))
        (ec_w := (by with_unfolding_all exact (a.cover.B.ec_w :)))
        (V := (by with_unfolding_all exact (a.cover.B.V :)))
        (acgV := (by with_unfolding_all exact (a.cover.B.acgV :)))
        (modV := (by with_unfolding_all exact (a.cover.B.modV :)))
        (modVO := (by with_unfolding_all exact (a.cover.B.modVO :)))
        (towV := (by with_unfolding_all exact (a.cover.B.towV :)))
        (iV := (by with_unfolding_all exact (a.cover.B.iV :)))
        (iV_basis := (by with_unfolding_all exact (a.cover.B.iV_basis :)))
        (Qc := (by with_unfolding_all exact (a.cover.B.Qc :)))
        (hL := (by with_unfolding_all exact (a.cover.B.hL :)))
        (hL_def := (by with_unfolding_all exact (a.cover.B.hL_def :)))
        (hK := (by with_unfolding_all exact (a.cover.B.hK :)))
        (hK_def := (by with_unfolding_all exact (a.cover.B.hK_def :)))
        (split := (by with_unfolding_all exact (a.cover.B.split :)))
        (Qc_over := (by with_unfolding_all exact (a.cover.B.Qc_over :)))
        (Qc_conj := (by with_unfolding_all exact (a.cover.B.Qc_conj :))))
      (Q_eq := (by with_unfolding_all exact (a.cover.Q_eq :)))
      (mx := (by with_unfolding_all exact (a.cover.mx :)))
      (mx_max := (by with_unfolding_all exact (a.cover.mx_max :)))
      (mx_inj := (by with_unfolding_all exact (a.cover.mx_inj :)))
      (mx_all := (by with_unfolding_all exact (a.cover.mx_all :)))
      (phO := (by with_unfolding_all exact (a.cover.phO :)))
      (phK := (by with_unfolding_all exact (a.cover.phK :)))
      (phK_alg := (by with_unfolding_all exact (a.cover.phK_alg :)))
      (phK_emb := (by with_unfolding_all exact (a.cover.phK_emb :)))
      (Psi := (by with_unfolding_all exact (a.cover.Psi :)))
      (Psi_inj := (by with_unfolding_all exact (a.cover.Psi_inj :)))
      (Psi_range := (by with_unfolding_all exact (a.cover.Psi_range :)))
      (Psi_pr := (by with_unfolding_all exact (a.cover.Psi_pr :)))
      (ptX := (by with_unfolding_all exact (a.cover.ptX :)))
      (ptX_hT := (by with_unfolding_all exact (a.cover.ptX_hT :)))
      (iotaC := (by with_unfolding_all exact (a.cover.iotaC :)))
      (iotaC_coh := (by with_unfolding_all exact (a.cover.iotaC_coh :))))
    (chiD := @_root_.Formalism.L2.NC.NChiData.mk (_)
      (mu0 := (by with_unfolding_all exact (a.chiD.mu0 :)))
      (etaT := (by with_unfolding_all exact (a.chiD.etaT :)))
      (del := (by with_unfolding_all exact (a.chiD.del :)))
      (psi := (by with_unfolding_all exact (a.chiD.psi :)))
      (chiI := (by with_unfolding_all exact (a.chiD.chiI :)))
      (embO := (by with_unfolding_all exact (a.chiD.embO :))))
    (chi := @_root_.Formalism.L2.NC.NormalizedCharacterCompatibility.mk (_) (_)
      (psi := (by with_unfolding_all exact (a.chi.psi :)))
      (del_fix := (by with_unfolding_all exact (a.chi.del_fix :)))
      (delta := (by with_unfolding_all exact (a.chi.delta :)))
      (chi1 := (by with_unfolding_all exact (a.chi.chi1 :)))
      (ringSpec_sidedEmbedding_fixedField := (by with_unfolding_all exact (a.chi.ringSpec_sidedEmbedding_fixedField :)))
      (etaT_unr := (by with_unfolding_all exact (a.chi.etaT_unr :)))
      (etaT_inf := (by with_unfolding_all exact (a.chi.etaT_inf :)))
      (lamG := (by with_unfolding_all exact (a.chi.lamG :))))
    (rho := @_root_.Formalism.L2.NR.NRhoTied.mk (_)
      (rbarSS := (by with_unfolding_all exact (a.rho.rbarSS :)))
      (rbar := (by with_unfolding_all exact (a.rho.rbar :)))
      (rhoS := (by with_unfolding_all exact (a.rho.rhoS :))))
    (types := @_root_.Formalism.L2.NormalizedTypesCompatibility.mk (_) (_)
      (eM := (by with_unfolding_all exact (a.types.eM :)))
      (eM_K := (by with_unfolding_all exact (a.types.eM_K :)))
      (tA := (by with_unfolding_all exact (a.types.tA :)))
      (tκ := (by with_unfolding_all exact (a.types.tκ :)))
      (teichC_def := (by with_unfolding_all exact (a.types.teichC_def :)))
      (iota_loc := (by with_unfolding_all exact (a.types.iota_loc :)))
      (ζ := (by with_unfolding_all exact (a.types.ζ :)))
      (ζ_gen := (by with_unfolding_all exact (a.types.ζ_gen :)))
      (O := (by with_unfolding_all exact (a.types.O :)))
      (eSer_def := (by with_unfolding_all exact (a.types.eSer_def :)))
      (kv := (by with_unfolding_all exact (a.types.kv :)))
      (tg_tame := (by with_unfolding_all exact (a.types.tg_tame :)))
      (O_equiv := (by with_unfolding_all exact (a.types.O_equiv :)))
      (O_tw := (by with_unfolding_all exact (a.types.O_tw :)))
      (eP := (by with_unfolding_all exact (a.types.eP :)))
      (locPar_def := (by with_unfolding_all exact (a.types.locPar_def :))))
    (twF := @_root_.Formalism.L2.TwFrame.mk (_)
      (K0 := (by with_unfolding_all exact (a.twF.K0 :)))
      (eO0 := (by with_unfolding_all exact (a.twF.eO0 :)))
      (j0 := (by with_unfolding_all exact (a.twF.j0 :)))
      (Lw := (by with_unfolding_all exact (a.twF.Lw :)))
      (eO := (by with_unfolding_all exact (a.twF.eO :)))
      (eOk := (by with_unfolding_all exact (a.twF.eOk :)))
      (iCq := (by with_unfolding_all exact (a.twF.iCq :)))
      (S0x := (by with_unfolding_all exact (a.twF.S0x :))))
    (tw := @_root_.Formalism.L2.NTwTied.mk (_) (_)
      (pl_emb := (by with_unfolding_all exact (a.tw.pl_emb :)))
      (ringSpec_baseIntegersEquiv_algebraMap := (by with_unfolding_all exact (a.tw.ringSpec_baseIntegersEquiv_algebraMap :)))
      (ringSpec_baseEmbedding_compatible := (by with_unfolding_all exact (a.tw.ringSpec_baseEmbedding_compatible :)))
      (eO_alg := (by with_unfolding_all exact (a.tw.eO_alg :)))
      (eOk_alg := (by with_unfolding_all exact (a.tw.eOk_alg :)))
      (mu_g := (by with_unfolding_all exact (a.tw.mu_g :)))
      (hk_split := (by with_unfolding_all exact (a.tw.hk_split :)))
      (ringSpec_excludedPlaces_eq := (by with_unfolding_all exact (a.tw.ringSpec_excludedPlaces_eq :)))
      (concreteTwistFrame_extraExcludedPlaces_conj := (by with_unfolding_all exact (a.tw.concreteTwistFrame_extraExcludedPlaces_conj :)))
      (B_range := (by with_unfolding_all exact (a.tw.B_range :)))
      (sig_inj := (by with_unfolding_all exact (a.tw.sig_inj :)))
      (qs_pos := (by with_unfolding_all exact (a.tw.qs_pos :)))
      (S0x_contains_ccK_places := (by with_unfolding_all exact (a.tw.S0x_contains_ccK_places :)))
      (S0x_contains_q0_places := (by with_unfolding_all exact (a.tw.S0x_contains_q0_places :)))
      (S0x_contains_two_places := (by with_unfolding_all exact (a.tw.S0x_contains_two_places :)))
      (S0x_contains_ramified_places := (by with_unfolding_all exact (a.tw.S0x_contains_ramified_places :))))
    (nct := @_root_.Formalism.BasicNotions.NChTie.mk (_) (_)
      (twOf_eq := (by with_unfolding_all exact (a.nct.twOf_eq :)))
      (twSide_eq := (by with_unfolding_all exact (a.nct.twSide_eq :)))
      (Q_eq := (by with_unfolding_all exact (a.nct.Q_eq :)))
      (psi_eq := (by with_unfolding_all exact (a.nct.psi_eq :)))
      (embedding_baseField_condition := (by with_unfolding_all exact (a.nct.embedding_baseField_condition :))))
    (exp := @_root_.Formalism.L2.NExpTied.mk (_)
      (U_eq := (by with_unfolding_all exact (a.exp.U_eq :)))
      (psiU_gen := (by with_unfolding_all exact (a.exp.psiU_gen :)))
      (psiU_side := (by with_unfolding_all exact (a.exp.psiU_side :)))
      (psiU_xi := (by with_unfolding_all exact (a.exp.psiU_xi :)))
      (delU_cont := (by with_unfolding_all exact (a.exp.delU_cont :)))
      (delU_ine := (by with_unfolding_all exact (a.exp.delU_ine :)))
      (thU_empty := (by with_unfolding_all exact (a.exp.thU_empty :)))
      (sgnT := (by with_unfolding_all exact (a.exp.sgnT :)))
      (sgnT_one := (by with_unfolding_all exact (a.exp.sgnT_one :)))
      (Wt := (by with_unfolding_all exact (a.exp.Wt :)))
      (acgWt := (by with_unfolding_all exact (a.exp.acgWt :)))
      (modWt := (by with_unfolding_all exact (a.exp.modWt :)))
      (fdWt := (by with_unfolding_all exact (a.exp.fdWt :)))
      (rhoW := (by with_unfolding_all exact (a.exp.rhoW :)))
      (rhoW_irr := (by with_unfolding_all exact (a.exp.rhoW_irr :)))
      (rhoW_alg := (by with_unfolding_all exact (a.exp.rhoW_alg :)))
      (tauG := (by with_unfolding_all exact (a.exp.tauG :)))
      (sgnG := (by with_unfolding_all exact (a.exp.sgnG :)))
      (sgnG_one := (by with_unfolding_all exact (a.exp.sgnG_one :)))
      (tau_galois_first_character := (by with_unfolding_all exact (a.exp.tau_galois_first_character :)))
      (mtV := @fun x1 => @fun x2 => @fun x3 => @fun x4 => @fun x5 => @fun x6 => @fun x7 => @fun x8 => @fun x9 => @_root_.Formalism.L2.NX.MtVReal.mk (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_) (_)
        (W := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).W : _)))
        (acg := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).acg : _)))
        (mod := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).mod : _)))
        (fd := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).fd : _)))
        (ρ := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).ρ : _)))
        (irr := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).irr : _)))
        (alg := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).alg : _)))
        (bc := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).bc : _)))
        (J := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).J : _)))
        (χ := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).χ : _)))
        (J_open := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).J_open : _)))
        (hyp := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).hyp : _)))
        (QP := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP : _)))
        (QP_sub := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP_sub : _)))
        (QP_cover := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP_cover : _)))
        (QP_nconj := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).QP_nconj : _)))
        (DP := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP : _)))
        (DP_sub := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP_sub : _)))
        (DP_cover := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP_cover : _)))
        (DP_nconj := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).DP_nconj : _)))
        (sp := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).sp : _)))
        (sp_w := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).sp_w : _)))
        (redG := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).redG : _)))
        (J_mem := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).J_mem : _)))
        (chi_eq := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).chi_eq : _)))
        (real := (by with_unfolding_all exact ((@_root_.Formalism.L2.NExpTied.mtV (_) a.exp ((x1)) ((x2)) ((x3)) ((x4)) ((x5)) ((x6)) ((x7)) ((x8)) ((x9))).real : _))))
      (rhoW_hw := (by with_unfolding_all exact (a.exp.rhoW_hw :)))
      (rhoW_wt := (by with_unfolding_all exact (a.exp.rhoW_wt :))))
    (choice := @_root_.GlobalTheory.HeightCounting.ChoiceC.mk (_) (_)
      (twI_conj := (by with_unfolding_all exact (a.choice.twI_conj :)))
      (sd_place := (by with_unfolding_all exact (a.choice.sd_place :)))
      (emb_side := (by with_unfolding_all exact (a.choice.emb_side :)))
      (sd_conj := (by with_unfolding_all exact (a.choice.sd_conj :)))
      (one := (by with_unfolding_all exact (a.choice.one :)))
      (conj := (by with_unfolding_all exact (a.choice.conj :))))
    (eMt_level := (by with_unfolding_all exact (a.eMt_level :)))
    (cf := @_root_.Formalism.L2.Host.CharFrame.mk (_)
      (P := (by with_unfolding_all exact (a.cf.P :)))
      (W := (by with_unfolding_all exact (a.cf.W :)))
      (mu0 := (by with_unfolding_all exact (a.cf.mu0 :)))
      (eta := (by with_unfolding_all exact (a.cf.eta :)))
      (chiPsi := (by with_unfolding_all exact (a.cf.chiPsi :)))
      (del := (by with_unfolding_all exact (a.cf.del :)))
      (del' := (by with_unfolding_all exact (a.cf.del' :)))
      (isMu0 := (by with_unfolding_all exact (a.cf.isMu0 :)))
      (isEta := (by with_unfolding_all exact (a.cf.isEta :)))
      (isChi := (by with_unfolding_all exact (a.cf.isChi :)))
      (isDel := (by with_unfolding_all exact (a.cf.isDel :)))
      (isDel' := (by with_unfolding_all exact (a.cf.isDel' :))))
    (tp := @_root_.Formalism.L2.Host.TupTied.mk (_) (_) (_)
      (xi := (by with_unfolding_all exact (a.tp.xi :)))
      (xi_inj := (by with_unfolding_all exact (a.tp.xi_inj :)))
      (xi_fin := (by with_unfolding_all exact (a.tp.xi_fin :)))
      (xi_triv := (by with_unfolding_all exact (a.tp.xi_triv :)))
      (xi_tame := (by with_unfolding_all exact (a.tp.xi_tame :)))
      (psi := (by with_unfolding_all exact (a.tp.psi :)))
      (trueColumnChoices_heckeChar_reference_eq_one := (by with_unfolding_all exact (a.tp.trueColumnChoices_heckeChar_reference_eq_one :)))
      (xi_star := (by with_unfolding_all exact (a.tp.xi_star :)))
      (xi_star' := (by with_unfolding_all exact (a.tp.xi_star' :)))
      (xi_tw := (by with_unfolding_all exact (a.tp.xi_tw :)))
      (psi_is := (by with_unfolding_all exact (a.tp.psi_is :)))
      (psi_un := (by with_unfolding_all exact (a.tp.psi_un :))))
    (tupLink := (by with_unfolding_all exact (a.tupLink :)))
    (eta_eq := (by with_unfolding_all exact (a.eta_eq :)))
    (ringSpec_normalisedCharacter_eq := (by with_unfolding_all exact (a.ringSpec_normalisedCharacter_eq :)))
    (del_eq := (by with_unfolding_all exact (a.del_eq :)))
    (psi_eq := (by with_unfolding_all exact (a.psi_eq :)))
    (plB := (by with_unfolding_all exact (a.plB :)))
    (plκ := (by with_unfolding_all exact (a.plκ :)))
    (plB_loc := (by with_unfolding_all exact (a.plB_loc :)))
    (plB_iota := (by with_unfolding_all exact (a.plB_iota :)))
    (etaT_link := (by with_unfolding_all exact (a.etaT_link :)))
    (muC_link := (by with_unfolding_all exact (a.muC_link :)))
    (iCq_embO := (by with_unfolding_all exact (a.iCq_embO :)))
    (embO_star := (by with_unfolding_all exact (a.embO_star :)))
def Inner {cf : CharFrame D} {C : NChoice D} {tp : TupTied D cf C} (n : NTrue hL D cf C tp) : Prop :=
  LabConj n.D n.A.wdT ∧
    (∀ k, haveI : Fact (n.D.host.g k).Prime := ⟨n.D.host.g_prime k⟩
      n.A.grp.ζ k = (GlobalTheory.Mem.TypePl.labDat (n.D.host.g k)).gen) ∧
    ∃ fr : Formalism.L2.OmFrame n.D, fr.jE = n.jE ∧ PhtOn n.A.wd fr fun _ _ _ _ => True
def AtSame {cf : CharFrame D} {C : NChoice D} {tp : TupTied D cf C} (a : NAt hL D cf C tp) {D' : D7} {cf' : CharFrame D'}
    {C' : NChoice D'} {tp' : TupTied D' cf' C'} (a' : NAt hL D' cf' C' tp') : Prop :=
  HEq a'.all (m.all a.all) ∧ HEq a'.Pq a.Pq ∧ HEq (ratL a'.nt.L a'.nt.S) (ratL a.nt.L a.nt.S) ∧ HEq a'.nt.hL a.nt.hL ∧
    HEq a'.nt.rep a.nt.rep ∧ HEq a'.nt.eig a.nt.eig ∧ (Inner a.nt → Inner a'.nt)
section
variable {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt} (S' : SStage B w.C Z.W)
  (N : ∀ u, Submodule (𝓞 B.LL) (Z.V.div.Nu u).V) (h : B.Word → ℝ)
def nchUp (nch : NChoice (w.D Z)) : NChoice (w.D (upL Z S' N h)) := { nch with }
def xdUp (xd : ThData (w.D Z)) : ThData (w.D (upL Z S' N h)) := { xd with }
end
end GlobalTheory.LayerMove
end


