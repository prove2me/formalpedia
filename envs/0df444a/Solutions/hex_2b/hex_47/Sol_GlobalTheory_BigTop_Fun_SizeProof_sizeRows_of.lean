-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.SizeProof.sizeRows_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:08:35.73533+00:00
-- url     : https://prove2.me/submissions/468ced28-c45f-4761-aeeb-101178935d61

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_e4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeAtHolds
import Theorems.hex_45.hex_8e.Thm_GlobalTheory_BigTop_Fun_SizeProof_cloudLen_le
import Theorems.hex_2a.hex_30.Thm_GlobalTheory_BigTop_Fun_SizeProof_gap_le
import Theorems.hex_08.hex_22.Thm_GlobalTheory_BigTop_Fun_SizeProof_hc_bounds
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_93.hex_53.Thm_Formalism_FG_InjVAux_HasOrd_mono
import Theorems.hex_14.hex_fc.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_Pr_mono
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_24.hex_93.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_mono
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_a2.hex_f2.Thm_Formalism_FourierDecayAlt_P_JFxE_Rep_mono
import Theorems.hex_5e.hex_6f.Thm_Formalism_FourierDecayAlt_P_LEx1_L1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_ff.hex_81.Thm_Formalism_FourierDecayAlt_P_LEx2_L1
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_1b.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lc
import Theorems.hex_4c.hex_b4.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Bd_mono
import Theorems.hex_ae.hex_fc.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_Cl_mono
import Theorems.hex_a2.hex_8f.Thm_Formalism_FourierDecayAlt_P_Mx3_mono
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_c1.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_mono
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e6.hex_68.Thm_Formalism_FourierDecayAlt_P_Mx6_lc
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_48.hex_ff.Thm_Formalism_FourierDecayAlt_P_NFx4_SX_gap
import Theorems.hex_e4.hex_16.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_mono
import Theorems.hex_2f.hex_dc.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mono
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_8c.hex_3d.Thm_Formalism_FourierDecayAlt_P_Qx7_AllP_mono
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_85.hex_8b.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_mono
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_e7.hex_66.Thm_Formalism_FourierDecayAlt_P_Ux5_EB_mono
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_2d.hex_24.Thm_Formalism_GM_GammaExpansion_IsPD_mono
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_ba.hex_18.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mono
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_73.hex_85.Thm_Formalism_HC_HasWindows_mono
import Theorems.hex_ea.hex_54.Thm_Formalism_HC_Level_FormBAt_mono
import Theorems.hex_f2.hex_59.Thm_Formalism_IndefR_CxPass_Sand_IsPr_mono
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_6d.hex_e4.Thm_Formalism_L2_Col_ZSubHasBlocks_mono
import Theorems.hex_e8.hex_99.Thm_Formalism_L2_Host_leastSplitAuxiliaryPrimeThetaChain_spec
import Theorems.hex_7a.hex_d4.Thm_Formalism_L2_NChoiceTied_mono
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5d.hex_3c.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_b0
import Theorems.hex_89.hex_24.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_n1
import Theorems.hex_e0.hex_b4.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_r2
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_14.hex_84.Thm_Formalism_MainNotions_BridgeLemma_eps_lt
import Theorems.hex_d0.hex_e2.Thm_Formalism_MainNotions_BridgeLemma_eps_pos
import Theorems.hex_d9.hex_7f.Thm_Formalism_MainNotions_BridgeLemma_f_le_k
import Theorems.hex_3c.hex_f5.Thm_Formalism_MainNotions_ColumnSystems_Closed_mono
import Theorems.hex_71.hex_69.Thm_Formalism_MainNotions_ColumnSystems_InWin_mono
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_20.hex_1f.Thm_Formalism_MainNotions_ExistsIdealDenominator_PerI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_4c.hex_f9.Thm_Formalism_MainNotions_FamU_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b1.hex_60.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ShortG_mono
import Theorems.hex_c9.hex_c7.Thm_Formalism_MainNotions_Gaps_LevGap_CongAt_mono
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_8b.hex_d9.Thm_Formalism_MainNotions_JumpSetsAlt_S2_mono
import Theorems.hex_f1.hex_e4.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_mono
import Theorems.hex_7b.hex_7b.Thm_Formalism_MainNotions_LocalModelPeriodLattices_rdE_pos
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_1c.hex_3a.Thm_Formalism_MainNotions_OrbitPlaces_KGe_mono
import Theorems.hex_31.hex_be.Thm_Formalism_MainNotions_OrbitPlaces_VGe_mono
import Theorems.hex_65.hex_c9.Thm_Formalism_MainNotions_PDVN_IntAfter_mono
import Theorems.hex_cd.hex_fc.Thm_Formalism_MainNotions_Pk_EvD_mono
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_a7.hex_b6.Thm_Formalism_MainNotions_PlaneGram_TwistData_ChOK_mono
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_37.hex_9a.Thm_Formalism_MainNotions_WeightDegreeSizes_OrthoNormProductBound_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_3e.hex_5e.Thm_Formalism_MainNotions_rdE_pos
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_4f.hex_8d.Thm_Formalism_NormUnitaryCountingLemmas_Final_n1
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_31.hex_97.Thm_GlobalTheory_AmpleLocal_Gen_mono
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5b.hex_81.Thm_GlobalTheory_AmpleLocal_Pack_mono
import Theorems.hex_5b.hex_11.Thm_GlobalTheory_AmpleLocal_Sc_mono
import Theorems.hex_5c.hex_ac.Thm_GlobalTheory_BigOn_PageNum_mono
import Theorems.hex_1f.hex_d1.Thm_GlobalTheory_BigTop_Fun_Lf_mono
import Theorems.hex_60.hex_06.Thm_GlobalTheory_BigTop_Fun_SqIn_mono
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_Chamber_IsOrth_mono
import Theorems.hex_c4.hex_fd.Thm_GlobalTheory_Chamber_IsPar_mono
import Theorems.hex_10.hex_b6.Thm_GlobalTheory_ChiGrid_leastSplitAuxiliaryPrimeThetaChain_spec
import Theorems.hex_4a.hex_68.Thm_GlobalTheory_Cont_IsMerExt_mono
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_81.hex_cf.Thm_GlobalTheory_EX_HostVal_log_cond_le
import Theorems.hex_05.hex_f0.Thm_GlobalTheory_EX_HostVal_mono
import Theorems.hex_d0.hex_31.Thm_GlobalTheory_EX_HostVal_one_le
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_ExportSeries_Base_admitted_mono
import Theorems.hex_77.hex_00.Thm_GlobalTheory_ExportSeries_PlacesOK_mono
import Theorems.hex_b6.hex_2e.Thm_GlobalTheory_ExportSeries_SplitSet_mono
import Theorems.hex_fa.hex_45.Thm_GlobalTheory_ExportSeries_UnivTwist_Good_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_GKModule_IsAdmissibleSub_mono
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f7.hex_18.Thm_GlobalTheory_Grow_ModGrowthExp_mono
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_21.hex_0d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShiftMapsUpDown_IsVacuum_mono
import Theorems.hex_03.hex_84.Thm_GlobalTheory_IsLogBoundedScalar_mono
import Theorems.hex_95.hex_d9.Thm_GlobalTheory_IsLogBounded_mono
import Theorems.hex_a1.hex_66.Thm_GlobalTheory_JHMult_Step_not_le
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_00.hex_ed.Thm_GlobalTheory_Mem_Base_RootsIn_mono
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_09.hex_35.Thm_GlobalTheory_NormSum_Pair_sq_nonneg
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_RowTest_NumbersIn_mono
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_71.hex_c3.Thm_GlobalTheory_ThetaModelGroup_RegOn_mono
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ec.hex_0a.Thm_P2M_Formalism_BasicNotions_Ranks_n_pos__21ca74dd4535
import Theorems.hex_69.hex_02.Thm_PI_UnitaryGroupMassFormula_UsCompose_Bd_mono
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_e6.hex_97.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_c1
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_a0.hex_f4.Thm_UpperTheory_Ram_Rd_log_cond_le
import Theorems.hex_85.hex_1e.Thm_UpperTheory_Ram_Rd_one_le_QS_real
import Theorems.hex_31.hex_f6.Thm_UpperTheory_Ram_Rd_rdE_le_cond
import Theorems.hex_10.hex_cc.Thm_UpperTheory_Ram_Rd_rdE_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.SizeProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D}
set_option maxHeartbeats 1600000
namespace GlobalTheory.BigTop.Fun.SizeProof
theorem _root_.solution (P : ParameterChoice' D L) (T : ParamsT D L P) (hC : P.CnW = 10) (hS : SizesAt L)
    (hn : L.sc.x ^ (2 + 8 * L.sc.eps) ≤ (D.R.n : ℝ))
    (hm0 : Real.sqrt (L.sc.x * L.sc.delta1) ≤ (D.R.m : ℝ)) (hm1 : (D.R.m : ℝ) ≤ 2 * Real.sqrt (L.sc.x * L.sc.delta1))
    (hk : L.sc.x ^ (9 / 2 + 10 * L.sc.eps) ≤ (D.R.k : ℝ))
    (hg : ∀ j : Fin 2, ((D.host.g j : ℕ) : ℝ) ≤ Real.exp (9 * L.sc.L)) (hq : ((q0 D : ℕ) : ℝ) < L.sc.X') (hc : D.host.ccK = ⊤)
    (hz : 8 ≤ L.sc.x ^ (L.sc.eps / 4)) (hx : 44 ^ 4 ≤ L.sc.x) : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows L := by
  have x1 := L.sc.one_lt_alt
  have x0 : 0 < L.sc.x := by linarith
  have e0 := L.sc.eps_pos
  have e1 := L.sc.eps_lt
  have mono : ∀ a b : ℝ, a ≤ b → L.sc.x ^ a ≤ L.sc.x ^ b := fun a b h => Real.rpow_le_rpow_of_exponent_le x1.le h
  set z := L.sc.x ^ (L.sc.eps / 4) with hzdef
  have hL : L.sc.L = z ^ 4 := by
    rw [hzdef, ← Real.rpow_natCast, ← Real.rpow_mul x0.le]; unfold Scale.L; congr 1; push_cast; ring
  have z3 : 512 ≤ z ^ 3 := by have := pow_le_pow_left₀ (by norm_num) hz 3; linarith
  have hLz : 512 * z ≤ L.sc.L := by rw [hL]; nlinarith only [hz, z3]
  set s := L.sc.x ^ ((1 : ℝ) / 4) with hsdef
  have hs4 : L.sc.x = s ^ 4 := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul x0.le]; norm_num
  have s0 : 0 ≤ s := Real.rpow_nonneg x0.le _
  have s44 : 44 ≤ s := by
    by_contra h
    have := pow_lt_pow_left₀ (not_le.1 h) s0 (n := 4) (by norm_num)
    linarith
  have hδ : L.sc.delta1 ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos x1.le (by linarith)
  have hm2 : (D.R.m : ℝ) ≤ 2 * s ^ 2 := by
    refine hm1.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (by norm_num))
    have : (s ^ 2) ^ 2 = L.sc.x := by rw [hs4]; ring
    rw [this]; exact mul_le_of_le_one_right x0.le hδ
  have m44 : 44 ≤ D.R.m := by
    have h1 : s ≤ Real.sqrt (L.sc.x * L.sc.delta1) := by
      refine Real.le_sqrt_of_sq_le ?_
      have a : s ^ 2 = L.sc.x ^ ((1 : ℝ) / 2) := by
        rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul x0.le]; norm_num
      have b : L.sc.x * L.sc.delta1 = L.sc.x ^ (1 + -(L.sc.eps / 8)) := by
        rw [Real.rpow_add x0, Real.rpow_one]; rfl
      rw [a, b]; exact mono _ _ (by linarith)
    exact_mod_cast (by linarith : (44 : ℝ) ≤ D.R.m)
  have hn2 : s ^ 8 * L.sc.L ≤ D.R.n := by
    refine le_trans ?_ ((mono (2 + L.sc.eps) _ (by linarith)).trans hn)
    rw [Real.rpow_add x0, Real.rpow_two]
    have : L.sc.x ^ 2 = s ^ 8 := by rw [hs4]; ring
    rw [this]; exact le_rfl
  have hk2 : s ^ 18 * L.sc.L ^ 2 ≤ D.R.k := by
    refine le_trans (le_of_eq ?_) ((mono (1 / 4 * (18 : ℕ) + L.sc.eps * (2 : ℕ)) _ (by push_cast; linarith)).trans hk)
    rw [Real.rpow_add x0, Real.rpow_mul x0.le, Real.rpow_mul x0.le, Real.rpow_natCast, Real.rpow_natCast]; rfl
  have L1 : 1 ≤ L.sc.L := by linarith
  have r1 := D.R.rank_add_five_le
  have r2 := D.R.three_m_lt_t
  have r3 := D.R.m_add_three_le_k
  have r4 : D.R.f ≤ D.R.k := D.R.f_le_k
  have r5 : D.R.f = 2 * D.R.n := rfl
  have r6 : D.R.r = D.R.k + D.R.m - 1 := rfl
  have n1 : 1 ≤ D.R.n := D.R.n_pos'
  have kt : (D.R.k : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : D.R.k ≤ D.R.t)
  have nt : (D.R.n : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : D.R.n ≤ D.R.t)
  have ft : (D.R.f : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : D.R.f ≤ D.R.t)
  have mt : (D.R.m : ℝ) + 1 ≤ D.R.t := by exact_mod_cast (by omega : D.R.m + 1 ≤ D.R.t)
  have t132 : (132 : ℝ) ≤ D.R.t := by exact_mod_cast (by omega : 132 ≤ D.R.t)
  have n1' : (1 : ℝ) ≤ D.R.n := by exact_mod_cast n1
  have k4 : (4 : ℝ) ≤ D.R.k := by exact_mod_cast (by omega : 4 ≤ D.R.k)
  have q1 : (1 : ℝ) ≤ D.host.q := by exact_mod_cast D.host.hyp.1.one_le
  have d1 : (1 : ℝ) ≤ D.host.d := by exact_mod_cast D.host.hyp.2.1.one_le
  have cE : (LevelStarExponents.condE D : ℝ) = D.host.QS * D.host.q * D.host.d := by unfold LevelStarExponents.condE; push_cast; ring
  have qd1 : (1 : ℝ) ≤ (D.host.q : ℝ) * D.host.d := one_le_mul_of_one_le_of_one_le q1 d1
  have dc : (D.host.d : ℝ) ≤ LevelStarExponents.condE D := by
    rw [cE]; exact le_mul_of_one_le_left (by linarith) (one_le_mul_of_one_le_of_one_le (UpperTheory.Ram.Rd.one_le_QS_real D.host) q1)
  obtain ⟨-, -, c1, -, c2, -, c3, c4⟩ := hS.2.2.2.2.2.2.1
  have c1' : Real.log D.host.q ≤ z := c1.trans (mono _ _ (by unfold szTh; linarith))
  have c2' : Real.log D.host.d ≤ z := c2.trans (mono _ _ (by unfold szTh; linarith))
  have logt : Real.log D.R.t ≤ z := (Real.log_le_log (by linarith) P.t_le_eta).trans P.logeta
  have lrd : Real.log D.host.rdE ≤ Real.log (LevelStarExponents.condE D) := by
    rw [cE]; exact Real.log_le_log (UpperTheory.Ram.Rd.rdE_pos D.host) (UpperTheory.Ram.Rd.rdE_le_cond D.host)
  have lc : Real.log (LevelStarExponents.condE D) ≤ L.sc.L / 100 := by
    rw [cE]
    have a := UpperTheory.Ram.Rd.log_cond_le D.host
    have b := Real.log_le_log (by linarith) nt
    linarith
  have b0 : 0 < L.sc.b := Real.exp_pos _
  set B := Real.sqrt L.sc.b with hBdef
  have hB2 : B ^ 2 = L.sc.b := Real.sq_sqrt b0.le
  have hcond : (LevelStarExponents.condE D : ℝ) ^ 36 * (D.R.t : ℝ) ^ 150 ≤ B := by
    rw [hBdef, Real.sqrt_eq_rpow]; exact P.condE_le
  have c36 : (LevelStarExponents.condE D : ℝ) ≤ (LevelStarExponents.condE D : ℝ) ^ 36 := le_self_pow₀ (by linarith) (by norm_num)
  have t9 : (D.R.t : ℝ) ^ 9 ≤ (D.R.t : ℝ) ^ 150 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hdB : (D.host.d : ℝ) * (D.R.t : ℝ) ^ 9 ≤ B :=
    (mul_le_mul (dc.trans c36) t9 (by positivity) (by positivity)).trans hcond
  have t9' : (1 : ℝ) ≤ (D.R.t : ℝ) ^ 9 := one_le_pow₀ (by linarith)
  have htB : (D.R.t : ℝ) ^ 9 ≤ B := (le_mul_of_one_le_left (by positivity) d1).trans hdB
  have B1 : 1 ≤ B := t9'.trans htB
  have Bb : B ≤ L.sc.b := by nlinarith only [B1, hB2]
  have xX : L.sc.x ≤ L.sc.X' := by
    have a : L.sc.x ≤ D.R.k := by
      refine le_trans ?_ hk
      conv_lhs => rw [← Real.rpow_one L.sc.x]
      exact mono _ _ (by linarith)
    have b : Real.log L.sc.x ≤ L.sc.x ^ (L.sc.eps / 3) :=
      (Real.log_le_log x0 (a.trans kt)).trans (logt.trans (mono _ _ (by linarith)))
    exact (Real.log_le_iff_le_exp x0).1 b
  have hw : L.sc.w'' D.R.n ≤ L.sc.b := by
    unfold Scale.w'' Scale.b' Scale.a
    rw [div_le_iff₀ (by positivity)]
    calc L.sc.x * L.sc.b / L.sc.X' ≤ L.sc.x * L.sc.b := div_le_self (by positivity) (by linarith)
      _ ≤ L.sc.b * (L.sc.x * D.R.n) := by linarith only [mul_nonneg (mul_pos x0 b0).le (sub_nonneg.2 n1')]
  have hSc : 4 * L.Sc ≤ L.sc.b := by nlinarith only [P.kS_le, L.Sc_pos, hw, k4]
  refine ⟨⟨P, T, hC⟩, hS, ?_, m44, ?_, ?_, ?_, fun i => ?_, ?_, lrd, lc, ?_, hc_bounds P hS xX, hc⟩
  · have a : (D.R.m : ℝ) ^ 4 ≤ (2 * s ^ 2) ^ 4 := pow_le_pow_left₀ (by positivity) hm2 4
    have b : (D.R.f : ℝ) = 2 * D.R.n := by rw [r5]; push_cast; ring
    have c : 0 ≤ s ^ 8 := by positivity
    have : (D.R.m : ℝ) ^ 4 ≤ D.R.f := by
      have d : s ^ 8 * 8 ≤ s ^ 8 * L.sc.L := mul_le_mul_of_nonneg_left (by linarith) c
      linarith only [a, b, d, hn2]
    exact_mod_cast this
  · have a : (D.R.m : ℝ) ^ 3 ≤ (2 * s ^ 2) ^ 3 := pow_le_pow_left₀ (by positivity) hm2 3
    have b : Real.log D.host.rdE ≤ L.sc.L := by linarith
    have c : 0 ≤ Real.log D.host.rdE := Real.log_nonneg c3
    have d : 8 ≤ s ^ 4 := by linarith
    calc L.sc.x ^ 2 * (D.R.m : ℝ) ^ 3 * L.sc.L * Real.log D.host.rdE ≤ L.sc.x ^ 2 * (2 * s ^ 2) ^ 3 * L.sc.L * L.sc.L := by gcongr
      _ = 8 * (s ^ 14 * L.sc.L ^ 2) := by rw [show L.sc.x ^ 2 = s ^ 8 by rw [hs4]; ring]; ring
      _ ≤ s ^ 4 * (s ^ 14 * L.sc.L ^ 2) := by gcongr
      _ = s ^ 18 * L.sc.L ^ 2 := by ring
      _ ≤ _ := hk2
  · have a : (D.R.N D.R.m : ℝ) ≤ (D.R.t : ℝ) ^ 3 := by
      unfold Ranks.N; push_cast
      have : (D.R.m : ℝ) * (D.R.t + 1) ≤ D.R.t * (D.R.t + 1) := mul_le_mul_of_nonneg_right (by linarith only [mt]) (by positivity)
      nlinarith only [this, kt, t132, mul_nonneg (sub_nonneg.2 t132) (sq_nonneg (D.R.t : ℝ))]
    have m' : (D.R.m : ℝ) ≤ D.R.t := by linarith
    calc (D.R.m : ℝ) * D.R.f * (D.R.N D.R.m : ℝ) ^ 2 * D.host.d ≤ D.R.t * D.R.t * ((D.R.t : ℝ) ^ 3) ^ 2 * D.host.d := by gcongr
      _ = D.host.d * (D.R.t : ℝ) ^ 8 := by ring
      _ ≤ D.host.d * (D.R.t : ℝ) ^ 9 := by gcongr; linarith; norm_num
      _ ≤ _ := hdB.trans Bb
  · calc D.R.f * D.R.m ≤ (D.R.r + 1) * (D.R.r + 1) := Nat.mul_le_mul (by omega) (by omega)
      _ = (D.R.r + 1) ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  · have : (0 : ℝ) < D.host.g i := by exact_mod_cast (D.host.g_prime i).pos
    linarith [(Real.log_le_iff_le_exp this).2 (hg i)]
  · have : (0 : ℝ) < q0 D := by exact_mod_cast (leastSplitAuxiliaryPrimeThetaChain_spec D).1.pos
    exact ((Real.log_le_iff_le_exp this).2 hq.le).trans (mono _ _ (by linarith))
  · have a := gap_le D B B1 (Real.sqrt_le_sqrt (by linarith [cloudLen_le L, L.Sc_pos])) m44
    have b : ((D.R.m : ℝ) + 1) * gap D 1 ≤ D.R.t * (4 * (D.R.t : ℝ) ^ 7 * B) := by gcongr
    have c : 16 * (D.R.t : ℝ) ^ 8 ≤ B := by
      refine le_trans ?_ htB
      rw [pow_succ' _ 8]; gcongr; linarith
    have d : D.R.t * (4 * (D.R.t : ℝ) ^ 7 * B) = (16 * (D.R.t : ℝ) ^ 8) * B / 4 := by ring
    have e : (16 * (D.R.t : ℝ) ^ 8) * B ≤ B * B := by gcongr
    have f : B * B = L.sc.b := by rw [← hB2]; ring
    linarith only [b, d, e, f, hSc, Bb, B1]
end GlobalTheory.BigTop.Fun.SizeProof
