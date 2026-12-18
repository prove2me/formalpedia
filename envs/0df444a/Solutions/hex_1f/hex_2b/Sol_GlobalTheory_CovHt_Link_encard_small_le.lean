-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.encard_small_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T08:48:05.029235+00:00
-- url     : https://prove2.me/submissions/fbe613a1-af11-4ca7-875f-869e1c4d1726

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_5f.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSetupCore
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BudgetOfSizeAndWeight
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_7c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeBoundOfHeightPrintsStatement
import Definitions.hex_d7.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalHeightBoundOfLatticeBoundStatement
import Definitions.hex_ff.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoMulCardPsi
import Definitions.hex_79.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagNonempty
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_66.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HostFieldGaloisDegreeDiscrConjMovesPrimes
import Definitions.hex_c5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentsBijectModuliComponentsStatement
import Definitions.hex_01.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionExtendsComponentStatement
import Definitions.hex_55.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormRankLeSectionsStatement
import Definitions.hex_be.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomNormSqEqInfiniteSqStatement
import Definitions.hex_a5.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspSectionValuationBoundPrimeStatement
import Definitions.hex_c0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightValuationLeRecursiveStatement
import Definitions.hex_fb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticVolumeLeCountStatement
import Definitions.hex_09.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidalStatement
import Definitions.hex_d3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfiniteNormSqExponentialBoundStatement
import Definitions.hex_06.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteNormBoundedMbarStatement
import Definitions.hex_5a.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSemipositiveNefSmallRStatement
import Definitions.hex_1d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefOfSemipositiveFibrewiseStatement
import Definitions.hex_01.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarDegreeTendstoIntersectionStatement
import Definitions.hex_df.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefSectionGrowthLeIntersectionStatement
import Definitions.hex_85.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBoundStatement
import Definitions.hex_58.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SourceStatementOfSlope
import Theorems.hex_a4.hex_ea.Thm_GlobalTheory_CovHt_Link_nrmInf_twist
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_CovHt_Link_nrmFin_twist
import Theorems.hex_f8.hex_fc.Thm_GlobalTheory_CovHt_Link_l1_nsmul
import Theorems.hex_30.hex_b0.Thm_GlobalTheory_CovHt_Link_nonneg_mixVals
import Theorems.hex_1f.hex_b4.Thm_Formalism_FourierDecayAlt_P_A6x4_small
import Theorems.hex_1f.hex_74.Thm_Formalism_FourierDecayAlt_P_A6x7_small
import Theorems.hex_7d.hex_46.Thm_Formalism_FourierDecayAlt_P_B4_pn_nonneg
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_41.hex_c8.Thm_Formalism_FourierDecayAlt_P_NFx4_exp_add
import Theorems.hex_b2.hex_0c.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_small
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d7.hex_35.Thm_Formalism_MainNotions_DIV_Ev_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_bc.hex_75.Thm_Formalism_MainNotions_PlaneGram_Slope_congr
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_AllClasses_IsIsometryTower_twist
import Theorems.hex_a6.hex_f6.Thm_GlobalTheory_AllClasses_Occurs_twist
import Theorems.hex_e2.hex_8d.Thm_GlobalTheory_AllWt_homN_nonneg
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_60.hex_7b.Thm_GlobalTheory_ArcLie_Cv_congr
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_20.hex_58.Thm_GlobalTheory_BiextTriv_IsNormGen_twist
import Theorems.hex_ef.hex_a0.Thm_GlobalTheory_BigTop_PtAt_Ties_small
import Theorems.hex_d0.hex_21.Thm_GlobalTheory_CM_HermSq_IsSumOfNorms_congr
import Theorems.hex_23.hex_29.Thm_GlobalTheory_CompHt_nsmul_wtOf
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_08.hex_7b.Thm_GlobalTheory_Cris_ChernExists_exp_add
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_0b.hex_07.Thm_GlobalTheory_CuspFrom_Vanish_FrameBC_at
import Theorems.hex_dd.hex_8f.Thm_GlobalTheory_EvenTriv_Compat_twist
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_4c.hex_f6.Thm_GlobalTheory_HodgeConjLength_twist
import Theorems.hex_b9.hex_3a.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_val
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_KeyUnitModels_IsMul_trans
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_da.hex_d8.Thm_GlobalTheory_LineNorm_Good_congr
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_ca.hex_12.Thm_GlobalTheory_LocM_Per_Rel_congr
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_97.hex_58.Thm_GlobalTheory_LocM_StepFrame_Bas_congr
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_99.hex_9e.Thm_GlobalTheory_Mean4O_ReadsProj_HalfWeight_congr
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a7.hex_9c.Thm_GlobalTheory_ProjVar_Var_pn_nonneg
import Theorems.hex_74.hex_c0.Thm_GlobalTheory_Published_KawamataViehweg_twist
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_a8.hex_08.Thm_GlobalTheory_RealWeil_IsHeis_twist
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_3b.hex_ab.Thm_GlobalTheory_ShFam_Hor_Mark_HolAt_congr
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_69.hex_23.Thm_GlobalTheory_T_cusp_section_extends_component
import Theorems.hex_d4.hex_ef.Thm_GlobalTheory_T_hom_norm_sq_eq_infinite_sq
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ee.hex_66.Thm_GlobalTheory_TrivFlag_NormsAt_congr
import Theorems.hex_ad.hex_e5.Thm_GlobalTheory_TrueGeo_CxSt_pn_nonneg
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_9f.hex_23.Thm_GlobalTheory_Up_FreeBall_le
import Theorems.hex_2c.hex_ac.Thm_GlobalTheory_VB_IsVB_twist
import Theorems.hex_cd.hex_c9.Thm_GlobalTheory_Vert_FiniteLenTwists_twist
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ} {Φ : s.Flag}
namespace GlobalTheory.CovHt.Link
theorem _root_.solution (hP : Hypotheses2) (hH : HypothesesH) {k : s.Comp} {Z : Comp s.Xo κ.c} (hZ : Over Φ k Z) (x : ToroidalCompactificationData s)
    {u : AllWt.Weight S.Dw} (hu : ∀ τ, Antitone (u τ)) (M : Adl (cxSt D.what₂.LL) (Φ.C k).Y) {B C r : ℝ} (t : ℝ)
    {cX : HeightOneSpectrum (𝓞 D.what₂.LL) → ℝ} {τ : ℕ} (h1 : ∀ f ∈ M.secs τ, IsCuspSec Φ k (τ • u) f)
    (h2 : ∀ f ∈ M.secs τ, ∀ σ, ∀ y ∈ offBd Φ k σ, infSq Φ k x (τ • u) σ f y ≤ (Real.exp (C * r * τ) * M.nrmInf σ τ f y) ^ 2)
    (h3 : ∀ f ∈ M.secs τ, ∀ v e y, finN Φ k (τ • u) v e y f ≤
      M.nrmFin v τ f e y * Real.exp (τ * (r * cX v + htLog κ B v * l1 u))) :
    ((M.twist (fun _ => t - C * r) fun v => -(r * cX v + 2 * (htLog κ B v * l1 u))).small τ).encard ≤
      (smallOn (unf s) (xiR D) (mixVals s.Xo κ.c B) Z (τ • wtOf S.Dw u 0) (Real.exp (τ * t))).encard := by
  rw [nsmul_wtOf, smul_zero]
  refine (Set.encard_le_encard fun f hf => ?_).trans
    (Set.encard_image_le (fun g : cuspOn (unf s) Z (wtOf S.Dw (τ • u) 0) => (Φ.C k).val g) _)
  have hs : f ∈ M.secs τ := hf.1
  obtain ⟨g, hg, rfl⟩ := GlobalTheory.T.cusp_section_extends_component D A N j S κ s Φ k Z hZ (τ • u)
    (fun a _ _ h => nsmul_le_nsmul_right (hu a h) τ) f (h1 f hs)
  refine ⟨⟨g, hg⟩, ⟨nonneg_mixVals hP hH hZ hg (h1 _ hs).1 fun v e y => (h3 _ hs v e y).trans ?_,
    fun σ hσ z hz => ?_⟩, rfl⟩
  · have h4 := hf.2.2 v e y
    rw [nrmFin_twist, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at h4
    refine (mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, l1_nsmul]
    congr 1
    ring
  · obtain ⟨σ', y, hy, e⟩ := GlobalTheory.T.hom_norm_sq_eq_infinite_sq D A N j S κ s Φ x k Z hZ (τ • u) g hg σ hσ z hz
    have h4 := hf.2.1 σ' y
    rw [nrmInf_twist, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one] at h4
    have h5 : 0 ≤ M.nrmInf σ' τ ((Φ.C k).val g) y :=
      mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (CxSt.pn_nonneg _ _ _ _ _ _ _) _)
    refine (pow_le_pow_iff_left₀ (homN_nonneg _ _ _ _ _) (Real.exp_pos _).le two_ne_zero).1
      (e.trans_le ((h2 _ hs σ' y hy).trans (pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le h5) ?_ 2)))
    refine (mul_le_mul_of_nonneg_left h4 (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
end GlobalTheory.CovHt.Link
