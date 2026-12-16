-- Prove2me | solution 1 for GlobalTheory.RealisationValues.values_eq_orders
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T14:58:51.656605+00:00
-- url     : https://prove2.me/submissions/14d07d00-90b4-438c-85ed-84ff20fe7357

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_47.hex_ab.Def_Formalism_LocalToGlobal_ProjectiveLattices_ESecPfA
import Definitions.hex_c6.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_Reframe
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_01.hex_96.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NaturalRuleValueBaseChangeOfIsReduced
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_be.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHoldStatement
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_43.hex_73.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_GenericSectionPointsInequivalentValuationsStatement
import Definitions.hex_11.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemRangeOfValVLeOne
import Definitions.hex_f3.hex_41.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RealisationValuesEqValuedPointOrders
import Theorems.hex_30.hex_79.Thm_GlobalTheory_RealisationValues_values_eq_ord
import Theorems.hex_83.hex_75.Thm_GlobalTheory_RealisationValues_exists_gen_ne_zero
import Theorems.hex_a3.hex_c6.Thm_GlobalTheory_RealisationValues_exists_ratio
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_08.hex_8a.Thm_Formalism_L2_Pj_esecW_eq
import Theorems.hex_1a.hex_83.Thm_Formalism_L2_Pj_esec_inc_pow
import Theorems.hex_94.hex_c2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ep_pos
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_BoxExpansion_exists_ratio
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_21.hex_9c.Thm_GlobalTheory_CoordReduction_exists_ratio
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_05.hex_38.Thm_GlobalTheory_EquivDesc_exists_ratio
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_43.hex_5c.Thm_GlobalTheory_FieldDescentGen_exists_ratio
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_f5.hex_a3.Thm_GlobalTheory_FormalPoint_exists_ratio
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_88.hex_68.Thm_GlobalTheory_GenSep_exists_ratio
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_8e.hex_3a.Thm_GlobalTheory_GenericTriv_exists_ratio
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_GoodPoint_exists_ratio
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_IntegralJets_exists_ratio
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_82.hex_b0.Thm_GlobalTheory_IsoDesc_IsQuot_exists_ratio
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_e4.hex_30.Thm_GlobalTheory_PinNum_numerics_of_pins
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_77.hex_66.Thm_GlobalTheory_PreUnifLocal_exists_ratio
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_PreUnif_exists_ratio
import Theorems.hex_a9.hex_1b.Thm_GlobalTheory_PsiExists_exists_ratio
import Theorems.hex_bf.hex_28.Thm_GlobalTheory_PsiScalUnit_exists_ratio
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_76.hex_24.Thm_GlobalTheory_QkPairing_exists_ratio
import Theorems.hex_32.hex_23.Thm_GlobalTheory_RankBundle_exists_ratio
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_42.hex_b4.Thm_GlobalTheory_RigidLinearisation_exists_ratio
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_SS_OrdTwist_exists_ratio
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_SectionRatio_exists_ratio
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_f7.hex_db.Thm_GlobalTheory_T_evaluation_laws_generic_frames_atlas_hold
import Theorems.hex_12.hex_1d.Thm_GlobalTheory_T_generic_section_points_inequivalent_valuations
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_8f.hex_10.Thm_GlobalTheory_ThetaLocal_exists_ratio
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_37.hex_a7.Thm_GlobalTheory_ThetaSpecialise_exists_ratio
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorsionZero_exists_ratio
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_TorusInvariance_exists_ratio
import Theorems.hex_ef.hex_1e.Thm_GlobalTheory_TripleMap_exists_ratio
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_40.hex_17.Thm_GlobalTheory_UT_PullDescent_exists_ratio
import Theorems.hex_b5.hex_f3.Thm_GlobalTheory_UT_SymLiftPhi_exists_ratio
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_UU_IntGen_exists_ratio
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_b0.hex_e7.Thm_GlobalTheory_Unif_RigidifyIso_exists_ratio
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_VeryAmplePow_exists_ratio
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_4f.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_DVR_n4
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 4000000
namespace GlobalTheory.RealisationValues
theorem _root_.solution : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ) (hj : InR D j) (hG : GenFrEx (T.Q.Xo j) T.Q.c) [Fintype (Comp (T.Q.Xo j) T.Q.c)] (ka wL wF : WeightFamilies.Wt D j) (G : GlobalFamilyData (recPlus h j hj) ka wL wF) (S : Scal (recB h.toLawsCore)) (g0 : (recB h.toLawsCore).Cusp j wF), CurveHyp h j hj hG ka wL wF G S g0 → GenValInjSt h j hG → CompSplitSt h j hG → BIRSt h j hj hG G → ∀ (y : ∀ la, PtsG G la → (extAll h j hj).Pt' la) (hw : ∀ la ζ, FromW (E := extAll h j hj) (hM := intAtExt_extAll h j hj) ζ (y la ζ)), (∀ la, (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0).InCurve) → (∀ la, (secQ (E := extAll h j hj) (hM := intAtExt_extAll h j hj) (y la) (fun ζ => (hw la ζ).toSecPt) g0).InTie S) → ∀ (δ : ∀ Z : Comp (T.Q.Xo j) T.Q.c, AddValuation (Om Z) (WithTop ℤ) → Ix (T.Q.Dw j) → ℤ), OrdTie hG δ (trivialClassCondition (T.Q.Xo j) T.Q.c) (fun _ => Unit) (fun _ _ _ _ _ => True) → ∀ la (ζ : PtsG G la), ∃ (Z : Comp (T.Q.Xo j) T.Q.c) (v : AddValuation (Om Z) (WithTop ℤ)), ReciprocityTheory.ChartRestriction.G.T0.IsNormDiscrete v ∧ ReciprocityTheory.ChartRestriction.G.T0.IsOver (K := T.Q.c.F) v la ∧ ∀ (w : WeightFamilies.Wt D j) (F : (recB h.toLawsCore).Cusp j w), (evC hG Z F.1 = 0 → (hw la ζ).ev (emb (recPlus h j hj) la G.N ((recPJ h j hj).inc w F)) = 0) ∧ (evC hG Z F.1 ≠ 0 → (hw la ζ).ev (emb (recPlus h j hj) la G.N ((recPJ h j hj).inc w F)) ≠ 0 ∧ vV (hw la ζ).T.V ((hw la ζ).ev (emb (recPlus h j hj) la G.N ((recPJ h j hj).inc w F))) = ordC (δ Z v) v (wtZ (wtA w) w.n) (valC hG (wtA w) w.n F.1 Z)) := by
  intro D T h j hj hG _ ka wL wF G S g0 hH hI hC hB y hw _ _ δ hδ la ζ
  have hT : GenFromTest (T.Q.Xo j) T.Q.c hG := fun Z => (GlobalTheory.T.evaluation_laws_generic_frames_atlas_hold _ _ _ _ (T.Q.Xo j) T.Q.c).1.test _ _
  obtain ⟨n1, n2, -, -, -, -, n3⟩ := GlobalTheory.PinNum.numerics_of_pins D T.Q h.pins
  obtain ⟨n4, n5, -⟩ := n3 j hj
  obtain ⟨Zc, ι, h1, h2, h3, -⟩ := GlobalTheory.T.generic_section_points_inequivalent_valuations D T h j hj hG hT ka wL wF G S g0 la hH hI hC hB (y la) (hw la)
  obtain ⟨i, hi⟩ := GlobalTheory.RealisationValues.exists_gen_ne_zero (hw la ζ).toSecPt
  have hL : ∀ k, ∃ u : (recB h.toLawsCore).Cusp j (addL (wt0 D j) wL (k + 1)),
      (hw la ζ).ev (emb (recPlus h j hj) la G.N ((recPJ h j hj).inc _ u)) ≠ 0 := fun k => by
    rw [← esecW_eq]
    refine ⟨esecPow h hj (G.w i) k, ?_⟩
    rw [esec_inc_pow]
    exact fun h0 => pow_ne_zero (k + 1) hi
      (((map_pow ((hw la ζ).ev.comp (emb (recPlus h j hj) la G.N)) _ _).symm).trans h0)
  obtain ⟨c1, c2, c3⟩ := GlobalTheory.RealisationValues.values_eq_ord (n4 ▸ n5) n1 n2 hG (Zc ζ) la (hw la ζ).T (ι ζ)
    (hw la ζ).ep_pos (Wt := WeightFamilies.Wt D j) wtA (fun w => w.n) (fun w => cutR T.C j w)
    (fun w F => cusp_le_sec (T.Q.Xo j) T.Q.c (T.U j) _ _ (cutR_le T.C j w F.2))
    (fun w F => (hw la ζ).ev (emb (recPlus h j hj) la G.N ((recPJ h j hj).inc w F))) (y la ζ)
    (fun w F => (extAll_vAt_inc h j hj la (y la ζ) w F).symm.trans ((hw la ζ).hv w F))
    (h1 ζ) (h3 ζ) (hC (Zc ζ))
    (fun r => by
      obtain ⟨k, p, q, a1, a2⟩ := GlobalTheory.RealisationValues.exists_ratio h hj hG hT G hB (Zc ζ) i
        (fun h0 => hi (h2 ζ wL (G.w i) h0)) r
      obtain ⟨u, hu⟩ := hL k
      refine ⟨_, p, q, a1, fun e => ?_, a2⟩
      have := h3 ζ _ q u
      exact mul_ne_zero ((map_ne_zero _).2 a1) hu (this.trans (mul_eq_zero_of_right _ e))) δ hδ
  exact ⟨Zc ζ, _, c1, c2, fun w F => ⟨h2 ζ w F, c3 w F⟩⟩
end GlobalTheory.RealisationValues
