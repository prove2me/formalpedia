-- Prove2me | solution 1 for GlobalTheory.HtGen.genOver_pow_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:21.508462+00:00
-- url     : https://prove2.me/submissions/a9bd26b2-9fa0-4a9a-a546-38cbd4cb280d

import Mathlib
import Definitions.hex_d0.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitKOfIsAlgClosed
import Definitions.hex_ad.hex_85.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentOfCutSec
import Definitions.hex_17.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InducedMetricShiftElement
import Definitions.hex_6a.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WAddLeMax
import Definitions.hex_14.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericOverPower
import Theorems.hex_8b.hex_20.Thm_GlobalTheory_HtGen_w_pow_sub_le
import Theorems.hex_11.hex_9e.Thm_P2M_GlobalTheory_HtGen_unitAt_zpow__f6e28f213d56
import Theorems.hex_02.hex_8a.Thm_P2M_GlobalTheory_HtGen_regAt_sub__afbacd457c45
import Theorems.hex_40.hex_94.Thm_P2M_GlobalTheory_HtGen_valAt_sub__2467a5769c33
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_8a.hex_34.Thm_Formalism_L2_Pj_Crude_OrdGe_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_46.hex_ad.Thm_GlobalTheory_AffineThickening_IsCoboundary_mul
import Theorems.hex_d1.hex_73.Thm_GlobalTheory_AffineThickening_Lifts_mul
import Theorems.hex_23.hex_b9.Thm_GlobalTheory_AmpleBasis_Extends_mul
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_42.hex_d1.Thm_GlobalTheory_BddArc_AbsSumAt_mul
import Theorems.hex_25.hex_37.Thm_GlobalTheory_Cartier_IsRegularFn_mul
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_70.hex_f0.Thm_GlobalTheory_Chow_IsBlockHomogeneous_mul
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_4b.hex_3b.Thm_GlobalTheory_CoverNorm_Norms_congr
import Theorems.hex_7b.hex_70.Thm_GlobalTheory_CutDegree_valAt_algebraMap
import Theorems.hex_aa.hex_61.Thm_GlobalTheory_EndCalc_Rep_mul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_3d.hex_58.Thm_GlobalTheory_Ex_TwNest_Mult_mul
import Theorems.hex_80.hex_f4.Thm_GlobalTheory_FamGerm_Pt1_Transl_mul
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_49.hex_81.Thm_GlobalTheory_FlagBundle_Par_mul
import Theorems.hex_31.hex_60.Thm_GlobalTheory_FormalPoint_IsPointOf_mul
import Theorems.hex_e1.hex_51.Thm_GlobalTheory_FrameCmp_Rel_mul
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_FrameFinite_Det_mul
import Theorems.hex_d0.hex_ab.Thm_GlobalTheory_FrameNormLie_Supp_mul
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_87.hex_ea.Thm_GlobalTheory_GeneratorLaw_Rep_mul
import Theorems.hex_c0.hex_14.Thm_GlobalTheory_HTLat_OmegaRank_Corr_mul
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_49.hex_60.Thm_GlobalTheory_HodgeTateStep_HasDlog_mul
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_bc.hex_9f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroWeightSections_IsSecZ_mul
import Theorems.hex_ea.hex_23.Thm_GlobalTheory_IsBicharacter_mul
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_6e.hex_53.Thm_GlobalTheory_JetSer_IsFPt_mul
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_03.hex_23.Thm_GlobalTheory_PolFan_IsCone_injective
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_d7.hex_3f.Thm_GlobalTheory_ProjVar_Var_HasVal_mul
import Theorems.hex_36.hex_c5.Thm_GlobalTheory_ProjVar_Var_SecReg_mul
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_4a.hex_95.Thm_GlobalTheory_QBox_SV_mul
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_c9.hex_7f.Thm_GlobalTheory_RelExp_HolAt_mul
import Theorems.hex_ab.hex_1c.Thm_GlobalTheory_RigidGeneric_Agr_mul
import Theorems.hex_80.hex_9f.Thm_GlobalTheory_RigidGeneric_Pulls_mul
import Theorems.hex_f7.hex_2b.Thm_GlobalTheory_SS_ArcInf_Red_mul
import Theorems.hex_0a.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_mul
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_1b.hex_ef.Thm_GlobalTheory_SecRingIso_FnCorresp_mul
import Theorems.hex_28.hex_9f.Thm_GlobalTheory_SecRingIso_IsQuot_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_47.hex_37.Thm_GlobalTheory_SmallInduced_valAt_algebraMap
import Theorems.hex_a3.hex_a8.Thm_GlobalTheory_SmallInduced_valAt_mul
import Theorems.hex_60.hex_99.Thm_GlobalTheory_Specialise_Specializes_mul
import Theorems.hex_90.hex_6e.Thm_GlobalTheory_SqZero_IsLiftAlong_mul
import Theorems.hex_0c.hex_9c.Thm_GlobalTheory_SymFrame_HasGen_mul
import Theorems.hex_9c.hex_f1.Thm_GlobalTheory_TauTwist_IsScalarForm_mul
import Theorems.hex_00.hex_33.Thm_GlobalTheory_ThetaBundleSym_HasFactor_mul
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_7e.hex_d0.Thm_GlobalTheory_ThetaCompare_Reg_mul
import Theorems.hex_e6.hex_9d.Thm_GlobalTheory_ThetaModelGroup_RegAt_mul
import Theorems.hex_ea.hex_5a.Thm_GlobalTheory_ThickIso_Rel_mul
import Theorems.hex_66.hex_87.Thm_GlobalTheory_Toroidal_IsMonomial_nonneg
import Theorems.hex_1e.hex_40.Thm_GlobalTheory_TorusElliptic_Rapid_mul
import Theorems.hex_7c.hex_10.Thm_GlobalTheory_TrueGeo_Base_valAt_zpow
import Theorems.hex_20.hex_b1.Thm_GlobalTheory_TrueGeo_IndScale_unitAt_constFn
import Theorems.hex_3e.hex_23.Thm_GlobalTheory_TrueGeo_OfModel_valAt_algebraMap
import Theorems.hex_c6.hex_f9.Thm_GlobalTheory_TrueGeo_OfModel_valAt_mul
import Theorems.hex_08.hex_a0.Thm_GlobalTheory_TrueGeo_ProjTest_valAt_algebraMap
import Theorems.hex_ff.hex_71.Thm_GlobalTheory_TrueGeo_ResReg_regAt
import Theorems.hex_80.hex_49.Thm_GlobalTheory_TrueGeo_Res_regAt_pow
import Theorems.hex_17.hex_ae.Thm_GlobalTheory_TrueGeo_Res_valAt_mul
import Theorems.hex_cf.hex_6c.Thm_GlobalTheory_TrueGeo_Res_valAt_pow
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwistZero_Triv_mul
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_77.hex_55.Thm_GlobalTheory_UT_CoefField_HE_mul
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_e1.hex_a1.Thm_GlobalTheory_UT_CoefVal_HV_mul
import Theorems.hex_f8.hex_69.Thm_GlobalTheory_UT_PhiOrder_Rep_mul
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_UT_SymFrame_GRep_mul
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_UU_BoxSec_Rep_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_a7.hex_1e.Thm_GlobalTheory_VB_IsMaxSubDeg_nonneg
import Theorems.hex_98.hex_65.Thm_GlobalTheory_VB_IsSplitBy_injective
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_4e.hex_65.Thm_GlobalTheory_VolPoly_Emb_mul
import Theorems.hex_28.hex_04.Thm_GlobalTheory_VolPoly_HasFormSystem_mul
import Theorems.hex_f2.hex_bb.Thm_GlobalTheory_VolPoly_IsSec_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_19.hex_14.Thm_GlobalTheory_ZH_FrameNorm_Reg_mul
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_cc.hex_8a.Thm_GlobalTheory_ZH_PowSec_Reg_mul
import Theorems.hex_1b.hex_31.Thm_GlobalTheory_ZH_TorusVal_NormIs_mul
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_93.hex_88.Thm_GlobalTheory_ZH_TwSec_Cob_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_b1.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_TB_WickVanishing_exp_add
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_f2.hex_37.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mul
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_1d.hex_1d.Thm_ReciprocityTheory_PGsh_Up_MulStable_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.Mean4O GlobalTheory.LineNorm GlobalTheory.CoverNorm GlobalTheory.VertForm GlobalTheory.HtGen
open Formalism.MainNotions.DIV.Cons (intO)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HtGen
namespace GlobalTheory.HtGen
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (Y : Var F) (V : Cover Y) (f : Y.X → Y.Fn)
    (ψ φ : ∀ v : HeightOneSpectrum (𝓞 F), TrueGeo.Ext v → AlgPt Y → ℝ) (l m : ℕ) (a : ℤ), l ≠ 0 → 0 < m →
    (∀ v e y, (l : 𝓞 F) ∈ v.asIdeal → φ v e y = m * ψ v e y + a * Real.log (e.w (l : AlgebraicClosure F))) →
    GenOver V f ψ l → GenOver V (fun y => f y ^ m) φ l := by
  intro F _ _ Y V f ψ φ l m a hl hm hφ ⟨n, U, s, hU, hreg, hnorm⟩
  have hlF : (l : F) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hl1 : ∀ z : V.G, UnitAt z (l : V.G.functionField) := fun z => by
    have := TrueGeo.IndScale.unitAt_constFn (V.π ≫ Y.str) z hlF
    rwa [map_natCast] at this
  have hlu : ∀ z : V.G, UnitAt z ((l : V.G.functionField) ^ (-a)) := fun z => unitAt_zpow' (hl1 z) (-a)
  have key : ∀ (p : Y.X) (x : V.X) (J : Fin n), (s x J ^ m * (l : V.G.functionField) ^ (-a)) / V.φ (f p ^ m) =
      (s x J / V.φ (f p)) ^ m * (l : V.G.functionField) ^ (-a) := by
    intro p x J
    rw [map_pow, div_pow, div_mul_eq_mul_div]
  have keyd : ∀ (p : Y.X) (x x' : V.X) (J : Fin n),
      (s x J ^ m * (l : V.G.functionField) ^ (-a) - s x' J ^ m * (l : V.G.functionField) ^ (-a)) / V.φ (f p ^ m) =
      ((s x J / V.φ (f p)) ^ m - (s x' J / V.φ (f p)) ^ m) * (l : V.G.functionField) ^ (-a) := by
    intro p x x' J
    rw [map_pow, div_pow, div_pow, sub_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, sub_div]
  refine ⟨n, U, fun x J => s x J ^ m * (l : V.G.functionField) ^ (-a), hU, fun x J z hz => ?_, ?_⟩
  · beta_reduce
    rw [key]
    exact (TrueGeo.Res.regAt_pow (hreg x J z hz) m).mul (hlu z).regAt
  · intro v e y z yt hlv hzy hyt x hx
    beta_reduce
    have hπ : V.π (below z) = below y.1 := by rw [← hzy]; rfl
    have hmem : ∀ x', ⊤ ≤ yt ⁻¹ᵁ U x' → V.j (below z) ∈ U x' := fun x' h => by
      have h1 : (z ≫ V.j) (IsLocalRing.closedPoint _) ∈ U x' := by rw [← hyt]; exact h (Set.mem_univ _)
      exact h1
    have hα : ∀ x', ⊤ ≤ yt ⁻¹ᵁ U x' → ∀ J, RegAt (below z) (s x' J / V.φ (f (below y.1))) := fun x' h J => by
      have := hreg x' J (below z) (hmem x' h)
      rwa [hπ] at this
    have hl0 : (l : AlgebraicClosure F) ≠ 0 := by
      have := (algebraMap F (AlgebraicClosure F)).injective.ne hlF
      rwa [map_natCast, map_zero] at this
    have hwl : 0 < e.w (l : AlgebraicClosure F) := e.w.pos hl0
    have hvl : TrueGeo.valAt z ((l : V.G.functionField) ^ (-a)) = (l : AlgebraicClosure F) ^ (-a) := by
      rw [(TrueGeo.Base.valAt_zpow z (hl1 (below z))).2 (-a)]
      congr 1
      rw [← map_natCast (algebraMap (V.G.presheaf.stalk (below z)) V.G.functionField), TrueGeo.Res.valAt_algebraMap,
        map_natCast]
    have hE : Real.exp (φ v e y) = Real.exp (ψ v e y) ^ m * e.w (l : AlgebraicClosure F) ^ a := by
      rw [hφ v e y hlv, Real.exp_add, Real.exp_nat_mul, mul_comm (a : ℝ), ← Real.rpow_def_of_pos hwl, Real.rpow_intCast]
    have hscale : ∀ β, RegAt (below z) β → e.w (TrueGeo.valAt z (β * (l : V.G.functionField) ^ (-a))) *
        Real.exp (φ v e y) = e.w (TrueGeo.valAt z β) * Real.exp (ψ v e y) ^ m := by
      intro β hβ
      rw [TrueGeo.Res.valAt_mul hβ (hlu _).regAt, hvl, map_mul, map_zpow₀, hE]
      have h1 : e.w (l : AlgebraicClosure F) ^ (-a) * e.w (l : AlgebraicClosure F) ^ a = 1 := by
        rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero _ hwl.ne')]
      linear_combination (e.w (TrueGeo.valAt z β) * Real.exp (ψ v e y) ^ m) * h1
    obtain ⟨h1, ⟨J₀, h2⟩, h3⟩ := hnorm v e y z yt hlv hzy hyt x hx
    have hE0 : 0 ≤ Real.exp (ψ v e y) := (Real.exp_pos _).le
    refine ⟨fun J => ?_, ⟨J₀, ?_⟩, fun x' hx' J => ?_⟩
    · rw [key, hscale _ (TrueGeo.Res.regAt_pow (hα x hx J) m), TrueGeo.Res.valAt_pow (hα x hx J), map_pow, ← mul_pow]
      exact pow_le_one₀ (mul_nonneg (e.w.nonneg _) hE0) (h1 J)
    · rw [key, hscale _ (TrueGeo.Res.regAt_pow (hα x hx J₀) m), TrueGeo.Res.valAt_pow (hα x hx J₀), map_pow,
        ← mul_pow, h2, one_pow]
    · have h1' := (hnorm v e y z yt hlv hzy hyt x' hx').1 J
      have h3' := h3 x' hx' J
      rw [sub_div, valAt_sub' (hα x hx J) (hα x' hx' J)] at h3'
      rw [keyd, hscale _ (regAt_sub' (TrueGeo.Res.regAt_pow (hα x hx J) m) (TrueGeo.Res.regAt_pow (hα x' hx' J) m)),
        valAt_sub' (TrueGeo.Res.regAt_pow (hα x hx J) m) (TrueGeo.Res.regAt_pow (hα x' hx' J) m),
        TrueGeo.Res.valAt_pow (hα x hx J), TrueGeo.Res.valAt_pow (hα x' hx' J)]
      exact (w_pow_sub_le e _ _ hE0 (h1 J) h1' hm).trans_lt h3'
end GlobalTheory.HtGen
