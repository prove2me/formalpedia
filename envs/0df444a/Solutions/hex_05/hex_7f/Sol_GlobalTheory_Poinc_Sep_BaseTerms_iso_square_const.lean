-- Prove2me | solution 1 for GlobalTheory.Poinc.Sep.BaseTerms.iso_square_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:29:48.330704+00:00
-- url     : https://prove2.me/submissions/2a683b95-1b14-45c6-ac68-c44ae69c72f1

import Mathlib
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LamRange
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Definitions.hex_ba.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrPull
import Definitions.hex_01.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsFrameTwoLevels
import Definitions.hex_ad.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformisationDataBeforeChoice
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_f0.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFramesSectionValuesRatioRootOfUnity
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_8c.hex_dd.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_GtPtsVal
import Definitions.hex_16.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesAlongThetaTowerRootOfUnityPower
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_de.hex_ab.Thm_GlobalTheory_AbelianLocusNormalisation_exists_comp
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5d.hex_c5.Thm_GlobalTheory_BoxExpansion_exists_ratio
import Theorems.hex_fe.hex_83.Thm_GlobalTheory_CommutatorPairing_exists_ratio
import Theorems.hex_21.hex_9c.Thm_GlobalTheory_CoordReduction_exists_ratio
import Theorems.hex_05.hex_38.Thm_GlobalTheory_EquivDesc_exists_ratio
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_43.hex_5c.Thm_GlobalTheory_FieldDescentGen_exists_ratio
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_f5.hex_a3.Thm_GlobalTheory_FormalPoint_exists_ratio
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_8e.hex_3a.Thm_GlobalTheory_GenericTriv_exists_ratio
import Theorems.hex_55.hex_b6.Thm_GlobalTheory_GoodPoint_exists_ratio
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_IntegralJets_exists_ratio
import Theorems.hex_82.hex_b0.Thm_GlobalTheory_IsoDesc_IsQuot_exists_ratio
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_77.hex_66.Thm_GlobalTheory_PreUnifLocal_exists_ratio
import Theorems.hex_3f.hex_88.Thm_GlobalTheory_PreUnif_exists_ratio
import Theorems.hex_a9.hex_1b.Thm_GlobalTheory_PsiExists_exists_ratio
import Theorems.hex_bf.hex_28.Thm_GlobalTheory_PsiScalUnit_exists_ratio
import Theorems.hex_76.hex_24.Thm_GlobalTheory_QkPairing_exists_ratio
import Theorems.hex_32.hex_23.Thm_GlobalTheory_RankBundle_exists_ratio
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_42.hex_b4.Thm_GlobalTheory_RigidLinearisation_exists_ratio
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_47.hex_d7.Thm_GlobalTheory_SS_OrdTwist_exists_ratio
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_2a.hex_d9.Thm_GlobalTheory_SectionRatio_exists_ratio
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_64.hex_0e.Thm_GlobalTheory_SymLiftOdd_exists_ratio
import Theorems.hex_c3.hex_99.Thm_GlobalTheory_ThetaAct_exists_ratio
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_8f.hex_10.Thm_GlobalTheory_ThetaLocal_exists_ratio
import Theorems.hex_37.hex_a7.Thm_GlobalTheory_ThetaSpecialise_exists_ratio
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_33.hex_e4.Thm_GlobalTheory_TorsionZero_exists_ratio
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_97.hex_e1.Thm_GlobalTheory_TorusCube_exists_ratio
import Theorems.hex_1e.hex_b7.Thm_GlobalTheory_TorusInvariance_exists_ratio
import Theorems.hex_ef.hex_1e.Thm_GlobalTheory_TripleMap_exists_ratio
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_40.hex_17.Thm_GlobalTheory_UT_PullDescent_exists_ratio
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_b5.hex_f3.Thm_GlobalTheory_UT_SymLiftPhi_exists_ratio
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_72.hex_f8.Thm_GlobalTheory_UU_IntGen_exists_ratio
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_UU_IsCPMap_exists_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_b0.hex_e7.Thm_GlobalTheory_Unif_RigidifyIso_exists_ratio
import Theorems.hex_a2.hex_a2.Thm_GlobalTheory_VeryAmplePow_exists_ratio
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_c8.hex_40.Thm_GlobalTheory_WeilMul_exists_ratio
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9a.hex_25.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_exists_ratio
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e5.hex_66.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_pgen_comp
import Theorems.hex_d9.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_comp
import Theorems.hex_dd.hex_b1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_ratio
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
import Theorems.hex_88.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_exists_comp
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.Poinc.Sep.BaseTerms
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.BaseTerms
namespace GlobalTheory.Poinc.Sep.BaseTerms
theorem _root_.solution {S : Scheme.{0}} (A₂ : PolAV S) {Y X₁ X₂ : Scheme.{0}} {M : LB Y} {L₁ : LB X₁} {L₂ : LB X₂}
    (hM : M.IsLB) (hL₁ : L₁.IsLB) (hL₂ : L₂.IsLB) {ψ : A₂.A.left ⟶ Y} {a : Y ⟶ X₁} {b : A₂.A.left ⟶ X₂}
    {c : X₂ ⟶ X₁} (hc : b ≫ c = ψ ≫ a) (w : LB.Iso A₂.L (M.pull ψ)) (wl : LB.Iso M (L₁.pull a))
    (wl₂ : LB.Iso A₂.L (L₂.pull b)) (w₀ : LB.Iso L₂ (L₁.pull c)) (hw : w.IsGen) (hwl : wl.IsGen) (hwl₂ : wl₂.IsGen)
    (hw₀ : w₀.IsGen) :
    ∃ c₁ : Γ(S, ⊤)ˣ, ∀ (Z : Scheme.{0}) (r : Z ⟶ A₂.A.left) (z : Z) (j₁ : L₁.ι) (j : M.ι) (j₂ : L₂.ι) (k : A₂.L.ι),
      a (ψ (r z)) ∈ L₁.U j₁ → ψ (r z) ∈ M.U j → b (r z) ∈ L₂.U j₂ → r z ∈ A₂.L.U k →
      gw wl (r ≫ ψ) z j₁ j * gw w r z j k = gm (r ≫ A₂.A.hom) z ⊤ c₁ * (gw w₀ (r ≫ b) z j₁ j₂ * gw wl₂ r z j₂ k) := by
  have pw := (isGen_iff w).1 hw
  have pwl := (isGen_iff wl).1 hwl
  have pwl₂ := (isGen_iff wl₂).1 hwl₂
  have pw₀ := (isGen_iff w₀).1 hw₀
  obtain ⟨wa, Ta⟩ := exists_comp hM wl w pwl pw hL₁ A₂.isLB
  obtain ⟨wb, Tb⟩ := exists_comp hL₂ w₀ wl₂ pw₀ pwl₂ hL₁ A₂.isLB
  have pa := Ta.pgen_comp hM pwl pw
  have pb := Tb.pgen_comp hL₂ pw₀ pwl₂
  have conv : ∀ (F₁ F₂ : A₂.A.left ⟶ X₁) (_ : F₁ = F₂) (u : LB.Iso A₂.L (L₁.pull F₁)), PGen u →
      ∃ u' : LB.Iso A₂.L (L₁.pull F₂), PGen u' ∧ ∀ (Z : Scheme.{0}) (r : Z ⟶ A₂.A.left) (z : Z) j k,
        gw u' r z j k = gw u r z j k := by
    rintro F₁ _ rfl u hu
    exact ⟨u, hu, fun _ _ _ _ _ => rfl⟩
  obtain ⟨wb', pb', hb'⟩ := conv _ _ hc wb pb
  obtain ⟨u, hu⟩ := GlobalTheory.PreUnif.exists_ratio hL₁ A₂.isLB wa wb' pa pb'
  have hA := A₂.isAb
  obtain ⟨s, hs⟩ := (GlobalTheory.globalFns_holds S A₂.A hA).2 u.val
  obtain ⟨s', hs'⟩ := (GlobalTheory.globalFns_holds S A₂.A hA).2 (u⁻¹).val
  have hss : s * s' = 1 := (GlobalTheory.globalFns_holds S A₂.A hA).1 (by rw [map_mul, hs, hs', Units.mul_inv, map_one])
  let c₁ : Γ(S, ⊤)ˣ := ⟨s, s', hss, (mul_comm _ _).trans hss⟩
  refine ⟨c₁, fun Z r z j₁ j j₂ k h₁ hj h₂ hk => ?_⟩
  have hm₁ : c (b (r z)) ∈ L₁.U j₁ := by
    have e : (b ≫ c) (r z) = (ψ ≫ a) (r z) := by rw [hc]
    exact e ▸ h₁
  have e : gm (r ≫ A₂.A.hom) z ⊤ c₁ = gm r z ⊤ u := by
    rw [← gm_pull r A₂.A.hom z ⊤ trivial c₁]
    show gm r z ⊤ (pullU A₂.A.hom ⊤ c₁) = _
    congr 1
    exact Units.ext hs
  rw [← Ta Z r z j₁ j k h₁ hj hk, hu Z r z j₁ k h₁ hk, hb' Z r z j₁ k, Tb Z r z j₁ j₂ k hm₁ h₂ hk, e]
end GlobalTheory.Poinc.Sep.BaseTerms
