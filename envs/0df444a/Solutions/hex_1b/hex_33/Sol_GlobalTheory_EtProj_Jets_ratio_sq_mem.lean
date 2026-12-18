-- Prove2me | solution 1 for GlobalTheory.EtProj.Jets.ratio_sq_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T01:43:43.797669+00:00
-- url     : https://prove2.me/submissions/6327792d-fdfb-421f-86f4-753f9d0cd78e

import Mathlib
import Definitions.hex_33.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioSelf
import Definitions.hex_d9.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAffCoverSpec
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_7f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RingKrullDimLeOfQuasiFinite
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGenericForms
import Definitions.hex_ad.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCotangentBasis
import Definitions.hex_aa.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FRatioLinear
import Definitions.hex_20.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RatioSpanCotangentChangeDenominator
import Definitions.hex_f0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsProjFormNonvanishingGenericPointComplexPoi
import Definitions.hex_91.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsFormsVanishingComplexPointsFullJets
import Theorems.hex_65.hex_9f.Thm_GlobalTheory_EtProj_Jets_ev_ratio_eq_zero_iff
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_63.hex_71.Thm_GlobalTheory_EtProj_fRatio_self
import Theorems.hex_7b.hex_36.Thm_GlobalTheory_EtProj_mem_fOpen
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6e.hex_e4.Thm_GlobalTheory_UU_IntGen_frac_mul
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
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
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.CechDR GlobalTheory.PD
set_option autoImplicit false
noncomputable section
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.EtProj GlobalTheory.EtProj.Jets
open GlobalTheory.ProjSpace GlobalTheory.ProjFrac
namespace GlobalTheory.EtProj.Jets
theorem _root_.solution {X : Scheme.{0}} {p : X ⟶ Sp ℂ} {N : ℕ} (ι : X ⟶ PSpace ℂ N) {m : ℕ}
    {q f₀ : MvPolynomial (Fin (N + 1)) ℂ} (hq : q ∈ grading ℂ N m)
    (hh : q * q ∈ grading ℂ N (m + m)) (hf₀ : f₀ ∈ grading ℂ N (m + m))
    {y : CxPts p (RingHom.id ℂ)} (hy : y ∈ CxPts.ptsIn p (RingHom.id ℂ) (fOpen ι f₀))
    (hyq : q ∈ (ι.base (y.1 (IsLocalRing.closedPoint ℂ))).asHomogeneousIdeal) :
    fRatio ι (q * q) f₀ hh hf₀ ∈ RingHom.ker (CxPts.evHom hy) ^ 2 := by
  have hle : f₀ ∈ grading ℂ N m * grading ℂ N m := by
    have e : ∀ k, grading ℂ N k = grading ℂ N 1 ^ k := fun k =>
      (MvPolynomial.homogeneousSubmodule_one_pow _ k).symm
    rw [e m, ← pow_add, ← e]
    exact hf₀
  have hK : ∀ b (hb : b ∈ grading ℂ N m),
      fRatio ι (q * b) f₀ (SetLike.mul_mem_graded hq hb) hf₀ ∈ RingHom.ker (CxPts.evHom hy) := by
    intro b hb
    refine (ev_ratio_eq_zero_iff ι _ hf₀ hy).2 fun h => ?_
    exact (mem_fOpen ι _ _).1 (CxPts.mem_ptsIn.1 h) (Ideal.mul_mem_right b _ hyq)
  have key : ∀ f ∈ grading ℂ N m * grading ℂ N m, ∃ hf : f ∈ grading ℂ N (m + m),
      fRatio ι (q * q) f₀ hh hf₀ * fRatio ι f f₀ hf hf₀ ∈ RingHom.ker (CxPts.evHom hy) ^ 2 := by
    intro f hf
    refine Submodule.mul_induction_on hf ?_ ?_
    · intro b hb c hc
      refine ⟨SetLike.mul_mem_graded hb hc, ?_⟩
      have e : fRatio ι (q * q) f₀ hh hf₀ * fRatio ι (b * c) f₀ (SetLike.mul_mem_graded hb hc) hf₀ =
          fRatio ι (q * b) f₀ (SetLike.mul_mem_graded hq hb) hf₀ *
            fRatio ι (q * c) f₀ (SetLike.mul_mem_graded hq hc) hf₀ := by
        unfold fRatio
        refine (map_mul _ _ _).symm.trans (Eq.trans (congrArg _ ?_) (map_mul _ _ _))
        exact frac_mul.trans ((frac_eq (by ring)).trans frac_mul.symm)
      rw [e, pow_two]
      exact Ideal.mul_mem_mul (hK b hb) (hK c hc)
    · rintro b c ⟨hb, hb'⟩ ⟨hc, hc'⟩
      refine ⟨add_mem hb hc, ?_⟩
      rw [fRatio_add_n ι hb hc, mul_add]
      exact add_mem hb' hc'
  obtain ⟨_, h⟩ := key f₀ hle
  rwa [fRatio_self, mul_one] at h
end GlobalTheory.EtProj.Jets
