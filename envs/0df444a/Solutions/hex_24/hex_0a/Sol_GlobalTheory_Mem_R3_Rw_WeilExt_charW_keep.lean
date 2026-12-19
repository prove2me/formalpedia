-- Prove2me | solution 1 for GlobalTheory.Mem.R3.Rw.WeilExt.charW_keep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T06:54:09.680615+00:00
-- url     : https://prove2.me/submissions/76ecac5e-33a6-40fa-ae24-9023e8c02f98

import Mathlib
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBaseEnlargementFixedCoefFieldOfCoeffEnlargemen
import Definitions.hex_22.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CrdOver
import Definitions.hex_a8.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RealDatumPrerequisitesUpdateModels
import Definitions.hex_fd.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftsAtAndSeedFacts
import Definitions.hex_3c.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PureTensorOSmul
import Definitions.hex_26.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormMapRowThreeLevelOfCharacterisation
import Definitions.hex_0f.hex_3f.Def_Formalism_LocalToGlobal_IndefiniteReal_FWCentral
import Definitions.hex_c3.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqCjOneSmul
import Theorems.hex_99.hex_e9.Thm_GlobalTheory_Mem_R3_Rw_WeilExt_eq_cj_one_smul
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_8d.hex_b8.Thm_Formalism_GrowthSums_KapPrime_u1
import Theorems.hex_c6.hex_49.Thm_Formalism_IndefR_Links_RealDat_full_P_of_scalar_update
import Theorems.hex_30.hex_0d.Thm_Formalism_IndefR_Links_RealDat_full_Y_of_scalar_update
import Theorems.hex_e3.hex_86.Thm_Formalism_IndefR_Links_RealDat_preliminary_of_scalar_update
import Theorems.hex_61.hex_ae.Thm_Formalism_IndefR_Links_RealDat_weak_chain_of_scalar_update
import Theorems.hex_02.hex_be.Thm_Formalism_IndefR_Links_RealDat_weak_theta_props_of_scalar_update
import Theorems.hex_b6.hex_f7.Thm_Formalism_IndefR_Links_scalars_exist
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
import Theorems.hex_03.hex_68.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_fam
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0
import Theorems.hex_9e.hex_9d.Thm_Formalism_LatticeBaseChangeAlt_BQuot_levels
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_92.hex_e0.Thm_Formalism_MainNotions_Gaps_T0_SumDat_Ok_levels
import Theorems.hex_87.hex_11.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_term
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_4d.hex_d5.Thm_GlobalTheory_ArcPull_IsFibreIso_fam
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_ca.hex_48.Thm_GlobalTheory_CompRatModel_signs
import Theorems.hex_94.hex_fa.Thm_GlobalTheory_EX_DQ_TwAllAt_twAt
import Theorems.hex_03.hex_2c.Thm_GlobalTheory_FibreFrame_Rep_trans
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_HeckeCharacterRestriction_liftsAt_and_seedFacts
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_74.hex_aa.Thm_GlobalTheory_Mem_KeepRef_exists_weak_keep
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Mem_Top_Bl_StepW_trans
import Theorems.hex_c5.hex_6e.Thm_GlobalTheory_Mem_Top_GroupRetwisting_Step_trans
import Theorems.hex_7a.hex_85.Thm_GlobalTheory_Phase_ShapeOps_mu_conj
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_Phase_ShapeOps_mu_ne
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_5d.hex_5d.Thm_GlobalTheory_SW_TensVac_Good_vac
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_7f.hex_4e.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tie
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr
import Theorems.hex_95.hex_80.Thm_ReciprocityTheory_PGsh_a0
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Tr
open GlobalTheory.Mem.KeepRef
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.Mem.R3.Rw.WeilExt
set_option maxHeartbeats 8000000
namespace GlobalTheory.Mem.R3.Rw.WeilExt
theorem _root_.solution (X : Stages) (px : PreX X.B.toPre) (I : Col2.ColIn X.B px) (hX : X.B.fields.Ok) (U : Set I.ι)
    (Xg : Finset (Gc X.B px → X.B.LL)) (tr₀ : TrI X.B px) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks X.toD7.what₂.LL]
    (R₀ : RealDat3 X.toD7 (famR X I hX U Xg tr₀) Ks) (cG : G0 R₀.Pg X.toD7.R.r ≃* G0g X.toD7.nd) (hI : Inputs X.toD7)
    (hXi : IdemClass (D := X.toD7) (famR X I hX U Xg tr₀).A)
    (hEx : ∀ R : RealDat X.toD7 (famR X I hX U Xg tr₀).A Ks, R.Pre1 (face0 X I hX U Xg tr₀).lv2 → R.IsChainW → R.IsThPW → R.ExAt)
    (S : RealDat X.toD7 (famR X I hX U Xg tr₀).A Ks → Prop)
    (hSM : ∀ R HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV ωP vP thF thG, S R →
      S (updM R HX HV HE gE jX jV νY fdY ν0 fd0 νX fdX νV fdV ωP vP thF thG))
    (hS3 : ∀ R ωY ωX vac vacX vY vX ItY ItX ioY ioX Th, S R → S (R.upd3 ωY ωX vac vacX vY vX ItY ItX ioY ioX Th))
    (hS6 : ∀ R kap lam, S R → S (R.upd6 kap lam)) (s0 : S R₀.toRealDat)
    (p0 : R₀.toRealDat.Pre0 (face0 X I hX U Xg tr₀).lv2) (i0 : R₀.IsInert) (t0 : R₀.IsTup) (a0 : R₀.AllPlaces)
    (k0 : Keep R₀.toRealDat (face0 X I hX U Xg tr₀).lv2 cG) (b0 : BrgStd X I hX U Xg tr₀ R₀.toRealDat) (x0 : R₀.toRealDat.grp_chiW)
    (hW : ModW R₀.toRealDat) (hω : WeilAt R₀.toRealDat (famR X I hX U Xg tr₀).A.μ0) (hV : ModVAt R₀.toRealDat (famR X I hX U Xg tr₀).A.μ0)
    (hl : LiftAt R₀.toRealDat (famR X I hX U Xg tr₀).A.μ0) (hr : RatAt R₀.toRealDat (famR X I hX U Xg tr₀).A.μ0) :
    ∃ (tr : TrI X.B px) (R : RealDat3 X.toD7 (famR X I hX U Xg tr) Ks) (cG' : G0 R.Pg X.toD7.R.r ≃* G0g X.toD7.nd),
      Pins R (face0 X I hX U Xg tr) cG' ∧ R.toRealDat.ExAt ∧ R.toRealDat.toLevCh = R₀.toRealDat.toLevCh ∧ HEq R.eG R₀.eG ∧ HEq cG' cG ∧
      R.mu = R₀.mu ∧ R.twPl = R₀.twPl ∧ BrgStd X I hX U Xg tr R.toRealDat ∧ S R.toRealDat ∧
      SameAt (A := (famR X I hX U Xg tr₀).A) R₀.toRealDat R.toRealDat (famR X I hX U Xg tr₀).A.μ0 := by
  classical
  ((have x_mx := (GlobalTheory.HeckeCharacterRestriction.liftsAt_and_seedFacts X.toD7 _ _ _ (famR X I hX U Xg tr₀).A Ks (face0 X I hX U Xg tr₀).lv2); obtain ⟨hL, hF⟩ := x_mx))
  ((have x_mx := (exists_weak_keep hI hXi hL hF
    (fun R => (RealDat3.IsInert (⟨R, R₀.plI, R₀.SF, R₀.phs, R₀.lam3⟩ : RealDat3 X.toD7 (famR X I hX U Xg tr₀) Ks) ∧
      RealDat3.IsTup (⟨R, R₀.plI, R₀.SF, R₀.phs, R₀.lam3⟩ : RealDat3 X.toD7 (famR X I hX U Xg tr₀) Ks) ∧
      RealDat3.AllPlaces (⟨R, R₀.plI, R₀.SF, R₀.phs, R₀.lam3⟩ : RealDat3 X.toD7 (famR X I hX U Xg tr₀) Ks) ∧
      R.toLevCh = R₀.toLevCh ∧ HEq R.eG R₀.eG ∧ R.mu = R₀.mu ∧ R.twPl = R₀.twPl ∧
      BrgStd X I hX U Xg tr₀ R ∧ R.grp_chiW ∧
      ∀ c : G0 R.Pg X.toD7.R.r ≃* G0g X.toD7.nd, HEq c cG → Keep (A3 := (famR X I hX U Xg tr₀)) R (face0 X I hX U Xg tr₀).lv2 c) ∧ S R)
    (fun R a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 ⟨h, s⟩ => ⟨by (((
  obtain ⟨i_mx, u_mx, a_mx, l_mx, e_mx, m_mx, w_mx, b_mx, x, k_mx⟩ := (h)
  refine ⟨⟨i_mx.tie, i_mx.onto, i_mx.hR, i_mx.hL, i_mx.SF⟩, ⟨u_mx.mu_off, u_mx.mu_used, u_mx.mu_ne, u_mx.mu_conj, u_mx.mu_on⟩, a_mx, l_mx, e_mx, m_mx, w_mx, b_mx, x, fun c hc => ?_⟩
  have kv_mx := k_mx c hc
  exact ⟨kv_mx.std, kv_mx.signs, kv_mx.frames, kv_mx.beta, kv_mx.prX, kv_mx.grp, kv_mx.psi, kv_mx.guard, kv_mx.valKs, kv_mx.frameKs, kv_mx.levKs⟩))), hSM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ s⟩)
    (fun R a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 ⟨h, s⟩ => ⟨by (((
  obtain ⟨i_mx, u_mx, a_mx, l_mx, e_mx, m_mx, w_mx, b_mx, x, k_mx⟩ := (h)
  refine ⟨⟨i_mx.tie, i_mx.onto, i_mx.hR, i_mx.hL, i_mx.SF⟩, ⟨u_mx.mu_off, u_mx.mu_used, u_mx.mu_ne, u_mx.mu_conj, u_mx.mu_on⟩, a_mx, l_mx, e_mx, m_mx, w_mx, b_mx, x, fun c hc => ?_⟩
  have kv_mx := k_mx c hc
  exact ⟨kv_mx.std, kv_mx.signs, kv_mx.frames, kv_mx.beta, kv_mx.prX, kv_mx.grp, kv_mx.psi, kv_mx.guard, kv_mx.valKs, kv_mx.frameKs, kv_mx.levKs⟩))), hS3 _ _ _ _ _ _ _ _ _ _ _ _ s⟩)
    R₀.toRealDat p0 ⟨⟨⟨i0.tie, i0.onto, i0.hR, i0.hL, i0.SF⟩, ⟨t0.mu_off, t0.mu_used, t0.mu_ne, t0.mu_conj, t0.mu_on⟩, a0, rfl, HEq.rfl,
      rfl, rfl, b0, x0, fun c hc => by cases eq_of_heq hc; exact k0⟩, s0⟩ hW hω hV hl hr); obtain ⟨R1, p1, c1, t1, f1, g1, ⟨q1, s1⟩, m1, hrat⟩ := x_mx))
  obtain ⟨i1, u1, a1, l1, e1, mu1, w1, b1, x1, k1⟩ := q1
  have hc : ∃ c : G0 R1.Pg X.toD7.R.r ≃* G0g X.toD7.nd, HEq c cG := by
    rw [show R1.Pg = R₀.Pg from congrArg (fun L => L.Pg) l1]
    exact ⟨cG, HEq.rfl⟩
  obtain ⟨cutoffDeriv, hcG1⟩ := hc
  let R2₀ : RealDat3 X.toD7 (famR X I hX U Xg tr₀) Ks := ⟨R1, R₀.plI, R₀.SF, fun _ => 1, R₀.lam3⟩
  have htr : ∃ tr : TrI X.B px, (∃ t', R2₀.TrISem (face0 X I hX U Xg tr₀) t' ∧ SepWith (famR X I hX U Xg tr₀) t') →
      R2₀.TrISem (face0 X I hX U Xg tr₀) tr ∧ SepWith (famR X I hX U Xg tr₀) tr := by
    by_cases h : ∃ t', R2₀.TrISem (face0 X I hX U Xg tr₀) t' ∧ SepWith (famR X I hX U Xg tr₀) t'
    · obtain ⟨t', h'⟩ := h
      exact ⟨t', fun _ => h'⟩
    · exact ⟨tr₀, fun h' => absurd h' h⟩
  obtain ⟨tr, htr⟩ := htr
  let R2 : RealDat3 X.toD7 (famR X I hX U Xg tr) Ks := ⟨R1, R₀.plI, R₀.SF, fun _ => 1, R₀.lam3⟩
  ((have x_mx := (scalars_exist (F := face0 X I hX U Xg tr) R2); obtain ⟨kap, lam, hs⟩ := x_mx))
  have p6 := RealDat.preliminary_of_scalar_update p1 kap R2.lam
  have f6 := RealDat.full_Y_of_scalar_update f1 kap R2.lam
  have c6 := RealDat.weak_chain_of_scalar_update c1 kap R2.lam
  have t6 := RealDat.weak_theta_props_of_scalar_update t1 kap R2.lam
  have g6 := RealDat.full_P_of_scalar_update g1 kap R2.lam
  have hphs : (R2.updS kap lam).phase := by
    intro i
    refine ⟨show ‖(1 : ℂ)‖ = 1 from norm_one, fun _ x => ?_⟩
    ((have x_mx := (hrat i x); obtain ⟨y, hy⟩ := x_mx))
    refine ⟨y, ?_⟩
    exact (by with_unfolding_all exact (hy.trans (eq_cj_one_smul (twAt X.toD7.what₂.embLL (famR X I hX U Xg tr₀).A.v0) _) :))
  have kv := k1 cutoffDeriv hcG1
  exact ⟨tr, R2.updS kap lam, cutoffDeriv, ⟨⟨⟨p6.1.lev, ⟨p6.1.red_R, p6.1.red_L, p6.1.levels, p6.1.record, x1⟩,
      p6.1.fam, p6.2, c6, t6⟩, ⟨⟨i1.tie.plI_inj, i1.tie.okI⟩, i1.onto, i1.hR, i1.hL, i1.SF⟩, f6.1, f6.2, g6, hs,
      ⟨u1.mu_off, u1.mu_used, u1.mu_ne, u1.mu_conj, u1.mu_on⟩, hphs, a1⟩,
    ⟨kv.std, kv.signs, kv.frames, kv.beta, kv.prX, kv.grp, kv.psi, kv.guard, kv.valKs, kv.frameKs, kv.levKs⟩,
    fun _ => rfl, fun h => htr h⟩, hEx _ p6 c6 t6, l1, e1, hcG1, mu1, w1, b1, hS6 _ kap R2.lam s1, m1⟩
end GlobalTheory.Mem.R3.Rw.WeilExt
