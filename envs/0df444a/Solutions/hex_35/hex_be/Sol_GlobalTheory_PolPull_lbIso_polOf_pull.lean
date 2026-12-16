-- Prove2me | solution 1 for GlobalTheory.PolPull.lbIso_polOf_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:36:00.541555+00:00
-- url     : https://prove2.me/submissions/69add53b-7084-4175-ba79-dc9ebc314800

import Mathlib
import Definitions.hex_20.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsChartOf
import Definitions.hex_13.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationBaseChangeModels
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_69.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationComapOpenImmersion
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_Algebraise_gm_pull_g
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_bf.hex_0d.Thm_GlobalTheory_ArcDataDescent_lbIso_pull
import Theorems.hex_22.hex_b3.Thm_GlobalTheory_ArcUnique_lbIso_pull
import Theorems.hex_04.hex_c0.Thm_GlobalTheory_CechPic_cls_dual
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_CechPic_cls_lbPow
import Theorems.hex_22.hex_fb.Thm_GlobalTheory_CechPic_cls_tens
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_f2.hex_2d.Thm_GlobalTheory_DominatesStalk_eq_top_iff
import Theorems.hex_2e.hex_1c.Thm_GlobalTheory_EffCartierData_effCartier_idealSheaf
import Theorems.hex_83.hex_0d.Thm_GlobalTheory_EffCartierData_keepsRegular_iff_effCartier
import Theorems.hex_eb.hex_6d.Thm_GlobalTheory_EffCartierData_lbIso_of_idealSheaf_eq
import Theorems.hex_c1.hex_ea.Thm_GlobalTheory_EffCartierData_lbIso_pull
import Theorems.hex_4b.hex_7e.Thm_GlobalTheory_Ex_GenericFibre_lbIso_pull
import Theorems.hex_42.hex_d2.Thm_GlobalTheory_FamRep_lbIso_pull
import Theorems.hex_58.hex_7b.Thm_GlobalTheory_FlagMod_ev_detChg_mul
import Theorems.hex_cf.hex_63.Thm_GlobalTheory_FlagMod_isLB_of_ev
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_19.hex_aa.Thm_GlobalTheory_IsBig_tens
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_4b.hex_e5.Thm_GlobalTheory_LN_GenericPoint_lbIso_pull
import Theorems.hex_fa.hex_ca.Thm_GlobalTheory_LevelExpansion_wchart_le
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_f1.hex_bd.Thm_GlobalTheory_PELPull_lbIso_pull
import Theorems.hex_82.hex_5e.Thm_GlobalTheory_PolFin_ev_pull_g
import Theorems.hex_47.hex_61.Thm_GlobalTheory_PolFin_isLB_detLie_of_polOf
import Theorems.hex_ea.hex_1f.Thm_GlobalTheory_PolFin_lbIso_detLie
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_25.hex_e6.Thm_GlobalTheory_ThetaAffineGlue_lbIso_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_ec.hex_60.Thm_GlobalTheory_UT_CoefVal_HV_le
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_84.hex_6c.Thm_GlobalTheory_UU_TrivTwist_gm_pull_g
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_21.hex_79.Thm_GlobalTheory_ZH_PolAgree_lbIso_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_fd.hex_e1.Thm_GlobalTheory_isLB_lbPow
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
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.Reg GlobalTheory.FlagMod
open GlobalTheory GlobalTheory.PolPull
namespace GlobalTheory.PolPull
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H} {Xo : Moduli D l} {c : Coeff l} {O O' : Type} [CommRing O] [CommRing O'] {β : O →+* c.F} {β' : O' →+* c.F} (Y : Model Xo c β) (Y' : Model Xo c β') (v : Y'.X ⟶ Y.X), ∀ (DY : EffCartierData Y.X) (DY' : EffCartierData Y'.X) (m : ℕ), IsOpenImmersion v → Nonempty (SABMap Y'.t Y.t v) → DY.idealSheaf.comap v = DY'.idealSheaf → ((polOf Y m DY).pull v).IsLB → (polOf Y' m DY').IsLB → LBIso (polOf Y' m DY') ((polOf Y m DY).pull v) := by
  intro E _ _ _ H D l Xo c O O' _ _ β β' Y Y' v DY DY' m hv ⟨n⟩ hI hP hP'
  have hA' := PolFin.isLB_detLie_of_polOf hP'
  have hdet : LBIso ((detLie Y).pull v) (detLie Y') := PolFin.lbIso_detLie n.cart
  have hk : DY.KeepsRegular v := (DY.keepsRegular_iff_effCartier v).2 (hI.symm ▸ DY'.effCartier_idealSheaf)
  have hB := pull_isLB DY.isLB_lb v
  have hdiv : LBIso DY'.lb (DY.lb.pull v) :=
    LBIso.trans DY'.isLB_lb (DY.pull v hk).isLB_lb hB
      (EffCartierData.lbIso_of_idealSheaf_eq _ _ (hI.symm.trans (DY.idealSheaf_pull v hk).symm))
      (DY.lbIso_pull v hk)
  have hAv : ((detLie Y).pull v).IsLB := by
    refine isLB_of_ev _ (eq_top_iff.2 fun y _ => ?_) fun I J K S _ z hij hjk hik => ?_
    · obtain ⟨J, hJ⟩ := TopologicalSpace.Opens.mem_iSup.1 (hP.cover.ge (Set.mem_univ y))
      exact TopologicalSpace.Opens.mem_iSup.2 ⟨fun _ => (J PUnit.unit).1 PUnit.unit,
        mem_pull.2 (LB.wchart_le _ _ _ PUnit.unit (mem_pull.1 hJ).1)⟩
    · have le : ∀ I J : ((detLie Y).pull v).ι, ((detLie Y).pull v).U I ⊓ ((detLie Y).pull v).U J ≤
          v ⁻¹ᵁ ((detLie Y).U (I PUnit.unit) ⊓ (detLie Y).U (J PUnit.unit)) := fun I J =>
        le_inf (inf_le_left.trans (LB.wchart_le _ _ I PUnit.unit)) (inf_le_right.trans (LB.wchart_le _ _ J PUnit.unit))
      rw [PolFin.ev_pull_g _ v z I J hij (le_preimage_map v (le I J) hij),
        PolFin.ev_pull_g _ v z J K hjk (le_preimage_map v (le J K) hjk),
        PolFin.ev_pull_g _ v z I K hik (le_preimage_map v (le I K) hik)]
      exact ev_detChg_mul _ _ _ (z ≫ v) _ _ _
  have hQ : (CechPic.tens (lbPow (CechPic.dual ((detLie Y).pull v)) m) (CechPic.dual (DY.lb.pull v))).IsLB :=
    CechPic.isLB_tens (isLB_lbPow (CechPic.isLB_dual hAv) m) (CechPic.isLB_dual hB)
  have le : ∀ J : ((polOf Y m DY).pull v).ι, ((polOf Y m DY).pull v).U J ≤ (𝟙 Y'.X) ⁻¹ᵁ
      (CechPic.tens (lbPow (CechPic.dual ((detLie Y).pull v)) m) (CechPic.dual (DY.lb.pull v))).U
        (fun _ _ => (J PUnit.unit).1 PUnit.unit, fun _ => (J PUnit.unit).2) := fun J y hy =>
    ⟨mem_powChart.2 (mem_pull.2 (mem_powChart.1 (mem_pull.1 hy).1)), mem_pull.2 (mem_pull.1 hy).2⟩
  have ch : ChartPull ((polOf Y m DY).pull v)
      (CechPic.tens (lbPow (CechPic.dual ((detLie Y).pull v)) m) (CechPic.dual (DY.lb.pull v))) (𝟙 _) :=
    { idx := fun J => (fun _ _ => (J PUnit.unit).1 PUnit.unit, fun _ => (J PUnit.unit).2)
      le := le
      g := fun y J J' hJ hJ' => by
        have h1 := mem_pull.1 hJ
        have h2 := mem_pull.1 hJ'
        have k1 := le J hJ
        have k2 := le J' hJ'
        refine (gm_pull_g (polOf Y m DY) v (𝟙 _) y J J' hJ hJ').trans ?_
        refine (CechPic.gm_tens (lbPow (GlobalTheory.FlagMod.detOm Y) m) (CechPic.dual DY.lb) (𝟙 _ ≫ v) y _ _ h1 h2).trans ?_
        refine Eq.trans ?_ (CechPic.gm_tens _ _ (𝟙 _) y _ _ k1 k2).symm
        refine congrArg₂ (· * ·) ?_ ?_
        · refine (gm_lbPow_g m (𝟙 _ ≫ v) y _ _ h1.1 h2.1).trans ?_
          refine Eq.trans ?_ (gm_lbPow_g m (𝟙 _) y _ _ k1.1 k2.1).symm
          refine congrArg (· ^ m) ((map_inv _ _).trans (Eq.trans ?_ (map_inv _ _).symm))
          refine congrArg (·⁻¹) (Eq.symm ((gm_pull_g (detLie Y) v (𝟙 _) y _ _ (mem_powChart.1 k1.1) (mem_powChart.1 k2.1)).trans ?_))
          rfl
        · refine (map_inv _ _).trans (Eq.trans ?_ (map_inv _ _).symm)
          exact congrArg (·⁻¹) (gm_pull_g DY.lb v (𝟙 _) y _ _ k1.2 k2.2).symm }
  have hPQ : LBIso ((polOf Y m DY).pull v)
      (CechPic.tens (lbPow (CechPic.dual ((detLie Y).pull v)) m) (CechPic.dual (DY.lb.pull v))) :=
    CechPic.iso_of_chart hQ ch
  have cl : ∀ {X : Scheme.{0}} {L B : LB X} (hL : L.IsLB) (hB : B.IsLB)
      (h : (CechPic.tens (lbPow (CechPic.dual L) m) (CechPic.dual B)).IsLB),
      CechPic.cls _ h = m • -CechPic.cls L hL + -CechPic.cls B hB := fun hL hB h => by
    rw [CechPic.cls_tens (isLB_lbPow (CechPic.isLB_dual hL) m) (CechPic.isLB_dual hB),
      CechPic.cls_lbPow (CechPic.isLB_dual hL), CechPic.cls_dual hL, CechPic.cls_dual hB]
  refine (CechPic.cls_eq_iff hP' hP).1 ((cl hA' DY'.isLB_lb hP').trans (Eq.trans ?_
    ((cl hAv hB hQ).symm.trans ((CechPic.cls_eq_iff hP hQ).2 hPQ).symm)))
  rw [(CechPic.cls_eq_iff hAv hA').2 hdet, (CechPic.cls_eq_iff DY'.isLB_lb hB).2 hdiv]
end GlobalTheory.PolPull
