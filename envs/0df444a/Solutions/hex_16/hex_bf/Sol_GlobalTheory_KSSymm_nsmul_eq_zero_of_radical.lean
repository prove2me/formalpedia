-- Prove2me | solution 1 for GlobalTheory.KSSymm.nsmul_eq_zero_of_radical
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:43.288339+00:00
-- url     : https://prove2.me/submissions/ff47443f-a616-4655-9486-ccf216a84aca

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_d3.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FracIdExistsTotPos
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveGeomFibre
import Definitions.hex_99.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetRingMorphismUniqueness
import Definitions.hex_f7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfCoprime
import Definitions.hex_9a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NsmulEqZeroOfRadical
import Theorems.hex_c9.hex_8c.Thm_GlobalTheory_KSSymm_exists_leftInverse
import Theorems.hex_07.hex_47.Thm_GlobalTheory_KSSymm_additive
import Theorems.hex_29.hex_b2.Thm_GlobalTheory_KSSymm_cupSquare
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_68.hex_fe.Thm_Formalism_HN_duality
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_87.hex_83.Thm_GlobalTheory_AbDual_IsCorrForm_adjoint
import Theorems.hex_98.hex_44.Thm_GlobalTheory_AbDual_IsDual_isPerfect
import Theorems.hex_17.hex_c1.Thm_GlobalTheory_AbDual_cls_ev
import Theorems.hex_ab.hex_aa.Thm_GlobalTheory_AbDual_evc_one_right
import Theorems.hex_0e.hex_a1.Thm_GlobalTheory_AbDual_push_push
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_3b.hex_27.Thm_GlobalTheory_AlgGroupAdic_exists_hom
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_79.hex_f6.Thm_GlobalTheory_ArcPull_IsFibreIso_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_e9.hex_fa.Thm_GlobalTheory_BirigidLift_evc_of_cls
import Theorems.hex_1d.hex_45.Thm_GlobalTheory_BirigidLift_exists_hom
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_2b.hex_1b.Thm_GlobalTheory_FrameMove_comp_pow
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_96.hex_21.Thm_GlobalTheory_KeyFam_SamePeriod_exists_hom
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_20.hex_6c.Thm_GlobalTheory_LieMultiple_isMonHom_id_pow
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_d2.hex_b2.Thm_GlobalTheory_PolPrimeTo_act_natCast
import Theorems.hex_10.hex_85.Thm_GlobalTheory_PolPrimeTo_push_id_pow
import Theorems.hex_9e.hex_a6.Thm_GlobalTheory_PrincipalDatum_act_natCast
import Theorems.hex_ba.hex_92.Thm_GlobalTheory_Published_AbelianDualCrystal_duality
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_97.hex_0c.Thm_GlobalTheory_RigidGeneric_Agr_zero
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_11.hex_b7.Thm_GlobalTheory_SS_DivSemi_isMonHom_id_pow
import Theorems.hex_ab.hex_31.Thm_GlobalTheory_SS_FrobTorsion_isMonHom_id_pow
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_77.hex_a6.Thm_GlobalTheory_ShapePull_push_id
import Theorems.hex_43.hex_1b.Thm_GlobalTheory_SharpAdjoint_push_id
import Theorems.hex_9a.hex_e2.Thm_GlobalTheory_SharpFamRel_push_id
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_StabTame_act_natCast
import Theorems.hex_9c.hex_57.Thm_GlobalTheory_SymLin_Rep_zero
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_55.hex_b5.Thm_GlobalTheory_ThetaPtDet_act_natCast
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_30.hex_34.Thm_GlobalTheory_ZH_AbelianPart_ab
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_bd.hex_90.Thm_GlobalTheory_ZhStable_act_natCast
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_25.hex_7f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_act_natCast
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f1.hex_03.Thm_ReciprocityTheory_L2DbarEstimates_Y_zero
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TensorProduct NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.AbDual GlobalTheory.AbLaw
  GlobalTheory.CechPic GlobalTheory.Published
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KSSymm
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F} {R : Type} [CommRing R] (X : Obj F 𝔠 (Sp R))
variable {X}
namespace GlobalTheory.KSSymm
theorem _root_.solution [IsTotallyReal F] (HR : AbelianDeRham) (HD : DualAbelianScheme) {c : 𝔠.elt} {m : ℕ}
    (hm0 : 0 < m) (hm : ∀ d : 𝔠.elt, ∃ t : 𝓞 F, (m : 𝓞 F) • d = t • c) {ψ : HdR X.A →ₗ[R] HdR X.A →ₗ[R] R}
    (hψ : IsCorrForm (dp0 R) (𝟙 _) X.A X.A (X.P c) ψ) {y : HdR X.A} (hy : ∀ x, ψ x y = 0) : m • y = 0 := by
  obtain ⟨B, _, Q, hB, hBg, hd, hd'⟩ := HD (Sp R) X.A X.ab
  have hBg := hBg _ X.dim
  obtain ⟨a₁, a₂⟩ := additive X c
  obtain ⟨lam, hlam, hcls⟩ := BirigidLift.exists_hom hd hd'.additive (X.isLB c) a₁ a₂
  have hker : ∀ (T : Over (Sp R)) (x : T ⟶ X.A), x ≫ lam = 1 → x ^ m = 1 := by
    intro T x hx
    have tr : Triv (ev (X.P c) (fst X.A T) (snd X.A T ≫ x)) := by
      rw [triv_ev_iff (X.isLB c), BirigidLift.evc_of_cls hd.isLB (X.isLB c) hcls, Category.assoc, hx, comp_one]
      exact evc_one_right hd.isLB hd.zero _
    have k := X.ker c T x tr (m : 𝓞 F) hm
    rwa [PolPrimeTo.act_natCast, comp_pow, Category.comp_id] at k
  obtain ⟨μ', hμ', e₁⟩ := exists_leftInverse X.ab hB X.dim hBg lam hm0 hker
  obtain ⟨⟨φ, hφ, -⟩, hperf⟩ := AbelianDualCrystal.duality HR X.ab X.dim hB hBg (hd.isPerfect hd')
  have e : LBIso (ev Q (fst X.A X.A) (snd X.A X.A ≫ lam)) (ev (X.P c) (fst X.A X.A ≫ 𝟙 X.A) (snd X.A X.A)) := by
    refine (cls_eq_iff (pull_isLB hd.isLB _) (pull_isLB (X.isLB c) _)).1 ?_
    rw [cls_ev hd.isLB, cls_ev (X.isLB c), BirigidLift.evc_of_cls hd.isLB (X.isLB c) hcls, Category.comp_id]
  have z : push (dp0 R) (𝟙 _) lam y = 0 := (injective_iff_map_eq_zero _).1 (hperf φ hφ).1.bijective_right.1 _ <|
    LinearMap.ext fun x ↦ by
      have k := IsCorrForm.adjoint (cupSquare X HR) hd.isLB (X.isLB c) hφ hψ (𝟙 X.A) lam e x y
      rw [push_id] at k
      exact k.trans (hy _)
  haveI := PolPrimeTo.isMonHom_id_pow X.A m
  have k := push_push (κ := dp0 R) (t := 𝟙 _) lam μ' _ e₁ y
  rw [z, map_zero, PolPrimeTo.push_id_pow] at k
  rw [← Nat.cast_smul_eq_nsmul R]
  exact k.symm
end GlobalTheory.KSSymm
