-- Prove2me | solution 1 for GlobalTheory.Mean4O.Cover.pn_pow_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:36:34.634093+00:00
-- url     : https://prove2.me/submissions/f03c7858-2faa-4a69-a429-658982a00b42

import Mathlib
import Definitions.hex_0b.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualRef
import Definitions.hex_e6.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumLifts
import Definitions.hex_6b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValAtSpMapComp
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_84.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjPointNormPowEq
import Theorems.hex_97.hex_3f.Thm_GlobalTheory_Mean4O_norm_ratVal_of_conj
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_d0.hex_ef.Thm_GlobalTheory_CxPts_mem_ptsIn
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_87.hex_fc.Thm_GlobalTheory_LocDerExt_cover
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_Mean4O_ArMod_finrank_pos
import Theorems.hex_40.hex_d8.Thm_GlobalTheory_Mean4O_CoverHt_card_lifts
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_69.hex_85.Thm_GlobalTheory_TrueGeo_ExtConj_conj
import Theorems.hex_02.hex_08.Thm_GlobalTheory_TrueGeo_HtIndep_below_spMap_comp
import Theorems.hex_65.hex_46.Thm_GlobalTheory_UT_SmallPoint_Ev_mul_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_59.hex_51.Thm_GlobalTheory_ZH_GlobalGen_IsSec_mul_pow
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_97.hex_da.Thm_GlobalTheory_ZV_CoordEmbed_cover
import Theorems.hex_b5.hex_ec.Thm_GlobalTheory_ZV_SegreSquare_cover
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_residueFieldMap_finite_of_locallyQuasiFinite
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_21.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_cover
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_ac.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_BabaiCovering_cover
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ArInt GlobalTheory.Mean4 GlobalTheory.Mean4O
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mean4O
namespace GlobalTheory.Mean4O
namespace Cover
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (V : Cover Y) (A : Adl C Y) (L : HermLB V.p) (k : ℕ), V.Induces A L k → ∀ (σ σ' : F →+* ℂ) (y : Pts Y σ) (y' : Pts Y σ'), y'.1 = spMap (starRingEnd ℂ) ≫ y.1 → C.pn Y σ' A.D (A.m σ') (C.cx Y σ' (genAt A.D (under y'))) y' ^ k = C.pn Y σ A.D (A.m σ) (C.cx Y σ (genAt A.D (under y))) y ^ k := by
  intro F _ _ C Y V A L k hI σ σ' y y' hy
  obtain ⟨r, -, -, hc, -⟩ := hI
  have hσ : σ' = (starRingEnd ℂ).comp σ := CxPts.eq_conj_of_conj hy

  obtain ⟨w, hw⟩ := V.π.surjective (under y)
  have hpos : 0 < V.π.residueDegree w := by
    let := (V.π.residueFieldMap w).hom.toAlgebra
    have : Module.Finite (Y.X.residueField (V.π w)) (V.G.residueField w) :=
      residueFieldMap_finite_of_locallyQuasiFinite V.π _
    exact Module.finrank_pos
  have hcard := CoverHt.card_lifts V.π w y.1 hw.symm
  obtain ⟨⟨z₀, -, hz₀⟩⟩ := (Nat.card_pos_iff.1 (hcard ▸ hpos)).1
  let z : CxPts (V.π ≫ Y.str) σ := ⟨z₀, by
    show z₀ ≫ V.π ≫ Y.str = _
    rw [← Category.assoc, hz₀]
    exact y.2⟩
  let z' : CxPts (V.π ≫ Y.str) σ' := ⟨spMap (starRingEnd ℂ) ≫ z₀, by
    show (spMap (starRingEnd ℂ) ≫ z₀) ≫ V.π ≫ Y.str = _
    rw [Category.assoc, ← Category.assoc z₀, hz₀, ← Category.assoc, ← hy]
    exact y'.2⟩
  have hgen (τ : F →+* ℂ) (t : CxPts (V.π ≫ Y.str) τ) :
      (t.1 ≫ V.j) ≫ V.p = spMap (τ.comp (algebraMap (𝓞 F) F)) := by
    rw [Category.assoc, V.pb.w, ← Category.assoc, t.2]
    exact (Spec.map_comp (CommRingCat.ofHom _) (CommRingCat.ofHom _)).symm
  let u : CxPts V.p (σ.comp (algebraMap (𝓞 F) F)) := ⟨z.1 ≫ V.j, hgen σ z⟩
  let u' : CxPts V.p (σ'.comp (algebraMap (𝓞 F) F)) := ⟨z'.1 ≫ V.j, hgen σ' z'⟩

  obtain ⟨i₀, hi₀⟩ : ∃ i₀, V.j (under z) ∈ L.B.U i₀ := by
    have : V.j (under z) ∈ (⊤ : V.X.Opens) := trivial
    rw [← L.isLB.cover] at this
    exact TopologicalSpace.Opens.mem_iSup.1 this
  have hu : under z' = under z := HtIndep.below_spMap_comp _ _
  have hi : under z ∈ (L.B.pull V.j).U (fun _ => i₀) := Set.mem_iInter.2 fun _ => hi₀
  have hi' : under z' ∈ (L.B.pull V.j).U (fun _ => i₀) := hu ▸ hi
  have e₁ := hc σ z y u (fun _ => i₀) hz₀.symm rfl hi
  have e₂ := hc σ' z' y' u' (fun _ => i₀) (by
    show y'.1 = (spMap (starRingEnd ℂ) ≫ z₀) ≫ V.π
    rw [Category.assoc, hz₀, hy]) rfl hi'
  have hyy : under y' = under y := by
    show below y'.1 = below y.1
    rw [hy]
    exact HtIndep.below_spMap_comp _ _
  have hmk : InfinitePlace.mk σ' = InfinitePlace.mk σ := by
    rw [hσ]
    exact InfinitePlace.mk_conjugate_eq σ
  have hn := norm_ratVal_of_conj (z := z) (z' := z') rfl
    (V.φ (genAt A.D (under y)) ^ k * (r (fun _ => i₀) : V.G.functionField))
  have hwt : (L.φ (σ'.comp (algebraMap (𝓞 F) F))).φ i₀ u' = (L.φ (σ.comp (algebraMap (𝓞 F) F))).φ i₀ u :=
    L.conj _ _ i₀ u u' (Category.assoc _ _ _) (CxPts.mem_ptsIn.2 hi₀)
  rw [hyy, hmk, hn] at e₂
  have e := e₂.trans (e₁.trans (by rw [hwt])).symm
  rw [mul_pow, mul_pow] at e
  rw [hyy]
  exact mul_left_cancel₀ (pow_ne_zero _ (Real.exp_pos _).ne') e
end Cover
end GlobalTheory.Mean4O
