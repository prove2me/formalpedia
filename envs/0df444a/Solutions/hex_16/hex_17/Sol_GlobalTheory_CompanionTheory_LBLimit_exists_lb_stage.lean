-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LBLimit.exists_lb_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:59.914347+00:00
-- url     : https://prove2.me/submissions/65a86317-0649-4fcd-a75c-d1f3ac425a20

import Mathlib
import Definitions.hex_e4.hex_9a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_LBSpreads
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Definitions.hex_90.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LbSpreads
import Theorems.hex_6e.hex_44.Thm_GlobalTheory_CompanionTheory_LBLimit_isLB_of_germs
import Theorems.hex_12.hex_99.Thm_GlobalTheory_CompanionTheory_LBLimit_exists_iso_pull
import Theorems.hex_fe.hex_67.Thm_GlobalTheory_CompanionTheory_LBLimit_exists_finite_cover
import Theorems.hex_19.hex_db.Thm_GlobalTheory_CompanionTheory_LBLimit_exists_units_stage
import Theorems.hex_ff.hex_38.Thm_GlobalTheory_CompanionTheory_LBLimit_exists_cocycle_stage
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_b3.hex_4e.Thm_GlobalTheory_CubicalFibreAmple_exists_finite_cover
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_3b.hex_8f.Thm_GlobalTheory_IsoValConst_exists_iso_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_d8.hex_47.Thm_GlobalTheory_LBLimit_isLB_of_germs
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_43.hex_f8.Thm_GlobalTheory_SectionsProduct_exists_finite_cover
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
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
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9c.hex_de.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_cocycle
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.SpreadingModels GlobalTheory.GenLimit
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LBLimit
variable {I : Type} [Category.{0} I] [IsCofiltered I] (D : I ⥤ Scheme.{0}) (c : Cone D)
  (hc : IsLimit c) [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)]
include hc
namespace GlobalTheory.CompanionTheory.LBLimit
theorem _root_.solution [∀ i, CompactSpace (D.obj i)] [∀ i, QuasiSeparatedSpace (D.obj i)]
    (M : LB c.pt) (hM : M.IsLB) :
    ∃ (i : I) (M₁ : LB (D.obj i)), M₁.IsLB ∧ ∃ w : LB.Iso M (M₁.pull (c.π.app i)), w.IsGen := by
  obtain ⟨j, S, _, W, a, hW, hcov, hle⟩ := exists_finite_cover D c hc M hM
  have hcomp : ∀ p : S × S, IsCompact ((W p.1 ⊓ W p.2 : (D.obj j).Opens) : Set (D.obj j)) :=
    fun p => QuasiSeparatedSpace.inter_isCompact _ _ (W p.1).isOpen (hW p.1) (W p.2).isOpen (hW p.2)
  have hle₂ : ∀ p : S × S, c.π.app j ⁻¹ᵁ (W p.1 ⊓ W p.2) ≤ M.U (a p.1) ⊓ M.U (a p.2) :=
    fun p y hy => ⟨hle _ hy.1, hle _ hy.2⟩
  obtain ⟨n, f, t, ht⟩ := exists_units_stage D c hc (fun p : S × S => W p.1 ⊓ W p.2) hcomp
    (fun p => res (hle₂ p) (M.g (a p.1) (a p.2)))
  have hπ : ∀ {n₁ n₂ : I} (g : n₂ ⟶ n₁) (z : c.pt), D.map g (c.π.app n₂ z) = c.π.app n₁ z :=
    fun g z => by rw [← Scheme.Hom.comp_apply, c.w]
  let V : S → (D.obj n).Opens := fun k => D.map f ⁻¹ᵁ W k
  have hV : ∀ k, IsCompact (V k : Set (D.obj n)) := fun k => (D.map f).isCompact_preimage (hW k)
  have lV : ∀ k l, V k ⊓ V l ≤ D.map f ⁻¹ᵁ (W k ⊓ W l) := fun k l _ h => h
  let t₁ : ∀ k l, Γ(D.obj n, V k ⊓ V l)ˣ := fun k l => res (lV k l) (t (k, l))
  have ht₁ : ∀ k l z, c.π.app n z ∈ V k → c.π.app n z ∈ V l →
      gm (c.π.app n) z _ (t₁ k l) = gm (𝟙 c.pt) z _ (M.g (a k) (a l)) := fun k l z hk hl => by
    have hz : c.π.app j z ∈ W k ⊓ W l := by
      rw [← hπ f z]; exact ⟨hk, hl⟩
    exact (gm_res _ z (lV k l) ⟨hk, hl⟩ _).trans ((ht (k, l) z hz).trans
      (gm_res (𝟙 c.pt) z (hle₂ (k, l)) (show z ∈ c.π.app j ⁻¹ᵁ (W k ⊓ W l) from hz) _))
  have hle₁ : ∀ k, c.π.app n ⁻¹ᵁ V k ≤ M.U (a k) := fun k => by
    have : c.π.app n ⁻¹ᵁ V k = c.π.app j ⁻¹ᵁ W k := by
      show c.π.app n ⁻¹ᵁ (D.map f ⁻¹ᵁ W k) = _
      rw [← Scheme.Hom.comp_preimage, c.w]
    rw [this]; exact hle k
  obtain ⟨n', g, hg⟩ := exists_cocycle_stage D c hc V hV t₁ (fun k l m z h₁ h₂ h₃ => by
    rw [ht₁ k l z h₁ h₂, ht₁ l m z h₂ h₃, ht₁ k m z h₁ h₃]
    exact gm_cocycle hM (𝟙 c.pt) z (hle₁ k h₁) (hle₁ l h₂) (hle₁ m h₃))
  let V₁ : S → (D.obj n').Opens := fun k => D.map g ⁻¹ᵁ V k
  have lV₁ : ∀ k l, V₁ k ⊓ V₁ l ≤ D.map g ⁻¹ᵁ (V k ⊓ V l) := fun k l _ h => h
  let t₂ : ∀ k l, Γ(D.obj n', V₁ k ⊓ V₁ l)ˣ := fun k l => res (lV₁ k l) (pullU (D.map g) _ (t₁ k l))
  have ht₂ : ∀ {Z : Scheme.{0}} (r : Z ⟶ D.obj n') (k l) (z : Z), r z ∈ V₁ k → r z ∈ V₁ l →
      gm r z _ (t₂ k l) = gm (r ≫ D.map g) z _ (t₁ k l) := fun r k l z hk hl =>
    (gm_res r z (lV₁ k l) ⟨hk, hl⟩ _).trans (gm_pull r (D.map g) z _ (lV₁ k l ⟨hk, hl⟩) _)
  refine ⟨n', ⟨S, V₁, t₂⟩, isLB_of_germs V₁ t₂ (fun y => ?_) (fun k l m y h₁ h₂ h₃ => ?_), ?_⟩
  · obtain ⟨k, hk⟩ := hcov (D.map (g ≫ f) y)
    refine ⟨k, ?_⟩
    show D.map f (D.map g y) ∈ W k
    rw [← Scheme.Hom.comp_apply, ← D.map_comp]
    exact hk
  · rw [ht₂ _ k l y h₁ h₂, ht₂ _ l m y h₂ h₃, ht₂ _ k m y h₁ h₃, Category.id_comp]
    exact hg k l m y h₁ h₂ h₃
  · refine exists_iso_pull (c.π.app n') M hM ⟨S, V₁, t₂⟩ a (fun k y hy => ?_)
      (fun k l y hk hl => ?_)
    · refine hle₁ k ?_
      show c.π.app n y ∈ V k
      rw [← hπ g y]
      exact hy
    · have hk' : c.π.app n y ∈ V k := by rw [← hπ g y]; exact hk
      have hl' : c.π.app n y ∈ V l := by rw [← hπ g y]; exact hl
      refine (ht₂ _ k l y hk hl).trans ?_
      rw [c.w g]
      exact ht₁ k l y hk' hl'
end GlobalTheory.CompanionTheory.LBLimit
