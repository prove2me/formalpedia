-- Prove2me | solution 1 for GlobalTheory.Mum.Two.ActPull.exists_join_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T09:16:50.705761+00:00
-- url     : https://prove2.me/submissions/208a7a32-b8ec-4d4e-ab22-20894f9edc97

import Mathlib
import Definitions.hex_f5.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusHomOfIff
import Definitions.hex_29.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistBaseChangeAndValuationStatements
import Definitions.hex_d2.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationEndomorphismsToCompleteDvr
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_fd.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionPointActionPullbackData
import Theorems.hex_60.hex_d6.Thm_GlobalTheory_Mum_Two_ActPull_isGen_part
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_ArtinKernel_exists_glue
import Theorems.hex_4a.hex_d8.Thm_GlobalTheory_CocycleGlue_exists_glue
import Theorems.hex_8c.hex_14.Thm_GlobalTheory_CubeFrame_exists_glue
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_94.hex_41.Thm_GlobalTheory_FamRep_exists_glue
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_1e.hex_b8.Thm_GlobalTheory_GeneratorLaw_Rep_unit
import Theorems.hex_5e.hex_7c.Thm_GlobalTheory_GlueModels_exists_glue
import Theorems.hex_24.hex_aa.Thm_GlobalTheory_GroupGlue_exists_glue
import Theorems.hex_85.hex_cb.Thm_GlobalTheory_HolSecAlg_exists_glue
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_6d.hex_2b.Thm_GlobalTheory_KS_Square_exists_glue
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_2b.hex_e5.Thm_GlobalTheory_Mum_Two_IsPart_good
import Theorems.hex_0d.hex_57.Thm_GlobalTheory_Mum_Two_isPart_inl
import Theorems.hex_2c.hex_de.Thm_GlobalTheory_Mum_Two_isPart_inr
import Theorems.hex_78.hex_5c.Thm_GlobalTheory_Mum_Two_unit_ext_coprod
import Theorems.hex_e5.hex_71.Thm_GlobalTheory_PartialBundleGlue_exists_glue
import Theorems.hex_17.hex_4b.Thm_GlobalTheory_PullHermitian_exists_glue
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_RigidBundleGlue_exists_glue
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_4f.hex_bd.Thm_GlobalTheory_SS_exists_glue
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_61.hex_b0.Thm_GlobalTheory_SecSpread_exists_glue
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_cf.hex_49.Thm_GlobalTheory_SelfCube_exists_glue
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6a.hex_30.Thm_GlobalTheory_ThetaAffineGlue_exists_glue
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_45.hex_2f.Thm_GlobalTheory_ThickGlue_exists_glue
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a4.hex_30.Thm_GlobalTheory_TorusQuotientGlue_exists_glue
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_01.hex_d4.Thm_GlobalTheory_ZH_CrdIso_rr
import Theorems.hex_19.hex_9b.Thm_GlobalTheory_ZH_FrameNorm_exists_glue
import Theorems.hex_68.hex_e7.Thm_GlobalTheory_ZH_GlueTheta_exists_glue
import Theorems.hex_9b.hex_ac.Thm_GlobalTheory_ZH_PowSec_exists_glue
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_c5.hex_02.Thm_GlobalTheory_ZM_RepBC_rr
import Theorems.hex_27.hex_23.Thm_GlobalTheory_ZM_UnivProp_exists_glue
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
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT GlobalTheory.Mum GlobalTheory.Mum.Two
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.Two GlobalTheory.Mum.Two.ActPull
open GlobalTheory.ArcPull GlobalTheory.PullLinear
open GlobalTheory.PsiEvenPull (proj)
variable {X X' Y Y' : Scheme.{0}}
variable {X₁ X₂ X₁' X₂' : Scheme.{0}} {M₁ : LB X₁} {M₂ : LB X₂} {M₁' : LB X₁'} {M₂' : LB X₂'} {Φ₁ : X₁' ⟶ X₁}
  {Φ₂ : X₂' ⟶ X₂}
namespace GlobalTheory.Mum.Two.ActPull
theorem _root_.solution {w₁ : LB.Iso M₁' (M₁.pull Φ₁)} {w₂ : LB.Iso M₂' (M₂.pull Φ₂)} (h₁ : w₁.IsGen) (h₂ : w₂.IsGen) :
    ∃ w : LB.Iso (join M₁' M₂') ((join M₁ M₂).pull (coprod.map Φ₁ Φ₂)), w.IsGen ∧
      ∀ (Z : Scheme.{0}) (z : Z) J J', Good (join M₁ M₂) z J → Good (join M₁' M₂') z J' →
        (∀ ψ, om w z J J' (ψ ≫ coprod.inl) = om w₁ z (rl J) (rl J') ψ) ∧
        ∀ ψ, om w z J J' (ψ ≫ coprod.inr) = om w₂ z (rr J) (rr J') ψ := by
  have s₁ : coprod.inl ≫ coprod.map Φ₁ Φ₂ = Φ₁ ≫ coprod.inl := coprod.inl_map _ _
  have s₂ : coprod.inr ≫ coprod.map Φ₁ Φ₂ = Φ₂ ≫ coprod.inr := coprod.inr_map _ _
  have p₁ : ∀ x, coprod.map Φ₁ Φ₂ ((coprod.inl : X₁' ⟶ _) x) = (coprod.inl : X₁ ⟶ _) (Φ₁ x) :=
    fun x => congrArg (fun q : X₁' ⟶ X₁ ⨿ X₂ => q x) s₁
  have p₂ : ∀ x, coprod.map Φ₁ Φ₂ ((coprod.inr : X₂' ⟶ _) x) = (coprod.inr : X₂ ⟶ _) (Φ₂ x) :=
    fun x => congrArg (fun q : X₂' ⟶ X₁ ⨿ X₂ => q x) s₂
  choose a ha₁ ha₂ using fun i : (LB.div ((join M₁ M₂).pull (coprod.map Φ₁ Φ₂)) (join M₁' M₂')).ι =>
    exists_glue ((LB.div ((join M₁ M₂).pull (coprod.map Φ₁ Φ₂)) (join M₁' M₂')).U i)
      ((M₁.pull Φ₁).U (fun _ => (i.1 PUnit.unit).1) ⊓ M₁'.U i.2.1)
      ((M₂.pull Φ₂).U (fun _ => (i.1 PUnit.unit).2) ⊓ M₂'.U i.2.2)
      (fun x hx => ⟨mem_pull.2 ((mem_jU_inl _ _ _).1 (p₁ x ▸ mem_pull.1 hx.1)), (mem_jU_inl _ _ _).1 hx.2⟩)
      (fun x hx => ⟨mem_pull.2 ((mem_jU_inr _ _ _).1 (p₂ x ▸ mem_pull.1 hx.1)), (mem_jU_inr _ _ _).1 hx.2⟩)
      (w₁.s (fun _ => (i.1 PUnit.unit).1, i.2.1)) (w₂.s (fun _ => (i.1 PUnit.unit).2, i.2.2))
  let w : LB.Iso (join M₁' M₂') ((join M₁ M₂).pull (coprod.map Φ₁ Φ₂)) := ⟨a⟩
  have v₁ : ∀ (Z : Scheme.{0}) (ψ : Z ⟶ X₁') (z : Z) (p : (join M₁ M₂).ι) (q : (join M₁' M₂').ι),
      Φ₁ (ψ z) ∈ M₁.U p.1 → ψ z ∈ M₁'.U q.1 → gw w (ψ ≫ coprod.inl) z p q = gw w₁ ψ z p.1 q.1 :=
    fun Z ψ z p q hp hq => ha₁ (fun _ => p, q) Z ψ z
      ⟨mem_pull.2 ((p₁ (ψ z)).symm ▸ (mem_jU_inl _ _ _).2 hp), (mem_jU_inl _ _ _).2 hq⟩
  have v₂ : ∀ (Z : Scheme.{0}) (ψ : Z ⟶ X₂') (z : Z) (p : (join M₁ M₂).ι) (q : (join M₁' M₂').ι),
      Φ₂ (ψ z) ∈ M₂.U p.2 → ψ z ∈ M₂'.U q.2 → gw w (ψ ≫ coprod.inr) z p q = gw w₂ ψ z p.2 q.2 :=
    fun Z ψ z p q hp hq => ha₂ (fun _ => p, q) Z ψ z
      ⟨mem_pull.2 ((p₂ (ψ z)).symm ▸ (mem_jU_inr _ _ _).2 hp), (mem_jU_inr _ _ _).2 hq⟩
  refine ⟨w, fun i j => unit_ext_coprod
    (isGen_part (isPart_inl M₁ M₂) (isPart_inl M₁' M₂') s₁ w h₁ (fun x => v₁ _ (𝟙 _) x) i j)
    (isGen_part (isPart_inr M₁ M₂) (isPart_inr M₁' M₂') s₂ w h₂ (fun x => v₂ _ (𝟙 _) x) i j),
    fun Z z J J' hJ hJ' => ⟨fun ψ => ?_, fun ψ => ?_⟩⟩
  · have e : (ψ ≫ coprod.inl) ≫ coprod.map Φ₁ Φ₂ = (ψ ≫ Φ₁) ≫ coprod.inl := by
      rw [Category.assoc, s₁, Category.assoc]
    rw [om, e]
    exact v₁ Z ψ z _ _ ((isPart_inl M₁ M₂).good hJ (ψ ≫ Φ₁)) ((isPart_inl M₁' M₂').good hJ' ψ)
  · have e : (ψ ≫ coprod.inr) ≫ coprod.map Φ₁ Φ₂ = (ψ ≫ Φ₂) ≫ coprod.inr := by
      rw [Category.assoc, s₂, Category.assoc]
    rw [om, e]
    exact v₂ Z ψ z _ _ ((isPart_inr M₁ M₂).good hJ (ψ ≫ Φ₂)) ((isPart_inr M₁' M₂').good hJ' ψ)
end GlobalTheory.Mum.Two.ActPull
