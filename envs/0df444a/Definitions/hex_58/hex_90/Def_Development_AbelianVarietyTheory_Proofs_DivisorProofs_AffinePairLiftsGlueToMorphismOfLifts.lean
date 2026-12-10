-- Prove2me | Definitions.hex_58.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairLiftsGlueToMorphismOfLifts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePairLiftsGlueToMorphismOfLifts
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T06:10:10.232277+00:00
-- url     : https://prove2.me/theorems/58909dae-1756-5bf0-9883-f6053bcfd472
-- title:
--   Affine Pair Lifts Glue To Morphism Of Lifts
-- statement:
--   Definitions and structural lemmas for Affine Pair Lifts Glue To Morphism Of Lifts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AffinePairLiftsGlueToMorphismOfLifts.lean

import Mathlib
import Definitions.hex_58.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PrimitiveStructureSheafDegTwoVanish
import Definitions.hex_fa.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianUnobstructed_55743af30dda75ff
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_9d.hex_9e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__BijectiveCechDeRhamComparisonDegreeOne_e66aab1df6bb4c3a
import Definitions.hex_1d.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMorphismLiftSystemPresentsOfHom
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_8f.hex_e2.Thm_GlobalTheory_FlagTan_KSIso_injective
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_11.hex_64.Thm_GlobalTheory_Frames_Model_FrameRing_injective
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_d5.hex_bd.Thm_GlobalTheory_IsCoaction_injective
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_db.hex_e4.Thm_GlobalTheory_LocLift_HasForm_of_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_a3.hex_0d.Thm_GlobalTheory_MulSplit_Descends_injective
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_36.hex_4d.Thm_GlobalTheory_ToSplit_IsFrame_trans_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_92.hex_d8.Thm_GlobalTheory_UU_TorusCompat_of_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_55.Thm_GlobalTheory_ZM_SegreCoord_le_fst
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
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_e1.hex_c4.Thm_ReciprocityTheory_L2DbarEstimates_I_cov
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Obs.GluePair
open Opposite Limits GlobalTheory.LiftSys.Glue
variable {R R₀ : Type} [CommRing R] [CommRing R₀] {I : Ideal R} {π : R →+* R₀}
  {X₀ Z₀ : Scheme.{0}} {t₀ : Z₀ ⟶ Sp R₀}
abbrev fh {f₀ : Z₀ ⟶ X₀} {T₁ T₂ : Pair f₀} (a : T₁ ⟶ T₂) : (op T₂.1.1 : AffOp Z₀) ⟶ op T₁.1.1 :=
  (homOfLE (Pair.le_fst (leOfHom a))).op
abbrev cov {S' : Sys I π t₀} {Z : Scheme.{0}} {t : Z ⟶ Sp R} {k : Z₀ ⟶ Z} (P' : S'.Presents t k) (f₀ : Z₀ ⟶ X₀)
    (hc : ∀ z : Z, ∃ (T : Pair f₀) (w : Sp (S'.F.obj (op T.1.1))), P'.y (op T.1.1) w = z) : Z.OpenCover where
  I₀ := Pair f₀
  X T := Sp (S'.F.obj (op T.1.1))
  f T := P'.y (op T.1.1)
  mem₀ := by
    rw [Scheme.presieve₀_mem_precoverage_iff]
    exact ⟨fun x ↦ by obtain ⟨T, z, hz⟩ := hc x; exact ⟨T, z, hz⟩, fun T ↦ P'.isOpen _⟩
def dir {S' : Sys I π t₀} {Z : Scheme.{0}} {t : Z ⟶ Sp R} {k : Z₀ ⟶ Z} (P' : S'.Presents t k) (f₀ : Z₀ ⟶ X₀)
    (hc : ∀ z : Z, ∃ (T : Pair f₀) (w : Sp (S'.F.obj (op T.1.1))), P'.y (op T.1.1) w = z)
    (hd : ∀ (T₁ T₂ : Pair f₀) (a : Sp (S'.F.obj (op T₁.1.1))) (b : Sp (S'.F.obj (op T₂.1.1))),
      P'.y (op T₁.1.1) a = P'.y (op T₂.1.1) b → ∃ (T₃ : Pair f₀) (_ : T₃ ≤ T₁) (_ : T₃ ≤ T₂)
        (c : Sp (S'.F.obj (op T₃.1.1))), P'.y (op T₃.1.1) c = P'.y (op T₁.1.1) a) :
    (cov P' f₀ hc).LocallyDirected where
  trans {T₁ T₂} a := spMap (mp S'.F (fh a) : S'.F.obj (op T₂.1.1) →+* S'.F.obj (op T₁.1.1))
  trans_id T := by
    haveI := P'.isOpen (op T.1.1)
    rw [← cancel_mono (P'.y (op T.1.1))]
    exact (P'.nat _).trans (Category.id_comp _).symm
  trans_comp {T₁ T₂ T₃} a b := by
    haveI := P'.isOpen (op T₃.1.1)
    rw [← cancel_mono (P'.y (op T₃.1.1))]
    rw [Category.assoc]
    exact (P'.nat _).trans ((congrArg (_ ≫ ·) (P'.nat _)).trans (P'.nat _)).symm
  w {T₁ T₂} a := P'.nat _
  directed {T₁ T₂} x := by
    haveI := P'.isOpen (op T₁.1.1)
    haveI := P'.isOpen (op T₂.1.1)
    obtain ⟨T₃, h₁, h₂, c, hcT⟩ := hd T₁ T₂ (pullback.fst (P'.y (op T₁.1.1)) (P'.y (op T₂.1.1)) x)
      (pullback.snd (P'.y (op T₁.1.1)) (P'.y (op T₂.1.1)) x)
      (by rw [← Scheme.Hom.comp_apply, pullback.condition, Scheme.Hom.comp_apply])
    refine ⟨T₃, homOfLE h₁, homOfLE h₂, c, ?_⟩
    apply (pullback.fst (P'.y (op T₁.1.1)) (P'.y (op T₂.1.1)) ≫ P'.y (op T₁.1.1)).isOpenEmbedding.injective
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst_assoc]
    change (spMap _ ≫ P'.y (op T₁.1.1)) c = _
    rw [P'.nat, hcT, Scheme.Hom.comp_apply]
  property_trans {T₁ T₂} a := by
    haveI := P'.isOpen (op T₂.1.1)
    haveI : IsOpenImmersion (spMap (mp S'.F (fh a) : S'.F.obj (op T₂.1.1) →+* S'.F.obj (op T₁.1.1)) ≫
        P'.y (op T₂.1.1)) := by
      rw [P'.nat]; exact P'.isOpen _
    exact IsOpenImmersion.of_comp _ (P'.y (op T₂.1.1))
end GlobalTheory.Obs.GluePair
namespace GlobalTheory.Obs
open Opposite Limits GlobalTheory.LiftSys.Glue GlobalTheory.Obs.GluePair
end GlobalTheory.Obs


