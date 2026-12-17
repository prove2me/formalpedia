-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTrivSpread.exists_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:37:33.297486+00:00
-- url     : https://prove2.me/submissions/bfd7152c-fa10-4ee4-b344-3fbf1a484603

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_bf.hex_01.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_MorphismsSpreadOutToFgSubalgebra
import Definitions.hex_97.hex_38.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ExistsModelAbelianLb
import Definitions.hex_f1.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ExistsFgSmoothOfRelativeDimension
import Definitions.hex_52.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeModelBaseChangeSubalgebra
import Definitions.hex_4b.hex_db.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ImportsExtra
import Definitions.hex_c7.hex_59.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_ImportsFurther
import Definitions.hex_13.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeSpreadsOut
import Definitions.hex_f6.hex_01.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_KTrivModelOfTrivLocus
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_c6.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Approx_exists_fg_smoothOfRelativeDimension
import Theorems.hex_2d.hex_91.Thm_GlobalTheory_CompanionTheory_Ar_Approx_exists_model_abelian_lb
import Theorems.hex_ad.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Approx_isAbelianScheme_of_isGrpPullback
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Approx_model_passes_to_subalgebra
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_69.hex_da.Thm_GlobalTheory_DeRham_IsPolForm_pull_comp
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTrivSpread
open GlobalTheory.CompanionTheory.Ar.Approx
namespace GlobalTheory.CompanionTheory.KTrivSpread
theorem _root_.solution (R : Type) [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) (L : LB A.left) (hL : L.IsLB) :
    ∃ (k : Type) (_ : CommRing k) (_ : IsNoetherianRing k) (_ : Algebra k R) (B : Over (Sp k)) (_ : GrpObj B)
      (φ : A.left ⟶ B.left) (M : LB B.left), IsAbelianScheme B ∧ SmoothOfRelativeDimension g B.hom ∧
        IsGrpPullback A B (spMap (algebraMap k R)) φ ∧ M.IsLB ∧ LBIso L (M.pull φ) := by
  obtain ⟨S, B, instB, φ, hS, hB, hφ, M, hM⟩ : ∃ (S : Subring R) (B : Over (Sp S)) (_ : GrpObj B)
      (φ : A.left ⟶ B.left), Algebra.FiniteType ℤ S ∧ IsAbelianScheme B ∧ IsGrpPullback A B (spMap S.subtype) φ ∧
        ∃ M : LB B.left, M.IsLB ∧ LBIso L (M.pull φ) := by
    obtain ⟨S, B, instB, φ, M, h₁, h₂, h₃, h₄, h₅⟩ := exists_model_abelian_lb R A hA L hL
    exact ⟨S, B, instB, φ, h₁, h₂, h₃, M, h₄, h₅⟩
  obtain ⟨hMB, hLM⟩ := hM
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing ℤ S
  have := hB.smooth
  have := hB.proper
  have hsnd : SmoothOfRelativeDimension g (pullback.snd B.hom (spMap (algebraMap S R))) := by
    have hp : IsPullback φ A.hom B.hom (spMap S.subtype) := hφ.1
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := g)
    have key : ∀ e : pullback B.hom (spMap S.subtype) ≅ A.left, e.hom ≫ A.hom = pullback.snd _ _ →
        SmoothOfRelativeDimension g (pullback.snd B.hom (spMap S.subtype)) := fun e he =>
      MorphismProperty.of_isPullback (IsPullback.of_horiz_isIso (fst := e.hom) (g := 𝟙 (Sp R))
        ⟨by rw [Category.comp_id, he]⟩) hg
    exact key hp.isoPullback.symm hp.isoPullback_inv_snd
  obtain ⟨R', hR'fg, hR'⟩ := exists_fg_smoothOfRelativeDimension S R B.left B.hom g inferInstance inferInstance hsnd
  obtain ⟨instB₂, φ₁, hB₂, hAB₂, hc⟩ := model_passes_to_subalgebra S R A B φ hφ R'
  have : Algebra.FiniteType S R' := (Subalgebra.fg_iff_finiteType R').1 hR'fg
  refine ⟨R', inferInstance, Algebra.FiniteType.isNoetherianRing S R', inferInstance,
    Over.mk (pullback.snd B.hom (spMap (algebraMap S R'))), instB₂, φ₁, M.pull (pullback.fst _ _),
    isAbelianScheme_of_isGrpPullback _ hB₂ hB, hR', hAB₂, pull_isLB hMB _, ?_⟩
  have hM₁ := pull_isLB hMB (pullback.fst B.hom (spMap (algebraMap S R')))
  refine (cls_eq_iff hL (pull_isLB hM₁ φ₁)).1 ?_
  rw [(cls_eq_iff hL (pull_isLB hMB φ)).2 hLM, cls_pull hMB, cls_pull hM₁, cls_pull hMB, ← pull_comp, hc]
end GlobalTheory.CompanionTheory.KTrivSpread
