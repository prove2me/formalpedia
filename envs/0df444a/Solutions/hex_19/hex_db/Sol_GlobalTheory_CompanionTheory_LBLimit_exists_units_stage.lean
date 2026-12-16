-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LBLimit.exists_units_stage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T22:05:02.966483+00:00
-- url     : https://prove2.me/submissions/357cd828-2cb5-4df9-bc3b-98e969aab346

import Mathlib
import Definitions.hex_e4.hex_9a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_CubeTheorem_LBSpreads
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TranslateTrivialEqOneOfFiniteTypePoints
import Definitions.hex_90.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LbSpreads
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_87.hex_23.Thm_GlobalTheory_AmpModel_exists_unit
import Theorems.hex_46.hex_bb.Thm_GlobalTheory_AssocDescent_exists_unit
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_35.hex_28.Thm_GlobalTheory_CoordSep_IsThetaFam_exists_unit
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_40.hex_07.Thm_GlobalTheory_ExtendLineBundle_exists_unit
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_35.hex_64.Thm_GlobalTheory_FourthSide_exists_unit
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_FrameCmp_GeoCmp_exists_unit
import Theorems.hex_e9.hex_07.Thm_GlobalTheory_FrameCmp_TraitCmp_exists_unit
import Theorems.hex_3d.hex_92.Thm_GlobalTheory_GenLimit_exists_forall_of_cofiltered
import Theorems.hex_d4.hex_47.Thm_GlobalTheory_GenLimit_exists_unit
import Theorems.hex_f9.hex_8c.Thm_GlobalTheory_GeneratorLaw_Rep_exists_unit
import Theorems.hex_a7.hex_aa.Thm_GlobalTheory_KeyOnPol_exists_unit
import Theorems.hex_64.hex_24.Thm_GlobalTheory_LevelComparison_exists_unit
import Theorems.hex_79.hex_5b.Thm_GlobalTheory_MapToProj_exists_unit
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_e5.hex_40.Thm_GlobalTheory_SS_LiftTorus_exists_unit
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_3f.hex_d5.Thm_GlobalTheory_SS_StalkDer_gm_res
import Theorems.hex_a1.hex_9c.Thm_GlobalTheory_SecLift_exists_unit
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_4b.hex_39.Thm_GlobalTheory_Specialise_HasCoords_exists_unit
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_be.hex_10.Thm_GlobalTheory_UT_PrimPull_exists_unit
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_ZH_CrdIso_exists_unit
import Theorems.hex_ab.hex_b6.Thm_GlobalTheory_ZH_PowSec_exists_unit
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
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res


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
theorem _root_.solution [∀ i, QuasiSeparatedSpace (D.obj i)] {j : I} {A : Type} [Finite A]
    (U : A → (D.obj j).Opens) (hU : ∀ p, IsCompact (U p : Set (D.obj j)))
    (s : ∀ p, Γ(c.pt, c.π.app j ⁻¹ᵁ U p)ˣ) :
    ∃ (n : I) (f : n ⟶ j) (t : ∀ p, Γ(D.obj n, D.map f ⁻¹ᵁ U p)ˣ),
      ∀ p z, c.π.app j z ∈ U p → gm (c.π.app n) z _ (t p) = gm (𝟙 c.pt) z _ (s p) := by
  have hmono : ∀ (p : A) (n n' : I) (g : n' ⟶ n) (f : n ⟶ j),
      (∃ t : Γ(D.obj n, D.map f ⁻¹ᵁ U p)ˣ, ∀ z, c.π.app j z ∈ U p →
        gm (c.π.app n) z _ t = gm (𝟙 c.pt) z _ (s p)) →
      (∃ t : Γ(D.obj n', D.map (g ≫ f) ⁻¹ᵁ U p)ˣ, ∀ z, c.π.app j z ∈ U p →
        gm (c.π.app n') z _ t = gm (𝟙 c.pt) z _ (s p)) := by
    rintro p n n' g f ⟨t, ht⟩
    have hle : D.map (g ≫ f) ⁻¹ᵁ U p ≤ D.map g ⁻¹ᵁ (D.map f ⁻¹ᵁ U p) := by
      rw [Functor.map_comp]
      exact le_rfl
    refine ⟨res hle (pullU (D.map g) _ t), fun z hz => ?_⟩
    have e1 : D.map (g ≫ f) (c.π.app n' z) = c.π.app j z := by
      rw [← Scheme.Hom.comp_apply, c.w]
    have e2 : D.map f (D.map g (c.π.app n' z)) = c.π.app j z := by
      rw [← Scheme.Hom.comp_apply (c.π.app n') (D.map g), c.w g, ← Scheme.Hom.comp_apply, c.w f]
    have hz' : c.π.app n' z ∈ D.map (g ≫ f) ⁻¹ᵁ U p := by
      show D.map (g ≫ f) (c.π.app n' z) ∈ U p
      rw [e1]
      exact hz
    have hz'' : D.map g (c.π.app n' z) ∈ D.map f ⁻¹ᵁ U p := by
      show D.map f (D.map g (c.π.app n' z)) ∈ U p
      rw [e2]
      exact hz
    rw [gm_res _ _ hle hz', gm_pull _ _ _ _ hz'', c.w g]
    exact ht z hz
  have hexist : ∀ p : A, ∃ (n : I) (f : n ⟶ j) (t : Γ(D.obj n, D.map f ⁻¹ᵁ U p)ˣ),
      ∀ z, c.π.app j z ∈ U p → gm (c.π.app n) z _ t = gm (𝟙 c.pt) z _ (s p) := fun p =>
    exists_unit D c hc (U p) (hU p) (s p)
  obtain ⟨n, f, hnf⟩ := exists_forall_of_cofiltered (i := j) (J := A)
    (fun p n (f : n ⟶ j) => ∃ t : Γ(D.obj n, D.map f ⁻¹ᵁ U p)ˣ, ∀ z, c.π.app j z ∈ U p →
        gm (c.π.app n) z _ t = gm (𝟙 c.pt) z _ (s p))
    (fun p n n' g f h => hmono p n n' g f h) hexist
  choose t ht using hnf
  exact ⟨n, f, t, ht⟩
end GlobalTheory.CompanionTheory.LBLimit
