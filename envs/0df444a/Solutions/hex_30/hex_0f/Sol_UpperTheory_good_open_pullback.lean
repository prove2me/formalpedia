-- Prove2me | solution 1 for UpperTheory.good_open_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:54:09.944125+00:00
-- url     : https://prove2.me/submissions/4e0c8081-b6cf-499f-85d3-eb30933eb3fa

import Mathlib
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_de.hex_41.Def_Development_AutomorphicArithmetic_DivisorFrames_GoodOpenPullback
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_e1.hex_37.Thm_GlobalTheory_CurveRootGeometry_IsActPull_comp
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
private theorem key {S S' : Scheme.{0}} {f : S' ⟶ S} {G : Over S} [GrpObj G] {G' : Over S'} [GrpObj G']
    {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G f φ) {X : Type} [AddCommGroup X] {u : splitTorus S X ⟶ G}
    {u' : splitTorus S' X ⟶ G'} (h : TorusCompat f φ u' u) (Z : Over S') (t : Z ⟶ splitTorus S' X) (g : Z ⟶ G') :
    ∃ (t₀ : Over.mk (Z.hom ≫ f) ⟶ splitTorus S X) (g₀ : Over.mk (Z.hom ≫ f) ⟶ G),
      (∀ χ, t₀.left.appTop.hom (charUnit S X χ).val = t.left.appTop.hom (charUnit S' X χ).val) ∧
      g₀.left = g.left ≫ φ ∧ ((t₀ ≫ u) * g₀).left = ((t ≫ u') * g).left ≫ φ := by
  obtain ⟨τ, hτ, hχ, e⟩ := h
  let t₀ : Over.mk (Z.hom ≫ f) ⟶ splitTorus S X := Over.homMk (t.left ≫ τ) (by
    rw [Category.assoc, hτ, ← Category.assoc, Over.w]; rfl)
  let g₀ : Over.mk (Z.hom ≫ f) ⟶ G := Over.homMk (g.left ≫ φ) (by
    rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w]; rfl)
  refine ⟨t₀, g₀, fun χ => ?_, rfl, ?_⟩
  · show (t.left ≫ τ).appTop.hom _ = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.hom_comp, RingHom.comp_apply, hχ]
  · refine hφ.2 Z (t ≫ u') g _ _ ?_ rfl
    rw [Over.comp_left, Over.comp_left, Category.assoc, ← e, ← Category.assoc]; rfl
private theorem appLE_comp_exists {Z Y Y' : Scheme.{0}} (a : Z ⟶ Y') (φ : Y' ⟶ Y) (b : Z ⟶ Y) (e : b = a ≫ φ)
    (V : Y.Opens) (h : ⊤ ≤ a ⁻¹ᵁ φ ⁻¹ᵁ V) (s : Γ(Y, V)) :
    ∃ h' : ⊤ ≤ b ⁻¹ᵁ V, (b.appLE V ⊤ h').hom s = (a.appLE (φ ⁻¹ᵁ V) ⊤ h).hom ((φ.app V).hom s) := by
  subst e
  refine ⟨h, ?_⟩
  exact congrArg (fun q => q.hom s) (Scheme.Hom.comp_appLE a φ V ⊤ h)
end

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.NeronCurve GlobalTheory.SS GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TorusPart
namespace UpperTheory
theorem _root_.solution :
    ∀ (S S' : Scheme.{0}) (f : S' ⟶ S), IsAffineHom f → ∀ (G : Over S) [GrpObj G] (G' : Over S') [GrpObj G']
        (φ : G'.left ⟶ G.left), IsGrpPullback G' G f φ → ∀ (X : Type) [AddCommGroup X] (u : splitTorus S X ⟶ G)
        (u' : splitTorus S' X ⟶ G'), TorusCompat f φ u' u → ∀ V : G.left.Opens, GoodOpen u V → GoodOpen u' (φ ⁻¹ᵁ V) := by
  intro S S' f hf G _ G' _ φ hφ X _ u u' h V ⟨hV, hst, w, hw⟩
  have haff : IsAffineHom φ := MorphismProperty.of_isPullback hφ.1.flip hf
  refine ⟨hV.preimage φ, ?_, (Units.map (φ.app V).hom.toMonoidHom).comp w, fun χ Z t g h₁ h₂ => ?_⟩
  · obtain ⟨t₀, g₀, -, e₁, e₂⟩ := key hφ h _ (fst (splitTorus S' X) G') (snd (splitTorus S' X) G')
    intro x hx
    have h1 : g₀.left x ∈ V := by rw [e₁]; exact hx
    have h2 : (lift t₀ g₀).left x ∈ (snd (splitTorus S X) G).left ⁻¹ᵁ V := by
      show (lift t₀ g₀ ≫ snd _ _).left x ∈ V
      rwa [lift_snd]
    have h3 : (lift t₀ g₀ ≫ ((fst (splitTorus S X) G ≫ u) * snd (splitTorus S X) G)).left x ∈ V := hst h2
    rw [MonObj.comp_mul, lift_fst_assoc, lift_snd, e₂] at h3
    exact h3
  · obtain ⟨t₀, g₀, e₀, e₁, e₂⟩ := key hφ h Z t g
    obtain ⟨k₁, r₁⟩ := appLE_comp_exists _ φ _ e₂ V h₁ (w (Multiplicative.ofAdd χ)).val
    obtain ⟨k₂, r₂⟩ := appLE_comp_exists _ φ _ e₁ V h₂ (w (Multiplicative.ofAdd χ)).val
    have := hw χ _ t₀ g₀ k₁ k₂
    rw [r₁, r₂, e₀] at this
    exact this
end UpperTheory
