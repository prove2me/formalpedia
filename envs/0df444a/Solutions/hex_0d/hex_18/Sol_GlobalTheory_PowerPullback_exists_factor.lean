-- Prove2me | solution 1 for GlobalTheory.PowerPullback.exists_factor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:43:11.415016+00:00
-- url     : https://prove2.me/submissions/9b6e78ee-4de8-4d4e-af7f-42de71730e6a

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Theorems.hex_9a.hex_f1.Thm_GlobalTheory_PowerPullback_isPullback_of
import Theorems.hex_a8.hex_2c.Thm_GlobalTheory_PowerPullback_pow_ext
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.PowerPullback
section
variable {S : Scheme.{0}} {A C : Over S} {I : Type} {pr : I → (A ⟶ C)}
  (hU : ∀ (T : Over S) (y : I → (T ⟶ C)), ∃! x : T ⟶ A, ∀ u, x ≫ pr u = y u)
include hU
end
private theorem exists_monoidHom_points_of_isGrpPullback {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G] {f : S' ⟶ S}
    {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G f φ) (T : Over S') :
    ∃ M : (T ⟶ G') →* (Over.mk (T.hom ≫ f) ⟶ G), ∀ x, (M x).left = x.left ≫ φ := by
  refine ⟨MonoidHom.mk' (fun x => (Over.homMk (x.left ≫ φ)
    (by rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w]; rfl) : Over.mk (T.hom ≫ f) ⟶ G))
    (fun x y => ?_), fun x => rfl⟩
  apply Over.OverMorphism.ext
  exact (hφ.2 T x y _ _ rfl rfl).symm
end GlobalTheory.PowerPullback
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerPullback
namespace GlobalTheory.PowerPullback
theorem _root_.solution {S S' : Scheme.{0}} {A C : Over S} {A' C' : Over S'} [GrpObj A] [GrpObj C] [GrpObj A'] [GrpObj C']
    {I : Type} [DecidableEq I] (z : I) {pr : I → (A ⟶ C)} {pr' : I → (A' ⟶ C')} [∀ u, IsMonHom (pr u)]
    [∀ u, IsMonHom (pr' u)] (hU : ∀ (T : Over S) (y : I → (T ⟶ C)), ∃! x : T ⟶ A, ∀ u, x ≫ pr u = y u)
    (hU' : ∀ (T : Over S') (y : I → (T ⟶ C')), ∃! x : T ⟶ A', ∀ u, x ≫ pr' u = y u) {f : S' ⟶ S}
    {φ : A'.left ⟶ A.left} (hφ : IsGrpPullback A' A f φ) (p : I → (A ⟶ A)) (p' : I → (A' ⟶ A'))
    (hp : ∀ u, p u ≫ pr z = pr u) (hp' : ∀ u w, p' u ≫ pr' w = if w = z then pr' u else 1)
    (hc : ∀ u, (p' u).left ≫ φ = φ ≫ (p u).left) :
    ∃ ψ : C'.left ⟶ C.left, IsGrpPullback C' C f ψ ∧ ∀ u, (pr' u).left ≫ ψ = φ ≫ (pr u).left := by
  obtain ⟨iz, hι, -⟩ := hU' C' (fun w => if w = z then 𝟙 C' else 1)
  have hιz : iz ≫ pr' z = 𝟙 C' := by rw [hι, if_pos rfl]
  have hp'ι : ∀ u, pr' u ≫ iz = p' u := fun u => by
    obtain ⟨_, -, huniq⟩ := hU' A' (fun w => if w = z then pr' u else 1)
    rw [huniq (pr' u ≫ iz) (fun w => ?_), huniq (p' u) (hp' u)]
    rw [Category.assoc, hι]
    split_ifs
    · exact Category.comp_id _
    · exact MonObj.comp_one _
  have hψ : ∀ u, (pr' u).left ≫ (iz.left ≫ φ ≫ (pr z).left) = φ ≫ (pr u).left := fun u => by
    rw [← Category.assoc, ← Over.comp_left, hp'ι, ← Category.assoc, hc, Category.assoc, ← Over.comp_left, hp]
  have hψw : (iz.left ≫ φ ≫ (pr z).left) ≫ C.hom = C'.hom ≫ f := by
    simp only [Category.assoc, Over.w, hφ.1.w, Over.w_assoc]
  have hιw : ∀ w {X : Scheme.{0}} (g : C'.left ⟶ X),
      iz.left ≫ (pr' w).left ≫ g = (if w = z then 𝟙 C'.left else (1 : C' ⟶ C').left) ≫ g := by
    intro w X g
    rw [← Category.assoc, ← Over.comp_left, hι w]
    split_ifs <;> rfl
  refine ⟨iz.left ≫ φ ≫ (pr z).left, ⟨isPullback_of hψw (fun T a b hab => ?_) (fun T l l' h1 h2 => ?_), ?_⟩, hψ⟩
  · obtain ⟨aA, haA, -⟩ := hU (Over.mk (b ≫ f))
      (fun w => if w = z then (Over.homMk a hab : Over.mk (b ≫ f) ⟶ C) else 1)
    refine ⟨hφ.1.lift aA.left b (by rw [Over.w]; rfl) ≫ (pr' z).left, ?_, ?_⟩
    · rw [Category.assoc, hψ z, ← Category.assoc, IsPullback.lift_fst, ← Over.comp_left, haA, if_pos rfl]
      rfl
    · rw [Category.assoc, Over.w (pr' z), IsPullback.lift_snd]
  · have hone : l ≫ (1 : C' ⟶ C').left = l' ≫ (1 : C' ⟶ C').left := by
      have e : (1 : C' ⟶ C').left = C'.hom ≫ (η[C'] : 𝟙_ (Over S') ⟶ C').left := rfl
      rw [e, ← Category.assoc, h2, Category.assoc]
    have key : l ≫ iz.left = l' ≫ iz.left := by
      apply hφ.1.hom_ext
      · refine pow_ext hU _ _ ?_ (fun w => ?_)
        · simp only [Category.assoc, hφ.1.w, Over.w_assoc]
          simp only [← Category.assoc, h2]
        · simp only [Category.assoc, ← hψ w]
          simp only [hιw]
          split_ifs
          · simpa using h1
          · rw [← Category.assoc, hone, Category.assoc]
      · simp only [Category.assoc, Over.w]
        exact h2
    calc l = l ≫ iz.left ≫ (pr' z).left := by rw [← Over.comp_left, hιz, Over.id_left, Category.comp_id]
      _ = l' ≫ iz.left ≫ (pr' z).left := by rw [← Category.assoc, key, Category.assoc]
      _ = l' := by rw [← Over.comp_left, hιz, Over.id_left, Category.comp_id]
  · intro T x y x₀ y₀ hx hy
    obtain ⟨Mh, hMh⟩ := exists_monoidHom_points_of_isGrpPullback hφ T
    have hιmul : (x * y) ≫ iz = (x ≫ iz) * (y ≫ iz) := by
      obtain ⟨_, -, huniq⟩ := hU' T (fun w => (x ≫ iz * y ≫ iz) ≫ pr' w)
      rw [huniq ((x * y) ≫ iz) (fun w => ?_), huniq _ (fun w => rfl)]
      rw [MonObj.mul_comp (x ≫ iz) (y ≫ iz) (pr' w)]
      simp only [Category.assoc, hι]
      split_ifs
      · simp only [Category.comp_id]
      · simp only [MonObj.comp_one, _root_.mul_one]
    have hx₀ : Mh (x ≫ iz) ≫ pr z = x₀ := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, hMh, hx, Category.assoc]
    have hy₀ : Mh (y ≫ iz) ≫ pr z = y₀ := by
      apply Over.OverMorphism.ext
      simp only [Over.comp_left, hMh, hy, Category.assoc]
    subst hx₀ hy₀
    rw [← MonObj.mul_comp, ← map_mul, ← hιmul, Over.comp_left, hMh, Over.comp_left]
    simp only [Category.assoc]
end GlobalTheory.PowerPullback
