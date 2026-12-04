-- Prove2me | Definitions.hex_1b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoOfBijectiveAffinePts
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:18.794291+00:00
-- url     : https://prove2.me/theorems/1bd84f6a-efd2-5e5b-849f-ffdba003e209
-- title:
--   Is Iso Of Bijective Affine Pts
-- statement:
--   Definitions and structural lemmas for Is Iso Of Bijective Affine Pts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIsoOfBijectiveAffinePts.lean

import Mathlib
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_29.hex_f5.Thm_GlobalTheory_CartierDual_map_injective
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_5e.hex_ce.Thm_GlobalTheory_PDivGroup_rigExtMap_id
import Theorems.hex_0a.hex_70.Thm_GlobalTheory_PDivGroup_rigExtMap_mk
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_id
attribute [local simp] GlobalTheory.PDivGroup.rigExtMap_mk
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent)
open ReciprocityTheory.ChartRestriction.G.Semi (mulN)
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory
namespace PDiv
universe u
theorem mono_of_injective_affinePts {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hinj : ∀ (R : CommRingCat.{u}) (a b : Spec R ⟶ X), a ≫ f = b ≫ f → a = b) : Mono f :=
  ⟨fun {W} a b h => W.affineOpenCover.openCover.hom_ext a b fun i =>
    hinj (W.affineOpenCover.X i) (W.affineOpenCover.f i ≫ a) (W.affineOpenCover.f i ≫ b)
      ((Category.assoc _ _ _).trans ((congrArg _ h).trans (Category.assoc _ _ _).symm))⟩
theorem isIso_of_bijective_affinePts {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ (R : CommRingCat.{u}), Function.Bijective fun a : Spec R ⟶ X => a ≫ f) : IsIso f := by
  have hm : Mono f := mono_of_injective_affinePts f fun R a b e => (h R).1 e
  let 𝒰 : Y.OpenCover := Y.affineOpenCover.openCover
  have hs : ∀ i : 𝒰.I₀, ∃ a : 𝒰.X i ⟶ X, a ≫ f = 𝒰.f i := fun i =>
    (h (Y.affineOpenCover.X i)).2 (Y.affineOpenCover.f i)
  choose g hg using hs
  have hc : ∀ i j : 𝒰.I₀, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j :=
    fun i j => (cancel_mono f).1 (by
      simp only [Category.assoc, hg]
      exact pullback.condition)
  let k : Y ⟶ X := 𝒰.glueMorphisms g hc
  have hk : k ≫ f = 𝟙 Y := 𝒰.hom_ext _ _ fun i => by
    have e := 𝒰.ι_glueMorphisms g hc i
    simp only [k, ← Category.assoc, e, hg, Category.comp_id]
  refine ⟨k, ?_, hk⟩
  exact (cancel_mono f).1 (by simp only [Category.assoc, hk, Category.comp_id, Category.id_comp])
end PDiv
end GlobalTheory
namespace GlobalTheory
namespace PDiv
variable {O : Type} [CommRing O]
theorem exists_spOver {B D : Type} [CommRing B] [Algebra O B] [CommRing D] [Algebra O D]
    (v : SpAlg O B ⟶ SpAlg O D) : ∃ ψ : D →ₐ[O] B, spOver ψ = v := by
  let ψ₀ : D →+* B := (Spec.preimage v.left).hom
  have h0 : spMap ψ₀ = v.left := (congrArg Spec.map (CommRingCat.ofHom_hom _)).trans
    (Spec.map_preimage v.left)
  have e : CommRingCat.ofHom (ψ₀.comp (algebraMap O D)) = CommRingCat.ofHom (algebraMap O B) :=
    Spec.map_injective (by
      change spMap (ψ₀.comp (algebraMap O D)) = spMap (algebraMap O B)
      rw [Cris.spMap_comp, h0]
      exact Over.w v)
  have h1 : ψ₀.comp (algebraMap O D) = algebraMap O B := congrArg CommRingCat.Hom.hom e
  exact ⟨{ ψ₀ with commutes' := RingHom.congr_fun h1 }, Over.OverMorphism.ext h0⟩
theorem spMap_preimage_toAlgebra {R : CommRingCat.{0}} (s : Spec R ⟶ Sp O) :
    @spMap O R _ _ (@algebraMap O R _ _ (Spec.preimage s).hom.toAlgebra) = s :=
  (congrArg Spec.map (CommRingCat.ofHom_hom _)).trans (Spec.map_preimage s)
end PDiv
namespace PDivGroup.TorsionTower
open PDiv ReciprocityTheory.ChartRestriction.G.Semi
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {A : Over (Sp O)} [GrpObj A]
  (t : G.TorsionTower A)
theorem y_comp_mulN (n : ℕ) : t.y n ≫ mulN A (p ^ n) = toUnit _ ≫ η[A] := by
  rw [GrpTangent.mulN_eq_pow, MonObj.comp_pow, Category.comp_id, t.y_pow]
  rfl
def toTorsion (n : ℕ) : SpAlg O (G.A n) ⟶ torsion A (p ^ n) :=
  pullback.lift (t.y n) (toUnit _) (t.y_comp_mulN n)
@[reassoc (attr := simp)] theorem toTorsion_ι (n : ℕ) : t.toTorsion n ≫ torsion.ι A (p ^ n) = t.y n :=
  pullback.lift_fst _ _ _
end PDivGroup.TorsionTower
end GlobalTheory
namespace GlobalTheory
namespace PDivGroup.TorsionTower
open PDiv ReciprocityTheory.ChartRestriction.G.Semi
variable {p : ℕ} {O : Type} [CommRing O] {G : PDivGroup p O} {A : Over (Sp O)} [GrpObj A]
  (t : G.TorsionTower A)
theorem toTorsion_left_injective (n : ℕ) (R : CommRingCat.{0}) :
    Function.Injective fun a : Spec R ⟶ (SpAlg O (G.A n)).left => a ≫ (t.toTorsion n).left := by
  intro a b e
  change a ≫ (t.toTorsion n).left = b ≫ (t.toTorsion n).left at e
  let s := a ≫ (SpAlg O (G.A n)).hom
  have hb : b ≫ (SpAlg O (G.A n)).hom = s := by
    simp only [s, ← Over.w (t.toTorsion n), ← Category.assoc, e]
  let _ : Algebra O R := (Spec.preimage s).hom.toAlgebra
  have hs : spMap (algebraMap O R) = s := spMap_preimage_toAlgebra s
  let a' : SpAlg O R ⟶ SpAlg O (G.A n) := Over.homMk a hs.symm
  let b' : SpAlg O R ⟶ SpAlg O (G.A n) := Over.homMk b (hb.trans hs.symm)
  obtain ⟨φ, hφ⟩ := exists_spOver a'
  obtain ⟨ψ, hψ⟩ := exists_spOver b'
  have hy : a' ≫ t.y n = b' ≫ t.y n := by
    rw [← t.toTorsion_ι, ← Category.assoc, ← Category.assoc]
    congr 1
    exact Over.OverMorphism.ext e
  rw [← hφ, ← hψ] at hy
  have := t.inj n R φ ψ hy
  subst this
  exact (congrArg Over.Hom.left hφ).symm.trans (congrArg Over.Hom.left hψ)
theorem toTorsion_left_surjective (n : ℕ) (R : CommRingCat.{0}) :
    Function.Surjective fun a : Spec R ⟶ (SpAlg O (G.A n)).left => a ≫ (t.toTorsion n).left := by
  intro w
  let s := w ≫ (torsion A (p ^ n)).hom
  let _ : Algebra O R := (Spec.preimage s).hom.toAlgebra
  have hs : spMap (algebraMap O R) = s := spMap_preimage_toAlgebra s
  let z : SpAlg O R ⟶ torsion A (p ^ n) := Over.homMk w hs.symm
  have hx : (z ≫ torsion.ι A (p ^ n)) ^ p ^ n = 1 := by
    have hc : torsion.ι A (p ^ n) ≫ mulN A (p ^ n) = toUnit _ ≫ η[A] :=
      pullback.condition.trans (congrArg (· ≫ η[A]) (toUnit_unique _ _))
    rw [← Category.comp_id (z ≫ torsion.ι A (p ^ n)), ← MonObj.comp_pow,
      ← GrpTangent.mulN_eq_pow, Category.assoc, hc, ← Category.assoc]
    exact (congrArg (· ≫ η[A]) (toUnit_unique _ _)).trans rfl
  obtain ⟨φ, hφ⟩ := t.surj n R _ hx
  have e : spOver φ ≫ t.toTorsion n = z := by
    refine pullback.hom_ext ?_ (toUnit_unique _ _)
    change spOver φ ≫ t.toTorsion n ≫ torsion.ι A (p ^ n) = z ≫ torsion.ι A (p ^ n)
    rw [toTorsion_ι, hφ]
  exact ⟨(spOver φ).left, congrArg Over.Hom.left e⟩
instance isIso_toTorsion (n : ℕ) : IsIso (t.toTorsion n) := by
  have : IsIso ((Over.forget _).map (t.toTorsion n)) :=
    isIso_of_bijective_affinePts _ fun R =>
      ⟨t.toTorsion_left_injective n R, t.toTorsion_left_surjective n R⟩
  exact isIso_of_reflects_iso _ (Over.forget _)
def torsionIso (n : ℕ) : SpAlg O (G.A n) ≅ torsion A (p ^ n) :=
  haveI := t.isIso_toTorsion n
  asIso (t.toTorsion n)
end PDivGroup.TorsionTower
end GlobalTheory


