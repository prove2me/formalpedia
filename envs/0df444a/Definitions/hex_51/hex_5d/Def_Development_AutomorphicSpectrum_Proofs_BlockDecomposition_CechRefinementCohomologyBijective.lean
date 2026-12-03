-- Prove2me | Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:22:30.397386+00:00
-- url     : https://prove2.me/theorems/515dbe99-f0c5-542f-b8f6-f45841312ea9
-- title:
--   Cech Refinement Cohomology Bijective
-- statement:
--   Definitions and structural lemmas for Cech Refinement Cohomology Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
namespace GlobalTheory.CompanionTheory.NlZar
section Gen
universe w v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
structure RAct (A : C ⥤ CommAlgCat.{0} R) (F : C ⥤ ModuleCat.{w} R) where
  ρ : ∀ T : C, A.obj T →+* Module.End R (F.obj T)
  nat : ∀ {T T' : C} (φ : T ⟶ T') (c : A.obj T) (x : F.obj T),
    (F.map φ).hom (ρ T c x) = ρ T' ((A.map φ).hom c) ((F.map φ).hom x)
def RAct.locMod {A : C ⥤ CommAlgCat.{0} R} {F : C ⥤ ModuleCat.{w} R} (P : RAct A F) (T' : C) {m : ℕ}
    (f : Fin m → A.obj T') (hf : Ideal.span (Set.range f) = ⊤) (Lc : Finset (Fin m) → C) (lam : ∀ S, T' ⟶ Lc S)
    (hu : ∀ S, ∀ k ∈ S, IsUnit ((A.map (lam S)).hom (f k)))
    (hs : ∀ S (y : F.obj (Lc S)), ∃ (n : ℕ) (x : F.obj T'),
      P.ρ _ ((A.map (lam S)).hom ((∏ k ∈ S, f k) ^ n)) y = (F.map (lam S)).hom x)
    (hk : ∀ S (x : F.obj T'), (F.map (lam S)).hom x = 0 → ∃ n : ℕ, P.ρ T' ((∏ k ∈ S, f k) ^ n) x = 0) :
    CrystallineSemistableComparison.B.LocMod F T' Lc lam where
  Λ := A.obj T'
  ring := inferInstance
  f := f
  span := hf
  ρ₀ := P.ρ T'
  ρ S := (P.ρ (Lc S)).comp (A.map (lam S)).hom.toRingHom
  lam_ρ S a x := P.nat _ a x
  tr_ρ S S' t ht a x := by
    have e : (A.map t).hom ((A.map (lam S)).hom a) = (A.map (lam S')).hom a := by
      rw [← ht, A.map_comp]; rfl
    exact (P.nat t _ x).trans (congrArg (fun c => P.ρ _ c ((F.map t).hom x)) e)
  unit S k hk' := by
    obtain ⟨u, hu'⟩ := hu S k hk'
    have h1 : ∀ y, P.ρ (Lc S) (↑u : A.obj (Lc S)) (P.ρ (Lc S) (↑u⁻¹ : A.obj (Lc S)) y) = y := fun y => by
      rw [← Module.End.mul_apply, ← map_mul, Units.mul_inv, map_one, Module.End.one_apply]
    have h2 : ∀ y, P.ρ (Lc S) (↑u⁻¹ : A.obj (Lc S)) (P.ρ (Lc S) (↑u : A.obj (Lc S)) y) = y := fun y => by
      rw [← Module.End.mul_apply, ← map_mul, Units.inv_mul, map_one, Module.End.one_apply]
    change Function.Bijective (P.ρ _ ((A.map (lam S)).hom (f k)))
    rw [← hu']
    exact ⟨Function.LeftInverse.injective h2, Function.RightInverse.surjective h1⟩
  surj := hs
  ker := hk
variable {A : C ⥤ CommAlgCat.{0} R}
def mulSq (a b : IdF A) (T : C) (c : A.obj T) : sqM a b T →ₗ[R] sqM a b T where
  toFun x := ⟨Ideal.Quotient.mk _ c * x.1, Ideal.mul_mem_left _ _ x.2⟩
  map_add' x y := Subtype.ext (mul_add _ _ _)
  map_smul' r x := Subtype.ext (mul_smul_comm r _ _)
def sqAct (a b : IdF A) : RAct A (sq a b) where
  ρ T :=
    { toFun := mulSq a b T
      map_one' := LinearMap.ext fun x => Subtype.ext (by
        change Ideal.Quotient.mk _ 1 * x.1 = x.1
        rw [map_one, one_mul])
      map_mul' := fun c c' => LinearMap.ext fun x => Subtype.ext (by
        change Ideal.Quotient.mk _ (c * c') * x.1 = Ideal.Quotient.mk _ c * (Ideal.Quotient.mk _ c' * x.1)
        rw [map_mul, mul_assoc])
      map_zero' := LinearMap.ext fun x => Subtype.ext (by
        change Ideal.Quotient.mk _ 0 * x.1 = 0
        rw [map_zero, zero_mul])
      map_add' := fun c c' => LinearMap.ext fun x => Subtype.ext (by
        change Ideal.Quotient.mk _ (c + c') * x.1 = Ideal.Quotient.mk _ c * x.1 + Ideal.Quotient.mk _ c' * x.1
        rw [map_add, add_mul]) }
  nat {T T'} φ c x := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine Subtype.ext ?_
    change Ideal.Quotient.mk _ ((A.map φ).hom (c * y)) =
      Ideal.Quotient.mk _ ((A.map φ).hom c) * Ideal.Quotient.mk _ ((A.map φ).hom y)
    rw [map_mul, map_mul]
def modAct (A : C ⥤ CommAlgCat.{0} R) : RAct A (CH.modF A) where
  ρ T := (Algebra.lmul R (A.obj T)).toRingHom
  nat φ c x := map_mul (A.map φ).hom c x
end Gen
section Cover
end Cover
section Th
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
def locN (T : Thick (nlFun γ p X q κ)) (a : T.B) : Thick (nlFun γ p X q κ) :=
  GlobalTheory.CompanionTheory.ThickZar.locT (F := CrystallineSemistableComparison.B.schFn q) (b := nlBase R I γ p) (ht := rfl) (κ := κ) T a
def locNHom (T : Thick (nlFun γ p X q κ)) (a : T.B) : T ⟶ locN T a :=
  GlobalTheory.CompanionTheory.ThickZar.locHom (F := CrystallineSemistableComparison.B.schFn q) (b := nlBase R I γ p) (ht := rfl) (κ := κ) T a
end Th
section Cov
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
def locO {Q : ObjectProperty (Thick (nlFun γ p X q κ))} (hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), Q T → Q (locN T a))
    (T : Q.FullSubcategory) (a : T.obj.B) : Q.FullSubcategory := ⟨locN T.obj a, hl _ _ T.property⟩
def locOHom {Q : ObjectProperty (Thick (nlFun γ p X q κ))} (hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), Q T → Q (locN T a))
    (T : Q.FullSubcategory) (a : T.obj.B) : T ⟶ locO hl T a := ObjectProperty.homMk (locNHom T.obj a)
def LocI {Q : ObjectProperty (Thick (nlFun γ p X q κ))} (hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), Q T → Q (locN T a))
    (a : IdF (sP Q).A) : Prop :=
  ∀ (T : Q.FullSubcategory) (d : T.obj.B),
    (a.S (locO hl T d) : Ideal (Localization.Away d)) = Ideal.map (algebraMap T.obj.B (Localization.Away d)) (a.S T : Ideal T.obj.B)
section
variable {Q : ObjectProperty (Thick (nlFun γ p X q κ))} {hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), Q T → Q (locN T a)}
end
end Cov
section Main
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
end Main
end GlobalTheory.CompanionTheory.NlZar


