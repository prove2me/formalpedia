-- Prove2me | Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T13:44:04.559205+00:00
-- url     : https://prove2.me/theorems/ed3aef98-2acd-583a-9044-641f0d503b3c
-- title:
--   Cohomology Restriction Between Stable Families
-- statement:
--   Definitions and structural lemmas for Cohomology Restriction Between Stable Families, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CohomologyRestrictionBetweenStableFamilies.lean

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Theorems.hex_a9.hex_5f.Thm_CrystallineSemistableComparison_B_ClD_h0
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
namespace GlobalTheory.CompanionTheory.ZarCosieve
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
variable {Q' : ObjectProperty (Thick (nlFun γ p X q κ))}
abbrev lc (T : Q'.FullSubcategory) (g : T.obj.B) (hq : Q' (locT T.obj g)) : Q'.FullSubcategory := ⟨locT T.obj g, hq⟩
abbrev lch (T : Q'.FullSubcategory) (g : T.obj.B) (hq : Q' (locT T.obj g)) : T ⟶ lc T g hq :=
  ObjectProperty.homMk (locH T.obj g)
def LocI (a : IdF (sP Q').A) : Prop :=
  ∀ (T : Q'.FullSubcategory) (g : T.obj.B) (hq : Q' (locT T.obj g)),
    (a.S (lc T g hq) : Ideal (Localization.Away g)) =
      Ideal.map (algebraMap T.obj.B (Localization.Away g)) (a.S T : Ideal T.obj.B)
def mkLoc (F : Q'.FullSubcategory ⥤ ModuleCat.{0} R)
    (μ : ∀ T : Q'.FullSubcategory, T.obj.B →+* Module.End R (F.obj T))
    (hμ : ∀ {T T' : Q'.FullSubcategory} (t : T ⟶ T') (a : T.obj.B) (x : F.obj T),
      (F.map t).hom (μ T a x) = μ T' (t.hom.φ a) ((F.map t).hom x))
    (hs : ∀ (T : Q'.FullSubcategory) (g : T.obj.B) (hq : Q' (locT T.obj g)) (y : F.obj (lc T g hq)),
      ∃ (n : ℕ) (x : F.obj T), μ _ ((locH T.obj g).φ (g ^ n)) y = (F.map (lch T g hq)).hom x)
    (hk : ∀ (T : Q'.FullSubcategory) (g : T.obj.B) (hq : Q' (locT T.obj g)) (x : F.obj T),
      (F.map (lch T g hq)).hom x = 0 → ∃ n : ℕ, μ T (g ^ n) x = 0)
    (T : Q'.FullSubcategory) {m : ℕ} (f : Fin m → T.obj.B) (hf : Ideal.span (Set.range f) = ⊤)
    (hq : ∀ S : Finset (Fin m), Q' (locT T.obj (∏ k ∈ S, f k))) :
    B.LocMod F T (fun S => lc T _ (hq S)) (fun S => lch T _ (hq S)) where
  Λ := T.obj.B
  f := f
  span := hf
  ρ₀ := μ T
  ρ S := (μ _).comp (locH T.obj (∏ k ∈ S, f k)).φ
  lam_ρ S a x := hμ _ a x
  tr_ρ S S' t ht a x := by
    have e : t.hom.φ.comp (locH T.obj (∏ k ∈ S, f k)).φ = (locH T.obj (∏ k ∈ S', f k)).φ :=
      congrArg (fun u => u.hom.φ) ht
    refine (hμ t _ x).trans ?_
    change μ _ ((t.hom.φ.comp (locH T.obj (∏ k ∈ S, f k)).φ) a) _ = _
    rw [e]
    rfl
  unit S k hk := by
    have h : IsUnit (algebraMap T.obj.B (Localization.Away (∏ k ∈ S, f k)) (∏ k ∈ S, f k)) :=
      IsLocalization.Away.algebraMap_isUnit _
    have h' : IsUnit (algebraMap T.obj.B (Localization.Away (∏ k ∈ S, f k)) (f k)) :=
      isUnit_of_dvd_unit (map_dvd _ (Finset.dvd_prod_of_mem f hk)) h
    exact (Module.End.isUnit_iff _).1 (IsUnit.map (μ (lc T _ (hq S))) h')
  surj S y := hs T _ _ y
  ker S x h := hk T _ _ x h
def mulQ (a b : IdF (sP Q').A) (T : Q'.FullSubcategory) : T.obj.B →+* Module.End R (sqM a b T) where
  toFun c := (LinearMap.mulLeft R (Ideal.Quotient.mk (b.S T) c)).restrict fun x hx => Ideal.mul_mem_left _ _ hx
  map_one' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_mul' c c' := LinearMap.ext fun x => Subtype.ext (by simp [mul_assoc])
  map_zero' := LinearMap.ext fun x => Subtype.ext (by simp)
  map_add' c c' := LinearMap.ext fun x => Subtype.ext (by simp [add_mul])
theorem mulQ_map (a b : IdF (sP Q').A) {T T' : Q'.FullSubcategory} (t : T ⟶ T') (c : T.obj.B) (x : sqM a b T) :
    ((sq a b).map t).hom (mulQ a b T c x) = mulQ a b T' (t.hom.φ c) (((sq a b).map t).hom x) := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine Subtype.ext ?_
  change Ideal.Quotient.mk (b.S T') (show T'.obj.B from t.hom.φ (c * (show T.obj.B from y))) =
    Ideal.Quotient.mk (b.S T') (show T'.obj.B from t.hom.φ c * t.hom.φ (show T.obj.B from y))
  rw [map_mul]
def locSq (a b : IdF (sP Q').A) (ha : LocI a) (hb : LocI b) (T : Q'.FullSubcategory) {m : ℕ} (f : Fin m → T.obj.B)
    (hf : Ideal.span (Set.range f) = ⊤) (hq : ∀ S : Finset (Fin m), Q' (locT T.obj (∏ k ∈ S, f k))) :
    B.LocMod (sq a b) T (fun S => lc T _ (hq S)) (fun S => lch T _ (hq S)) :=
  mkLoc (sq a b) (fun T => mulQ a b T) (fun t c x => mulQ_map a b t c x) (by
    intro T g hq y
    obtain ⟨y, hy⟩ := y
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hy
    have hz' : (show Localization.Away g from z) ∈
        Ideal.map (algebraMap T.obj.B (Localization.Away g)) (a.S T : Ideal T.obj.B) := by
      rw [← ha T g hq]; exact hz
    obtain ⟨⟨x, s⟩, hx⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers g) _).1 hz'
    obtain ⟨n, hn⟩ := s.2
    refine ⟨n, ⟨Ideal.Quotient.mk _ x.1, Ideal.mem_map_of_mem _ x.2⟩, Subtype.ext ?_⟩
    have e : algebraMap T.obj.B (Localization.Away g) (g ^ n) * (show Localization.Away g from z) =
        algebraMap T.obj.B (Localization.Away g) x.1 := by
      rw [mul_comm, ← hx]
      exact congrArg (fun u => (show Localization.Away g from z) * algebraMap T.obj.B (Localization.Away g) u) hn
    change Ideal.Quotient.mk (b.S (lc T g hq)) (show (sP Q').A.obj (lc T g hq) from
        algebraMap T.obj.B (Localization.Away g) (g ^ n) * (show Localization.Away g from z)) =
      Ideal.Quotient.mk (b.S (lc T g hq)) (show (sP Q').A.obj (lc T g hq) from
        algebraMap T.obj.B (Localization.Away g) x.1)
    exact congrArg (Ideal.Quotient.mk (b.S (lc T g hq))) e) (by
    intro T g hq x h
    obtain ⟨x, hx⟩ := x
    obtain ⟨z, hz, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 hx
    have h0 : Ideal.Quotient.mk (b.S (lc T g hq)) (show (sP Q').A.obj (lc T g hq) from
        algebraMap T.obj.B (Localization.Away g) (show T.obj.B from z)) = 0 := congrArg Subtype.val h
    have h1 : algebraMap T.obj.B (Localization.Away g) (show T.obj.B from z) ∈
        Ideal.map (algebraMap T.obj.B (Localization.Away g)) (b.S T : Ideal T.obj.B) := by
      rw [← hb T g hq]; exact Ideal.Quotient.eq_zero_iff_mem.1 h0
    obtain ⟨_, ⟨n, rfl⟩, hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff (Submonoid.powers g) _ _ _).1 h1
    refine ⟨n, Subtype.ext ?_⟩
    change Ideal.Quotient.mk (b.S T) (show (sP Q').A.obj T from g ^ n * (show T.obj.B from z)) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 hm) T f hf hq
def mulO (T : Q'.FullSubcategory) : T.obj.B →+* Module.End R ((CH.modF (sP Q').A).obj T) :=
  (Algebra.lmul R ((sP Q').A.obj T)).toRingHom
def locO (T : Q'.FullSubcategory) {m : ℕ} (f : Fin m → T.obj.B)
    (hf : Ideal.span (Set.range f) = ⊤) (hq : ∀ S : Finset (Fin m), Q' (locT T.obj (∏ k ∈ S, f k))) :
    B.LocMod (CH.modF (sP Q').A) T (fun S => lc T _ (hq S)) (fun S => lch T _ (hq S)) :=
  mkLoc (CH.modF (sP Q').A) mulO (fun {T T'} t c x => map_mul t.hom.φ c (show T.obj.B from x)) (by
    intro T g hq y
    obtain ⟨⟨x, s⟩, hx⟩ := IsLocalization.surj (Submonoid.powers g) (show Localization.Away g from y)
    obtain ⟨n, hn⟩ := s.2
    refine ⟨n, x, ?_⟩
    change algebraMap T.obj.B (Localization.Away g) (g ^ n) * (show Localization.Away g from y) =
      algebraMap T.obj.B (Localization.Away g) x
    rw [mul_comm, ← hx]
    exact congrArg (fun u => (show Localization.Away g from y) * algebraMap T.obj.B (Localization.Away g) u) hn) (by
    intro T g hq x h
    have h0 : algebraMap T.obj.B (Localization.Away g) (show T.obj.B from x) = 0 := h
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) _ _).1 h0
    exact ⟨n, hn⟩) T f hf hq
end GlobalTheory.CompanionTheory.ZarCosieve


