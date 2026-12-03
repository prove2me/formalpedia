-- Prove2me | Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:10:25.748337+00:00
-- url     : https://prove2.me/theorems/6413767f-0e25-58b4-85be-f3d4ba799042
-- title:
--   Filtered Cohomology Restriction Bijective
-- statement:
--   Definitions and structural lemmas for Filtered Cohomology Restriction Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_37.hex_06.Thm_P2M_FubiniStudyChowHeightFormula__Adr_Fil_fil_isSubDPIdeal_36021c4ade59
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace GlobalTheory.CompanionTheory.PDTrunc
section Gen
universe w w' v u v' u'
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
end Gen
section Quot
theorem dp_lift {B C : Type} [CommRing B] [CommRing C] {J : Ideal B} (δ : DividedPowers J) {𝔟 : Ideal B}
    (hinf : δ.IsSubDPIdeal (𝔟 ⊓ J)) {J'' : Ideal C} (δ'' : DividedPowers J'') (g : B ⧸ 𝔟 →+* C)
    (hg : IsDPMorphism δ δ'' (g.comp (Ideal.Quotient.mk 𝔟))) : IsDPMorphism (Quotient.dividedPowers δ hinf) δ'' g := by
  refine ⟨?_, fun {n} y hy => ?_⟩
  · rw [Ideal.map_map]; exact hg.1
  · obtain ⟨a, ha, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp hy
    rw [Quotient.dpow_apply δ hinf ha]
    exact hg.2 a ha
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}
theorem sub_inf (T : Thick (nlFun γ 0 X q κ)) {s : ℕ} (hs : 1 ≤ s) : T.δ.IsSubDPIdeal (T.pdPow s ⊓ T.J) := by
  have h : T.δ.IsSubDPIdeal (T.pdPow s) := FubiniStudyChowHeightFormula₂.Adr.Fil.fil_isSubDPIdeal T.δ s hs
  rw [inf_eq_left.mpr h.isSubideal]
  exact h
abbrev redMap (T : Thick (nlFun γ 0 X q κ)) (s : ℕ) :
    T.B ⧸ T.J →+* (T.B ⧸ T.pdPow s) ⧸ T.J.map (Ideal.Quotient.mk (T.pdPow s)) :=
  Ideal.quotientMap _ (Ideal.Quotient.mk (T.pdPow s)) Ideal.le_comap_map
def qT (T : Thick (nlFun γ 0 X q κ)) {s : ℕ} (hs : 1 ≤ s) : Thick (nlFun γ 0 X q κ) :=
  mkT (T.B ⧸ T.pdPow s) ((Ideal.Quotient.mk (T.pdPow s)).comp T.i) (T.J.map (Ideal.Quotient.mk (T.pdPow s)))
    (Quotient.dividedPowers T.δ (sub_inf T hs))
    ⟨fun h => absurd rfl h, fun _ => by
      obtain ⟨n, hn⟩ := T.adm.2 rfl
      exact ⟨n, by
        change (T.J.map (Ideal.Quotient.mk (T.pdPow s))) ^ n = ⊥
        rw [← Ideal.map_pow]
        have hn' : T.J ^ n = ⊥ := hn
        rw [hn', Ideal.map_bot]⟩⟩
    (IsDPMorphism.comp _ (Quotient.isDPMorphism T.δ (sub_inf T hs)) T.compat)
    ((nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom (redMap T s)) T.y)
    (fun r => congrArg (redMap T s) (T.w r))
def unitH (T : Thick (nlFun γ 0 X q κ)) {s : ℕ} (hs : 1 ≤ s) : T ⟶ qT T hs :=
  mkH (T' := qT T hs) (Ideal.Quotient.mk (T.pdPow s)) (fun _ => rfl) (Quotient.isDPMorphism T.δ (sub_inf T hs))
    Ideal.le_comap_map rfl
theorem map_le {T T' : Thick (nlFun γ 0 X q κ)} (f : T ⟶ T') (s : ℕ) : T.pdPow s ≤ (T'.pdPow s).comap f.φ :=
  fun _ hx => dividedPowerFiltration_map f.dp s hx
abbrev qRing {T T' : Thick (nlFun γ 0 X q κ)} (f : T ⟶ T') (s : ℕ) : T.B ⧸ T.pdPow s →+* T'.B ⧸ T'.pdPow s :=
  Ideal.quotientMap _ f.φ (map_le f s)
theorem q_le {T T' : Thick (nlFun γ 0 X q κ)} (f : T ⟶ T') {s : ℕ} (hs : 1 ≤ s) :
    (qT T hs).J ≤ (qT T' hs).J.comap (qRing f s) := by
  refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  exact Ideal.mem_map_of_mem (Ideal.Quotient.mk (T'.pdPow s)) (f.hle hx)
theorem pt_map_map {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (a : A →+* B) (b : B →+* C) (c : A →+* C)
    (h : b.comp a = c) (y : (nlFun γ 0 X q κ).Pt.obj (CommRingCat.of A)) :
    (nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom b) ((nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom a) y) =
      (nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom c) y := by
  subst h
  rw [CommRingCat.ofHom_comp, (nlFun γ 0 X q κ).Pt.map_comp]
  rfl
theorem qRing_dp {T T' : Thick (nlFun γ 0 X q κ)} (f : T ⟶ T') {s : ℕ} (hs : 1 ≤ s) :
    IsDPMorphism (qT T hs).δ (qT T' hs).δ (qRing f s) := by
  refine dp_lift T.δ (sub_inf T hs) _ _ ?_
  have e : (qRing f s).comp (Ideal.Quotient.mk (T.pdPow s)) = (Ideal.Quotient.mk (T'.pdPow s)).comp f.φ := by
    ext; rfl
  rw [e]
  exact IsDPMorphism.comp _ (Quotient.isDPMorphism T'.δ (sub_inf T' hs)) f.dp
def qMap {T T' : Thick (nlFun γ 0 X q κ)} (f : T ⟶ T') {s : ℕ} (hs : 1 ≤ s) : qT T hs ⟶ qT T' hs :=
  mkH (qRing f s) (fun r => congrArg (Ideal.Quotient.mk _) (f.comm r)) (qRing_dp f hs) (q_le f hs) (by
    have e1 : (qT T' hs).y = (nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom (redMap T' s)) T'.y := rfl
    have e0 : (qT T hs).y = (nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom (redMap T s)) T.y := rfl
    rw [e1, e0, ← f.pt]
    refine (pt_map_map _ _ _ rfl _).trans (Eq.trans ?_ (pt_map_map _ _ _ rfl _).symm)
    refine congrArg (fun u => (nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom u) T.y) ?_
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl))
abbrev cRing (T : Thick (nlFun γ 0 X q κ)) {s : ℕ} (h0 : T.pdPow s = ⊥) : T.B ⧸ T.pdPow s →+* T.B :=
  Ideal.Quotient.lift _ (RingHom.id _) fun a ha => by rw [h0] at ha; exact (Ideal.mem_bot.1 ha)
theorem c_le (T : Thick (nlFun γ 0 X q κ)) {s : ℕ} (hs : 1 ≤ s) (h0 : T.pdPow s = ⊥) :
    (qT T hs).J ≤ T.J.comap (cRing T h0) := by
  refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
  exact hx
def counitH (T : Thick (nlFun γ 0 X q κ)) {s : ℕ} (hs : 1 ≤ s) (h0 : T.pdPow s = ⊥) : qT T hs ⟶ T :=
  mkH (cRing T h0) (fun _ => rfl) (dp_lift T.δ (sub_inf T hs) _ _ (by
      have e : (cRing T h0).comp (Ideal.Quotient.mk (T.pdPow s)) = RingHom.id _ := by ext; rfl
      rw [e]
      exact (DPMorphism.id T.δ).isDPMorphism))
    (c_le T hs h0) (by
    have e0 : (qT T hs).y = (nlFun γ 0 X q κ).Pt.map (CommRingCat.ofHom (redMap T s)) T.y := rfl
    rw [e0]
    refine (pt_map_map _ _ (RingHom.id _) ?_ _).trans ?_
    · exact Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl)
    · rw [CommRingCat.ofHom_id, (nlFun γ 0 X q κ).Pt.map_id]
      rfl)
end Quot
section Fun
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {Q Q' : ObjectProperty (Thick (nlFun γ 0 X q κ))}
def trunc {s : ℕ} (hs : 1 ≤ s) (hq : ∀ T, Q T → Q' (qT T hs)) : Q.FullSubcategory ⥤ Q'.FullSubcategory where
  obj T := ⟨qT T.obj hs, hq _ T.property⟩
  map f := ObjectProperty.homMk (qMap f.hom hs)
  map_id T := ObjectProperty.hom_ext _ (hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl)))
  map_comp f g := ObjectProperty.hom_ext _ (hom_ext (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl)))
def truncAdj {s : ℕ} (hs : 1 ≤ s) (hq : ∀ T, Q T → Q' (qT T hs)) (h : Q' ≤ Q) (h0 : ∀ T, Q' T → T.pdPow s = ⊥) :
    trunc hs hq ⊣ ObjectProperty.ιOfLE h where
  unit :=
    { app := fun T => ObjectProperty.homMk (unitH T.obj hs)
      naturality := fun T T' f => ObjectProperty.hom_ext _ (hom_ext (RingHom.ext fun x => rfl)) }
  counit :=
    { app := fun T => ObjectProperty.homMk (counitH T.obj hs (h0 _ T.property))
      naturality := fun T T' f => ObjectProperty.hom_ext _ (hom_ext
        (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl))) }
  left_triangle_components T := ObjectProperty.hom_ext _ (hom_ext
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl)))
  right_triangle_components T := ObjectProperty.hom_ext _ (hom_ext (RingHom.ext fun x => rfl))
end Fun
end GlobalTheory.CompanionTheory.PDTrunc


