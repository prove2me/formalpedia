-- Prove2me | Definitions.hex_00.hex_53.Def_WeilConjectures_P1Proper_LimitDescentScheme
-- name    : WeilConjectures_P1Proper_LimitDescentScheme
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:49.259919+00:00
-- url     : https://prove2.me/theorems/005308da-f18b-5755-ad0d-512dbb5aa375
-- title:
--   Finite étale morphisms and properties of all base changes of a morphism
-- statement:
--   - `FinEt`: the property "finite and étale" of morphisms of schemes, stable under base change and isomorphisms (instances `finEt_isStableUnderBaseChange`, `finEt_respectsIso`).
--   - `AllBC P h u`: every base change of $h:W\to V$ along $u:V'\to V$ has property $P$; stable under composition of $u$, deduced from one cartesian square, and transported through cartesian squares.
--   - For rings: $\operatorname{Spec}$ of tensor products gives cartesian squares; $\operatorname{Spec}(P)\to\operatorname{Spec}(A)$ is finite étale iff $P$ is a finite étale $A$-algebra; finite étaleness of a tensor product base change is expressed by `AllBC`.
-- source:
--   Auxiliary material of this formalization (algebraic geometry), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale morphisms and properties of all base changes of a morphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false

universe u

/-- The property of being finite and étale. -/
def FinEt : MorphismProperty Scheme.{u} := @IsFinite ⊓ @Etale

lemma finEt_iff {X Y : Scheme.{u}} (f : X ⟶ Y) : FinEt f ↔ IsFinite f ∧ Etale f := Iff.rfl

/-- Finite étale morphisms are stable under base change. -/
instance finEt_isStableUnderBaseChange : FinEt.{u}.IsStableUnderBaseChange := by
  unfold FinEt; infer_instance

/-- Finite étale morphisms respect isomorphisms. -/
instance finEt_respectsIso : FinEt.{u}.RespectsIso := by
  unfold FinEt; infer_instance

section AllBC

variable (P : MorphismProperty Scheme.{u})

/-- Every base change of `h` along `u` satisfies `P`. -/
def AllBC {W V V' : Scheme.{u}} (h : W ⟶ V) (u : V' ⟶ V) : Prop :=
  ∀ ⦃W' : Scheme.{u}⦄ (a : W' ⟶ W) (h' : W' ⟶ V'), IsPullback a h' h u → P h'

variable {P}

lemma allBC_comp [P.IsStableUnderBaseChange] {W V V' V'' : Scheme.{u}} {h : W ⟶ V}
    {u : V' ⟶ V} (H : AllBC P h u) (v : V'' ⟶ V') : AllBC P h (v ≫ u) := by
  intro W'' a h'' sq
  have sq0 := IsPullback.of_hasPullback h u
  have hP := H _ _ sq0
  have sq1 : IsPullback (pullback.lift a (h'' ≫ v) (by rw [sq.w, Category.assoc])) h''
      (pullback.snd h u) v :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact sq) (by rw [pullback.lift_snd]) sq0
  exact MorphismProperty.of_isPullback sq1 hP

lemma allBC_of_isPullback [P.RespectsIso] {W W' V V' : Scheme.{u}} {h : W ⟶ V} {u : V' ⟶ V}
    {a : W' ⟶ W} {h' : W' ⟶ V'} (sq : IsPullback a h' h u) (hP : P h') : AllBC P h u := by
  intro W₂ a₂ h₂ sq₂
  have e : h₂ = (sq₂.isoIsPullback _ _ sq).hom ≫ h' := (IsPullback.isoIsPullback_hom_snd ..).symm
  rw [e]
  exact (P.cancel_left_of_respectsIso _ _).mpr hP

lemma isPullback.allBC {W W' V V' : Scheme.{u}} {h : W ⟶ V} {u : V' ⟶ V}
    {a : W' ⟶ W} {h' : W' ⟶ V'} (sq : IsPullback a h' h u) (H : AllBC P h u) : P h' :=
  H a h' sq

lemma allBC_of_isPullback_comp {W V Y Z V' : Scheme.{u}} {h : W ⟶ V} {g : Y ⟶ Z} {a : W ⟶ Y}
    {j : V ⟶ Z} (sq : IsPullback a h g j) {u : V' ⟶ V} (H : AllBC P g (u ≫ j)) : AllBC P h u :=
  fun _ _ _ sq' ↦ H _ _ (sq'.paste_horiz sq)

lemma allBC_comp_of_isPullback {W V Y Z V' : Scheme.{u}} {h : W ⟶ V} {g : Y ⟶ Z} {a : W ⟶ Y}
    {j : V ⟶ Z} (sq : IsPullback a h g j) {u : V' ⟶ V} (H : AllBC P h u) : AllBC P g (u ≫ j) := by
  intro W' a' h' sq'
  have hl : sq.lift a' (h' ≫ u) (by rw [Category.assoc, sq'.w]) ≫ a = a' := sq.lift_fst _ _ _
  have s : IsPullback (sq.lift a' (h' ≫ u) (by rw [Category.assoc, sq'.w]) ≫ a) h' g (u ≫ j) := by
    rwa [hl]
  exact H _ _ (IsPullback.of_right s (sq.lift_snd _ _ _) sq)

end AllBC

section SpecSquares

lemma isPullback_spec_tensor (R R' S : Type u) [CommRing R] [CommRing R'] [CommRing S]
    [Algebra R R'] [Algebra R S] :
    IsPullback (Spec.map (CommRingCat.ofHom (algebraMap R' (R' ⊗[R] S))))
      (Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := R')
        (B := S)).toRingHom))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))
      (Spec.map (CommRingCat.ofHom (algebraMap R S))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R R' S)

lemma specMap_comp_specMap {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (f : R →+* S) (g : S →+* T) :
    Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom f) =
      Spec.map (CommRingCat.ofHom (g.comp f)) := by
  rw [← Spec.map_comp]; rfl

lemma finEt_specMap_algebraMap_iff (A P : Type u) [CommRing A] [CommRing P] [Algebra A P] :
    FinEt (Spec.map (CommRingCat.ofHom (algebraMap A P))) ↔
      Module.Finite A P ∧ Algebra.Etale A P := by
  rw [finEt_iff, IsFinite.SpecMap_iff, HasRingHomProperty.Spec_iff (P := @Etale)]
  simp only [CommRingCat.hom_ofHom]
  rw [RingHom.finite_algebraMap, RingHom.etale_algebraMap]

end SpecSquares

section Affine

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]

lemma isPullback_pullback_tensor (R C : Type u) [CommRing R] [Algebra R₀ R] [CommRing C]
    [Algebra R₀ C] {W : Scheme.{u}} (h : W ⟶ Spec (CommRingCat.of R)) :
    IsPullback (pullback.fst h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] C)))))
      (pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] C)))) ≫
        Spec.map (CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R₀) (A := R)
          (B := C)).toRingHom))
      (h ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ R)))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ C))) :=
  (IsPullback.of_hasPullback _ _).paste_vert (isPullback_spec_tensor R₀ R C)

lemma finEt_tensor_iff_allBC {R : Type u} [CommRing R] (R₁ C : Type u) [CommRing R₁]
    [Algebra R₀ R₁] [CommRing C] [Algebra R₀ C] {S : Type u} [CommRing S] [Algebra R₁ S]
    {W : Scheme.{u}} (h : W ⟶ Spec (CommRingCat.of R)) (ι₁ : Spec (CommRingCat.of R₁) ⟶ _)
    {a : Spec (CommRingCat.of S) ⟶ W}
    (sqS : IsPullback a (Spec.map (CommRingCat.ofHom (algebraMap R₁ S))) h ι₁) :
    Module.Finite (R₁ ⊗[R₀] C) ((R₁ ⊗[R₀] C) ⊗[R₁] S) ∧
        Algebra.Etale (R₁ ⊗[R₀] C) ((R₁ ⊗[R₀] C) ⊗[R₁] S) ↔
      AllBC FinEt h (Spec.map (CommRingCat.ofHom (algebraMap R₁ (R₁ ⊗[R₀] C))) ≫ ι₁) := by
  have sqC := (isPullback_spec_tensor R₁ (R₁ ⊗[R₀] C) S).flip.paste_horiz sqS
  rw [← finEt_specMap_algebraMap_iff]
  exact ⟨fun H ↦ allBC_of_isPullback sqC H, fun H ↦ H _ _ sqC⟩

end Affine

end WeilConjectures.P1Proper.LimitDescent


