-- Prove2me | Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers
-- name    : WeilConjectures_P1Proper_ClosedFibreFiniteCovers
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:41:28.695283+00:00
-- url     : https://prove2.me/theorems/f9aa3f1e-0efa-5df4-87dd-9c2638fdaeae
-- title:
--   Finite covers of a proper scheme over a local ring and their restriction to the closed fibre
-- statement:
--   Let $A$ be a local ring with residue field $\kappa$, $f:X\to\operatorname{Spec}A$ and $X_0=X\times_A\operatorname{Spec}\kappa$ the closed fibre with $i_0:X_0\to X$.
--   - A section of a finite étale morphism is finite and étale; for $Y$ proper over $A$ and $\pi:W\to Y$ finite étale, two sections of $\pi$ that agree on the closed fibre are equal.
--   - For $p:U\to X$, $p':U'\to X$, morphisms over $X$ restrict to morphisms over $X_0$ of the fibres (`resHom`); for $f$ proper, $p,p'$ finite and étale and $A$ henselian, this restriction is bijective (`resEquiv`).
--   - `ESurj0A48 A`: the predicate that, for every proper $X$ over $A$, every finite étale cover of the closed fibre extends to a finite étale cover of $X$ (essential surjectivity); it is a definition, not proved here.
-- source:
--   Auxiliary statement of this formalization (standard algebraic geometry (proper base change for finite étale covers), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Theorems.hex_8d.hex_c5.Thm_AlgebraicGeometry_exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
import Theorems.hex_17.hex_c4.Thm_AlgebraicGeometry_isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite covers of a proper scheme over a local ring and their restriction to the closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option linter.overlappingInstances false

universe u

variable {A : Type u} [CommRing A] [IsLocalRing A]

/-- The closed point `Spec κ ⟶ Spec A` of a local ring. -/
abbrev ικ (A : Type u) [CommRing A] [IsLocalRing A] :
    Spec (CommRingCat.of (IsLocalRing.ResidueField A)) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (IsLocalRing.residue A))

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- The closed fibre `X ×_A Spec κ`. -/
abbrev fibre : Scheme.{u} := pullback f (ικ A)

/-- The inclusion of the closed fibre into `X`. -/
abbrev fibreι : fibre f ⟶ X := pullback.fst f (ικ A)

section Unique

variable {Y W : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of A)) [IsProper g]
  (π : W ⟶ Y) [IsFinite π] [AlgebraicGeometry.Etale π]

lemma isFinite_of_section (τ : Y ⟶ W) (hτ : τ ≫ π = 𝟙 Y) : IsFinite τ := by
  have : IsFinite (τ ≫ π) := by rw [hτ]; infer_instance
  exact IsFinite.of_comp τ π

lemma etale_of_section (τ : Y ⟶ W) (hτ : τ ≫ π = 𝟙 Y) : AlgebraicGeometry.Etale τ := by
  have : AlgebraicGeometry.Etale (τ ≫ π) := by rw [hτ]; infer_instance
  exact AlgebraicGeometry.Etale.of_comp τ π

theorem eq_of_comp_closedFibre_eq (σ τ : Y ⟶ W) (hσ : σ ≫ π = 𝟙 Y) (hτ : τ ≫ π = 𝟙 Y)
    (h : fibreι g ≫ σ = fibreι g ≫ τ) : σ = τ := by
  have : IsFinite τ := isFinite_of_section π τ hτ
  have : AlgebraicGeometry.Etale τ := etale_of_section π τ hτ
  have : IsSplitMono τ := IsSplitMono.mk' ⟨π, hτ⟩
  have hfin : IsFinite (pullback.fst σ τ) := MorphismProperty.pullback_fst _ _ ‹_›
  have het : AlgebraicGeometry.Etale (pullback.fst σ τ) := MorphismProperty.pullback_fst _ _ ‹_›
  have hk : IsIso (pullback.snd (pullback.fst σ τ) (fibreι g)) := by
    let s : fibre g ⟶ pullback (pullback.fst σ τ) (fibreι g) :=
      pullback.lift (pullback.lift (fibreι g) (fibreι g) h) (𝟙 _) (by simp)
    have : IsSplitEpi (pullback.snd (pullback.fst σ τ) (fibreι g)) :=
      IsSplitEpi.mk' ⟨s, by simp [s]⟩
    exact isIso_of_mono_of_isSplitEpi _
  have hiso : IsIso (pullback.fst σ τ) :=
    isIso_of_isIso_pullback_closedFibre_of_isFinite_of_etale_of_isProper g _ hk
  have hc := pullback.condition (f := σ) (g := τ)
  have he : pullback.fst σ τ = pullback.snd σ τ := by
    have := hc =≫ π
    simpa [hσ, hτ] using this
  calc σ = inv (pullback.fst σ τ) ≫ pullback.fst σ τ ≫ σ := by simp
    _ = inv (pullback.fst σ τ) ≫ pullback.snd σ τ ≫ τ := by rw [hc]
    _ = τ := by rw [← he]; simp

end Unique

variable {U U' U'' : Scheme.{u}} (p : U ⟶ X) (p' : U' ⟶ X) (p'' : U'' ⟶ X)

/-- Morphisms `V ⟶ V'` over `Z`. -/
abbrev OverHom {Z V V' : Scheme.{u}} (q : V ⟶ Z) (q' : V' ⟶ Z) : Type u :=
  {g : V ⟶ V' // g ≫ q' = q}

/-- The projection `U ×_X X₀ ⟶ X₀`. -/
abbrev fibreMap : pullback p (fibreι f) ⟶ fibre f := pullback.snd p (fibreι f)

/-- The restriction to the closed fibres of a morphism over `X`. -/
def resHom (g : OverHom p p') : OverHom (fibreMap f p) (fibreMap f p') :=
  ⟨pullback.map p (fibreι f) p' (fibreι f) g.1 (𝟙 _) (𝟙 _) (by simp [g.2]) (by simp),
    by simp [fibreMap]⟩

@[reassoc]
lemma resHom_fst (g : OverHom p p') :
    (resHom f p p' g).1 ≫ pullback.fst p' (fibreι f) = pullback.fst p (fibreι f) ≫ g.1 := by
  simp [resHom]

/-- The identification `U ×_X X₀ ≅` closed fibre of `U ⟶ X ⟶ Spec A`. -/
abbrev fibreIso : pullback p (fibreι f) ≅ fibre (p ≫ f) :=
  pullbackRightPullbackFstIso f (ικ A) p

@[reassoc (attr := simp)]
lemma fibreIso_inv_fst :
    (fibreIso f p).inv ≫ pullback.fst p (fibreι f) = fibreι (p ≫ f) :=
  pullbackRightPullbackFstIso_inv_fst _ _ _

@[reassoc (attr := simp)]
lemma fibreIso_hom_fst :
    (fibreIso f p).hom ≫ fibreι (p ≫ f) = pullback.fst p (fibreι f) :=
  pullbackRightPullbackFstIso_hom_fst _ _ _

/-- The graph `U ⟶ U ×_X U'` of a morphism over `X`. -/
abbrev graph (g : OverHom p p') : U ⟶ pullback p p' := pullback.lift (𝟙 U) g.1 (by simp [g.2])

variable [IsProper f] [IsFinite p] [IsFinite p'] [AlgebraicGeometry.Etale p']

theorem injective_resHom : Function.Injective (resHom f p p') := by
  intro g h hgh
  have hfg : fibreι (p ≫ f) ≫ graph p p' g = fibreι (p ≫ f) ≫ graph p p' h := by
    apply pullback.hom_ext
    · simp
    · have h1 := congrArg (fun k : OverHom (fibreMap f p) (fibreMap f p') ↦
        (fibreIso f p).inv ≫ k.1 ≫ pullback.fst p' (fibreι f)) hgh
      simp only [resHom_fst, fibreIso_inv_fst_assoc] at h1
      simpa using h1
  have := eq_of_comp_closedFibre_eq (p ≫ f) (pullback.fst p p') _ _ (by simp) (by simp) hfg
  apply Subtype.ext
  have h2 := this =≫ pullback.snd p p'
  simpa using h2

variable [IsNoetherianRing A] [HenselianLocalRing A]

theorem surjective_resHom : Function.Surjective (resHom f p p') := by
  intro g₀
  let s₀ : fibre (p ≫ f) ⟶ pullback p p' :=
    pullback.lift (fibreι (p ≫ f)) ((fibreIso f p).inv ≫ g₀.1 ≫ pullback.fst p' (fibreι f)) (by
      have h1 : g₀.1 ≫ pullback.fst p' (fibreι f) ≫ p' =
          pullback.snd p (fibreι f) ≫ fibreι f := by
        rw [pullback.condition, ← Category.assoc, g₀.2]
      rw [Category.assoc, Category.assoc, h1, ← pullback.condition, fibreIso_inv_fst_assoc])
  obtain ⟨s, hs, hs₀⟩ :=
    exists_section_of_isFinite_of_etale_of_isProper_of_henselianLocalRing_of_isNoetherianRing
      (p ≫ f) (pullback.fst p p') s₀ (by simp [s₀])
  refine ⟨⟨s ≫ pullback.snd p p', ?_⟩, ?_⟩
  · rw [Category.assoc, ← pullback.condition, ← Category.assoc, hs, Category.id_comp]
  · apply Subtype.ext
    apply pullback.hom_ext
    · rw [resHom_fst]
      change pullback.fst p (fibreι f) ≫ s ≫ pullback.snd p p' = _
      rw [← fibreIso_hom_fst_assoc, reassoc_of% (show fibreι (p ≫ f) ≫ s = s₀ from hs₀)]
      simp [s₀]
    · rw [(resHom f p p' _).2, g₀.2]

theorem bijective_resHom : Function.Bijective (resHom f p p') :=
  ⟨injective_resHom f p p', surjective_resHom f p p'⟩

/-- Restriction to the closed fibres, as a bijection of morphisms between finite étale covers. -/
def resEquiv : OverHom p p' ≃ OverHom (fibreMap f p) (fibreMap f p') :=
  Equiv.ofBijective _ (bijective_resHom f p p')

end WeilConjectures.P1Proper.FFaith

namespace WeilConjectures.P1Proper

open FFaith

universe u

/-- Every finite étale cover of the closed fibre of a proper scheme over `A` extends to a finite étale cover. -/
def ESurj0A48 (A : Type u) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsProper f →
    ∀ (U₀ : Scheme.{u}) (q₀ : U₀ ⟶ fibre f), IsFinite q₀ → AlgebraicGeometry.Etale q₀ →
      ∃ (U : Scheme.{u}) (p : U ⟶ X) (_ : IsFinite p) (_ : AlgebraicGeometry.Etale p)
        (e : pullback p (fibreι f) ≅ U₀), e.hom ≫ q₀ = fibreMap f p

end WeilConjectures.P1Proper


