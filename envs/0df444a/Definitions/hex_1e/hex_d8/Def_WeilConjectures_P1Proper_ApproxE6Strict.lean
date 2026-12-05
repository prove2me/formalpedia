-- Prove2me | Definitions.hex_1e.hex_d8.Def_WeilConjectures_P1Proper_ApproxE6Strict
-- name    : WeilConjectures_P1Proper_ApproxE6Strict
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:21.401899+00:00
-- url     : https://prove2.me/theorems/1ed8de15-eab4-5b11-83cb-1331bcdec5a7
-- title:
--   Descent of finite étale covers along local maps
-- statement:
--   For a local ring $A$ with residue field $\kappa$ and a morphism $f:X\to\operatorname{Spec}A$, $X_0=X\times_A\kappa$ denotes the closed fibre. `ESurj0A48 A` says: for every proper $X$ over $A$, every finite étale $U_0\to X_0$ is, up to isomorphism over $X_0$, the closed fibre of a finite étale $U\to X$. `APClass A'` says that $A'$ is a noetherian local ring with the order-one approximation property along its maximal ideal (Lean `AP₁Ideal`). `XDescentRefineHyp A` says: every proper $X$ over $A$ is the base change, along a local map $\varphi:A'\to A$ with `APClass A'`, of a proper $X'$ over $A'$, and for every finitely generated $\kappa(A')$-algebra $C$ with a map $\tau:C\to\kappa(A)$ over $\kappa(\varphi)$ there is a factorization $A'\to A_2\to A$ by local maps with `APClass A₂` such that $\tau$ factors through $\kappa(A_2)$. The file introduces `fibreHom`: the map $X_0\to X'_0$ of closed fibres induced by a square $X\to X'$ over a local map $\varphi:A'\to A$ (cartesian when the square is), and proves: if every finite étale $U_0\to X_0$ over a proper $X$ comes by base change from a finite étale cover of $X'_0$ for a proper $X'$ over some $A'$ with `ESurj0A48 A'` and $X=X'\times_{A'}A$, then `ESurj0A48 A`.
-- source:
--   Stacks Project, chapter Fundamental Groups of Schemes (chapter PDF compiled 2026-07-14), Lemma 9.1 (tag 0A48), proof, general case, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization
import Definitions.hex_e9.hex_f7.Def_WeilConjectures_P1Proper_ApproxE6Complete

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent of finite étale covers along local maps -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.ApproxE6

open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith WeilConjectures.P1Proper.LimitDescent WeilConjectures.ArtinApprox

set_option backward.isDefEq.respectTransparency.types false

universe u

section Abstract

variable {A A' : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']

/-- The map of closed fibres induced by a square over a local map. -/
def fibreHom (φ : A' →+* A) [IsLocalHom φ] {X X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (f' : X' ⟶ Spec (CommRingCat.of A')) (a : X ⟶ X')
    (ha : a ≫ f' = f ≫ Spec.map (CommRingCat.ofHom φ)) : fibre f ⟶ fibre f' :=
  pullback.map f (ικ A) f' (ικ A') a (Spec.map (CommRingCat.ofHom (ResidueField.map φ)))
    (Spec.map (CommRingCat.ofHom φ)) ha.symm
    (by rw [specMap_comp_specMap, specMap_comp_specMap, ResidueField.map_comp_residue])

lemma fibreHom_fibreι (φ : A' →+* A) [IsLocalHom φ] {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of A)) (f' : X' ⟶ Spec (CommRingCat.of A')) (a : X ⟶ X')
    (ha : a ≫ f' = f ≫ Spec.map (CommRingCat.ofHom φ)) :
    fibreHom φ f f' a ha ≫ fibreι f' = fibreι f ≫ a :=
  pullback.lift_fst _ _ _

lemma isPullback_fibreHom (φ : A' →+* A) [IsLocalHom φ] {X X' : Scheme.{u}}
    {f : X ⟶ Spec (CommRingCat.of A)} {f' : X' ⟶ Spec (CommRingCat.of A')} {a : X ⟶ X'}
    (sqa : IsPullback a f f' (Spec.map (CommRingCat.ofHom φ))) :
    IsPullback (fibreHom φ f f' a sqa.w) (pullback.snd f (ικ A)) (pullback.snd f' (ικ A'))
      (Spec.map (CommRingCat.ofHom (ResidueField.map φ))) := by
  have big : IsPullback (fibreHom φ f f' a sqa.w ≫ pullback.fst f' (ικ A'))
      (pullback.snd f (ικ A)) f' (Spec.map (CommRingCat.ofHom (ResidueField.map φ)) ≫ ικ A') := by
    have e : Spec.map (CommRingCat.ofHom (ResidueField.map φ)) ≫ ικ A' =
        ικ A ≫ Spec.map (CommRingCat.ofHom φ) := by
      rw [specMap_comp_specMap, specMap_comp_specMap, ResidueField.map_comp_residue]
    rw [fibreHom_fibreι, e]
    exact (IsPullback.of_hasPullback f (ικ A)).paste_horiz sqa
  exact IsPullback.of_right big (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f' (ικ A'))

end Abstract

theorem esurj0A48_of_forall_descent {A : Type u} [CommRing A] [IsLocalRing A]
    (H : ∀ (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of A)), IsProper f →
      ∀ (U₀ : Scheme.{u}) (q₀ : U₀ ⟶ fibre f), IsFinite q₀ → AlgebraicGeometry.Etale q₀ →
        ∃ (A' : Type u) (_ : CommRing A') (_ : IsLocalRing A') (φ : A' →+* A)
          (_ : IsLocalHom φ), ESurj0A48 A' ∧
          ∃ (X' : Scheme.{u}) (f' : X' ⟶ Spec (CommRingCat.of A')) (_ : IsProper f')
            (a : X ⟶ X') (sqa : IsPullback a f f' (Spec.map (CommRingCat.ofHom φ)))
            (U₀' : Scheme.{u}) (q₀' : U₀' ⟶ fibre f') (_ : IsFinite q₀')
            (_ : AlgebraicGeometry.Etale q₀') (b : U₀ ⟶ U₀'),
            IsPullback b q₀ q₀' (fibreHom φ f f' a sqa.w)) :
    ESurj0A48 A := by
  intro X f hf U₀ q₀ hq₀f hq₀e
  obtain ⟨A', _, _, φ, _, hA', X', f', hf', a, sqa, U₀', q₀', hfin', het', b, sqb⟩ :=
    H X f hf U₀ q₀ hq₀f hq₀e
  obtain ⟨U', p', hp'f, hp'e, e', he'⟩ := hA' X' f' hf' U₀' q₀' hfin' het'
  have sq1 : IsPullback (e'.inv ≫ pullback.fst p' (fibreι f')) q₀' p' (fibreι f') :=
    (IsPullback.of_hasPullback p' (fibreι f')).of_iso e' (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by rw [Iso.refl_hom, Category.comp_id, he']) (by simp) (by simp)
  have sqBig : IsPullback (b ≫ e'.inv ≫ pullback.fst p' (fibreι f')) q₀ p' (fibreι f ≫ a) := by
    rw [← fibreHom_fibreι φ f f' a sqa.w]
    exact sqb.paste_horiz sq1
  have hl : (b ≫ e'.inv ≫ pullback.fst p' (fibreι f')) ≫ p' = (q₀ ≫ fibreι f) ≫ a := by
    rw [sqBig.w, Category.assoc]
  have sqU : IsPullback (pullback.lift _ _ hl) q₀ (pullback.snd p' a) (fibreι f) :=
    IsPullback.of_right (by rw [pullback.lift_fst]; exact sqBig) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback p' a)
  exact ⟨pullback p' a, pullback.snd p' a, inferInstance, inferInstance, sqU.isoPullback.symm,
    sqU.isoPullback_inv_snd⟩

section Refine

lemma fibreHom_comp {A A' A₂ : Type u} [CommRing A] [IsLocalRing A] [CommRing A'] [IsLocalRing A']
    [CommRing A₂] [IsLocalRing A₂] (ψ : A' →+* A₂) [IsLocalHom ψ] (φ₂ : A₂ →+* A)
    [IsLocalHom φ₂] {X X₂ X' : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))
    (f₂ : X₂ ⟶ Spec (CommRingCat.of A₂)) (f' : X' ⟶ Spec (CommRingCat.of A')) (a₂ : X ⟶ X₂)
    (b : X₂ ⟶ X') (h₂ : a₂ ≫ f₂ = f ≫ Spec.map (CommRingCat.ofHom φ₂))
    (hb : b ≫ f' = f₂ ≫ Spec.map (CommRingCat.ofHom ψ))
    (h : (a₂ ≫ b) ≫ f' = f ≫ Spec.map (CommRingCat.ofHom (φ₂.comp ψ))) :
    fibreHom φ₂ f f₂ a₂ h₂ ≫ fibreHom ψ f₂ f' b hb = fibreHom (φ₂.comp ψ) f f' (a₂ ≫ b) h := by
  apply pullback.hom_ext
  · simp only [Category.assoc, fibreHom_fibreι]
    rw [← Category.assoc, fibreHom_fibreι, Category.assoc]
  · simp only [fibreHom, Category.assoc, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [specMap_comp_specMap, ResidueField.map_comp]

end Refine

section Strict

open WeilConjectures.Etale.Henselization

/-- Noetherian local with the order-one approximation property. -/
def APClass (A' : Type) [CommRing A'] [IsLocalRing A'] : Prop :=
  IsNoetherianRing A' ∧ AP₁Ideal A' (maximalIdeal A')

/-- Proper schemes descend to `APClass` rings with refinement of residue fields. -/
def XDescentRefineHyp (A : Type) [CommRing A] [IsLocalRing A] : Prop :=
  ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of A)), IsProper f →
    ∃ (A' : Type) (_ : CommRing A') (_ : IsLocalRing A') (_ : APClass A') (φ : A' →+* A)
      (_ : IsLocalHom φ),
      (∀ (C : Type) [CommRing C] [Algebra (ResidueField A') C]
        [Algebra.FiniteType (ResidueField A') C] (τ : C →+* ResidueField A),
        τ.comp (algebraMap (ResidueField A') C) = ResidueField.map φ →
        ∃ (A₂ : Type) (_ : CommRing A₂) (_ : IsLocalRing A₂) (_ : APClass A₂) (ψ : A' →+* A₂)
          (_ : IsLocalHom ψ) (φ₂ : A₂ →+* A) (_ : IsLocalHom φ₂), φ₂.comp ψ = φ ∧
          ∃ σ : C →+* ResidueField A₂, σ.comp (algebraMap (ResidueField A') C) =
            ResidueField.map ψ ∧ (ResidueField.map φ₂).comp σ = τ) ∧
      ∃ (X' : Scheme.{0}) (f' : X' ⟶ Spec (CommRingCat.of A')) (_ : IsProper f')
        (a : X ⟶ X'), IsPullback a f f' (Spec.map (CommRingCat.ofHom φ))

end Strict

end WeilConjectures.P1Proper.ApproxE6


