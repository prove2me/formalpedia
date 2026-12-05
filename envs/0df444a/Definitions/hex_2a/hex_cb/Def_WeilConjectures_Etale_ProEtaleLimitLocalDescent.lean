-- Prove2me | Definitions.hex_2a.hex_cb.Def_WeilConjectures_Etale_ProEtaleLimitLocalDescent
-- name    : WeilConjectures_Etale_ProEtaleLimitLocalDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:34:23.402708+00:00
-- url     : https://prove2.me/theorems/2acbf657-9296-59ab-b401-999909d64c10
-- title:
--   Standard étale charts over a cofiltered limit of affine schemes: constructions
-- statement:
--   Let $D\colon I\to\mathrm{Sch}$ be a diagram of affine schemes and $c$ a cone over it with affine apex $Z_\infty$. Let $Q=(f,g)$ be a standard étale pair over $\Gamma(D_l)$ and $P$ a standard étale pair over $\Gamma(Z_\infty)$ whose polynomials are the images of those of $Q$.
--
--   - For a standard étale pair $P_0$ over a ring $A$, a ring map $\psi\colon A\to T$ and $x\in T$ with $f(x)=0$ and $g(x)$ invertible, there is a ring map from the standard étale algebra of $P_0$ to $T$ extending $\psi$ and sending the variable to $x$.
--   - $\operatorname{Spec}$ of the algebra of $Q$ is étale over $D_l$. Let $Z$ be its base change to $Z_\infty$.
--   - The variable of $Q$ gives a global function on $Z$ that is a root of $f$ and at which $g$ is invertible; hence a morphism $Z\to\operatorname{Spec}$ of the algebra of $P$. In the other direction there is a section $\operatorname{Spec}(P)\to Z$, and the composite $\operatorname{Spec}(P)\to Z\to\operatorname{Spec}(P)$ is the identity.
--
--   These constructions are the ingredients of the local descent of étale schemes along the limit; the descent statement itself is not in this bundle. No cofilteredness or limit property of the cone is used here.
-- source:
--   Local structure of étale ring maps: Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Section 144 (standard étale maps), Lemma 144.2 (tag 00UC), p. 387. The constructions themselves are not taken from a published text. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f7.hex_99.Def_WeilConjectures_Etale_ColimitDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Standard étale charts over a cofiltered limit of affine schemes: constructions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

universe u

section Pair

variable {A T : Type*} [CommRing A] [CommRing T] (P : StandardEtalePair A)

/-- The ring map from the algebra of a standard étale pair to `T` determined by a ring map `ψ` and an element `x` that is a root of `f` at which `g` is invertible. -/
def pairLift (ψ : A →+* T) (x : T) (hf : eval₂ ψ x P.f = 0) (hg : IsUnit (eval₂ ψ x P.g)) :
    P.Ring →+* T :=
  letI := ψ.toAlgebra
  (P.lift x ⟨hf, hg⟩).toRingHom

lemma pairLift_comp (ψ : A →+* T) (x : T) (hf hg) :
    (pairLift P ψ x hf hg).comp (algebraMap A P.Ring) = ψ := by
  let := ψ.toAlgebra
  ext a
  exact (P.lift x ⟨hf, hg⟩).commutes a

lemma pairLift_X (ψ : A →+* T) (x : T) (hf hg) : pairLift P ψ x hf hg P.X = x := by
  let := ψ.toAlgebra
  exact P.lift_X x ⟨hf, hg⟩

lemma ringHom_ext {f g : P.Ring →+* T}
    (h₁ : f.comp (algebraMap A P.Ring) = g.comp (algebraMap A P.Ring)) (hX : f P.X = g P.X) :
    f = g := by
  let := (f.comp (algebraMap A P.Ring)).toAlgebra
  let f' : P.Ring →ₐ[A] T := ⟨f, fun _ ↦ rfl⟩
  let g' : P.Ring →ₐ[A] T := ⟨g, fun a ↦ (congrArg (· a) h₁).symm⟩
  exact congrArg AlgHom.toRingHom (P.hom_ext (f := f') (g := g') hX)

lemma eval₂_X_f : eval₂ (algebraMap A P.Ring) P.X P.f = 0 := P.hasMap_X.1

lemma isUnit_eval₂_X_g : IsUnit (eval₂ (algebraMap A P.Ring) P.X P.g) := P.hasMap_X.2

end Pair

section Scheme

variable {I : Type u} [Category.{u} I] {D : I ⥤ Scheme.{u}} [∀ i, IsAffine (D.obj i)]
  (c : Cone D) [IsAffine c.pt] {l : I} (Q : StandardEtalePair Γ(D.obj l, ⊤))

/-- The étale morphism from the spectrum of the algebra of a standard étale pair over the global functions of `D l` to `D l`. -/
def vq : Spec (CommRingCat.of Q.Ring) ⟶ D.obj l :=
  Spec.map (CommRingCat.ofHom (algebraMap _ Q.Ring)) ≫ (D.obj l).isoSpec.inv

/-- The morphism `vq` is étale. -/
instance etale_vq : Etale (vq Q) := by
  have : Etale (Spec.map (CommRingCat.ofHom (algebraMap Γ(D.obj l, ⊤) Q.Ring))) :=
    HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
  unfold vq
  infer_instance

lemma isoSpec_inv_appTop' (X : Scheme.{u}) [IsAffine X] :
    X.isoSpec.inv.appTop = (Scheme.ΓSpecIso Γ(X, ⊤)).inv := by
  have h := Scheme.Hom.comp_appTop X.isoSpec.inv X.isoSpec.hom
  rw [Iso.inv_hom_id, Scheme.isoSpec_hom, Scheme.toSpecΓ_appTop] at h
  rw [← Category.id_comp X.isoSpec.inv.appTop, ← (Scheme.ΓSpecIso _).inv_hom_id, Category.assoc,
    ← h]
  simp

lemma vq_appTop : (vq Q).appTop =
    CommRingCat.ofHom (algebraMap _ Q.Ring) ≫ (Scheme.ΓSpecIso (CommRingCat.of Q.Ring)).inv := by
  rw [vq, Scheme.Hom.comp_appTop, isoSpec_inv_appTop', Scheme.ΓSpecIso_inv_naturality]

/-- The ring map on global functions induced by the projection of the cone to `D l`. -/
abbrev ψl : Γ(D.obj l, ⊤) ⟶ Γ(c.pt, ⊤) := (c.π.app l).appTop

/-- The global function on the base change `Z` given by the variable of the standard étale pair. -/
def yZ : Γ(pullback (vq Q) (c.π.app l), ⊤) :=
  (pullback.fst (vq Q) (c.π.app l)).appTop ((Scheme.ΓSpecIso (CommRingCat.of Q.Ring)).inv Q.X)

lemma fst_appTop_comp :
    (vq Q).appTop ≫ (pullback.fst (vq Q) (c.π.app l)).appTop =
      ψl c ≫ (pullback.snd (vq Q) (c.π.app l)).appTop := by
  rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, pullback.condition]

lemma eval₂_yZ (p : Γ(D.obj l, ⊤)[X]) :
    eval₂ (pullback.snd (vq Q) (c.π.app l)).appTop.hom (yZ c Q) (p.map (ψl c).hom) =
      (pullback.fst (vq Q) (c.π.app l)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of Q.Ring)).inv (eval₂ (algebraMap _ Q.Ring) Q.X p)) := by
  rw [eval₂_map, ← CommRingCat.comp_apply, ← CommRingCat.hom_comp, ← fst_appTop_comp, vq_appTop,
    Polynomial.hom_eval₂]
  rfl

variable (P : StandardEtalePair Γ(c.pt, ⊤)) (hf : Q.f.map (ψl c).hom = P.f)
  (hg : Q.g.map (ψl c).hom = P.g)

include hf in
lemma yZ_f : eval₂ (pullback.snd (vq Q) (c.π.app l)).appTop.hom (yZ c Q) P.f = 0 := by
  rw [← hf, eval₂_yZ, eval₂_X_f, map_zero, map_zero]

include hg in
lemma yZ_g : IsUnit (eval₂ (pullback.snd (vq Q) (c.π.app l)).appTop.hom (yZ c Q) P.g) := by
  rw [← hg, eval₂_yZ]
  exact ((isUnit_eval₂_X_g Q).map _).map _

/-- The ring map from the algebra of the pair over the apex to the global functions of `Z`, sending the variable to `yZ`. -/
def lamZ : P.Ring →+* Γ(pullback (vq Q) (c.π.app l), ⊤) :=
  pairLift P (pullback.snd (vq Q) (c.π.app l)).appTop.hom (yZ c Q) (yZ_f c Q P hf) (yZ_g c Q P hg)

/-- The morphism from `Z` to the spectrum of the algebra of the pair over the apex. -/
def toP : pullback (vq Q) (c.π.app l) ⟶ Spec (CommRingCat.of P.Ring) :=
  (pullback (vq Q) (c.π.app l)).toSpecΓ ≫ Spec.map (CommRingCat.ofHom (lamZ c Q P hf hg))

/-- The ring map between the algebras of the two pairs sending the variable to the variable. -/
def muQP : Q.Ring →+* P.Ring :=
  pairLift Q ((algebraMap _ P.Ring).comp (ψl c).hom) P.X
    (by rw [← eval₂_map, hf]; exact eval₂_X_f P)
    (by rw [← eval₂_map, hg]; exact isUnit_eval₂_X_g P)

lemma secZ_cond :
    Spec.map (CommRingCat.ofHom (muQP c Q P hf hg)) ≫ vq Q =
      (Spec.map (CommRingCat.ofHom (algebraMap _ P.Ring)) ≫ c.pt.isoSpec.inv) ≫ c.π.app l := by
  rw [← cancel_mono (D.obj l).isoSpec.hom, vq, Category.assoc, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    show (muQP c Q P hf hg).comp (algebraMap _ Q.Ring) = _ from pairLift_comp Q _ _ _ _,
    Category.assoc,
    Category.assoc, ← Scheme.isoSpec_hom_naturality, Iso.inv_hom_id_assoc, ← Spec.map_comp]
  rfl

/-- The section from the spectrum of the algebra of the pair over the apex to `Z`. -/
def secZ : Spec (CommRingCat.of P.Ring) ⟶ pullback (vq Q) (c.π.app l) :=
  pullback.lift _ _ (secZ_cond c Q P hf hg)

lemma secZ_snd_appTop :
    (pullback.snd (vq Q) (c.π.app l)).appTop ≫ (secZ c Q P hf hg).appTop =
      CommRingCat.ofHom (algebraMap _ P.Ring) ≫ (Scheme.ΓSpecIso (CommRingCat.of P.Ring)).inv := by
  rw [← Scheme.Hom.comp_appTop, secZ, pullback.lift_snd, Scheme.Hom.comp_appTop,
    isoSpec_inv_appTop', Scheme.ΓSpecIso_inv_naturality]
  rfl

lemma secZ_fst_appTop :
    (pullback.fst (vq Q) (c.π.app l)).appTop ≫ (secZ c Q P hf hg).appTop =
      (Scheme.ΓSpecIso (CommRingCat.of Q.Ring)).hom ≫ CommRingCat.ofHom (muQP c Q P hf hg) ≫
        (Scheme.ΓSpecIso (CommRingCat.of P.Ring)).inv := by
  rw [← Scheme.Hom.comp_appTop, secZ, pullback.lift_fst, Scheme.ΓSpecIso_inv_naturality,
    Iso.hom_inv_id_assoc]

lemma lamZ_secZ : CommRingCat.ofHom (lamZ c Q P hf hg) ≫ (secZ c Q P hf hg).appTop =
    (Scheme.ΓSpecIso (CommRingCat.of P.Ring)).inv := by
  apply CommRingCat.hom_ext
  refine ringHom_ext P ?_ ?_
  · have h := congrArg CommRingCat.Hom.hom (secZ_snd_appTop c Q P hf hg)
    rw [CommRingCat.hom_comp, CommRingCat.hom_comp] at h
    rw [CommRingCat.hom_comp, RingHom.comp_assoc, CommRingCat.hom_ofHom]
    erw [pairLift_comp]
    exact h
  · rw [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
    erw [pairLift_X]
    have h := congrArg (fun φ ↦ CommRingCat.Hom.hom φ
      ((Scheme.ΓSpecIso (CommRingCat.of Q.Ring)).inv Q.X)) (secZ_fst_appTop c Q P hf hg)
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h
    refine h.trans (congrArg _ ?_)
    change muQP c Q P hf hg ((Scheme.ΓSpecIso (CommRingCat.of Q.Ring)).hom
      ((Scheme.ΓSpecIso (CommRingCat.of Q.Ring)).inv Q.X)) = P.X
    rw [Iso.inv_hom_id_apply]
    exact pairLift_X Q _ _ _ _

lemma secZ_toP : secZ c Q P hf hg ≫ toP c Q P hf hg = 𝟙 _ := by
  rw [toP, ← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp,
    lamZ_secZ, toSpecΓ_SpecMap_ΓSpecIso_inv]

end Scheme

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ i, IsAffine (D.obj i)] {c : Cone D}

end WeilConjectures.Etale.ProLim


