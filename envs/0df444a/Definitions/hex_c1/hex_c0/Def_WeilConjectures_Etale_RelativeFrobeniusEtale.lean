-- Prove2me | Definitions.hex_c1.hex_c0.Def_WeilConjectures_Etale_RelativeFrobeniusEtale
-- name    : WeilConjectures_Etale_RelativeFrobeniusEtale
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-27T21:00:50.363335+00:00
-- url     : https://prove2.me/theorems/c1c0c702-b1b4-4301-89cf-c118b54bc41d
-- title:
--   The $q$-power Frobenius over a finite field, and the relative Frobenius of an étale scheme is an isomorphism
-- statement:
--   Let $k$ be a finite field of characteristic $p$ with $q=\#k$ elements, and schemes over $\operatorname{Spec}k$ (universe $0$).
--
--   - The $q$-power Frobenius $\mathrm{Fr}_Z$ of a $k$-scheme $Z$ acts by $a\mapsto a^q$ on sections, on stalks and on residue fields; residue fields have characteristic $p$.
--   - $\mathrm{Fr}_Z$ is universally injective (its residue field extensions are purely inseparable). If $f\circ g$ is universally injective, so is $f$.
--   - **Relative Frobenius.** For $s:Y\to\operatorname{Spec}k$ and an étale $U\to Y$, $\mathrm{Fr}_U$ and $U\to Y$ induce a morphism $U\to U\times_{Y,\mathrm{Fr}_Y}Y$, and this morphism is an isomorphism (it is étale, universally injective, a monomorphism, and surjective).
--
--   This is the $k$-linear ($q$-power) variant of the absolute Frobenius used in the Baffling Theorem; the consequence on cohomology is not stated here.
--
--   **Formalization Note.** $\mathrm{Fr}$ is `FiniteFields.Schemes.qPowerFrobenius p Z 1`; a private lemma of that bundle (its action on sections) is opened in the file. $k$ lives in `Type`.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), proof of Theorem 3.3 (The Baffling Theorem, tag 03SN), pp. 2–3, for the absolute Frobenius. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.AlgebraicGeometry.Group.Abelian
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.AlgebraicGeometry.Scheme
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.SetTheory.Cardinal.Finite
import Definitions.hex_4f.hex_d3.Def_FiniteFields_Dwork_Foundations
import Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The $q$-power Frobenius over a finite field, and the relative Frobenius of an étale scheme is an isomorphism -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open private FiniteFields.Schemes.qPowerFrobenius_app from Definitions.hex_85.hex_23.Def_FiniteFields_Schemes_GeneralFrobenius

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The `q`-power Frobenius of a scheme over `Spec k`, `q` the cardinality of `k`. -/
abbrev Fr (Z : Over (Spec (.of k))) : Z.left ⟶ Z.left := FiniteFields.Schemes.qPowerFrobenius p Z 1

lemma Fr_app (Z : Over (Spec (.of k))) (U : Z.left.Opens) (a : Γ(Z.left, U)) :
    (Fr p Z).app U a = a ^ Nat.card k := by
  rw [FiniteFields.Schemes.qPowerFrobenius_app p Z 1 U a, pow_one]

lemma Fr_stalkMap (Z : Over (Spec (.of k))) (x : Z.left) (a : Z.left.presheaf.stalk x) :
    (Fr p Z).stalkMap x a = a ^ Nat.card k := by
  obtain ⟨U, hxU, s, rfl⟩ := Z.left.presheaf.exists_germ_eq a
  have := Scheme.Hom.germ_stalkMap_apply (Fr p Z) U x hxU s
  erw [this, Fr_app, map_pow]
  rfl

lemma Fr_residueFieldMap (Z : Over (Spec (.of k))) (x : Z.left) (a : Z.left.residueField x) :
    (Fr p Z).residueFieldMap x a = a ^ Nat.card k := by
  obtain ⟨b, rfl⟩ := Z.left.residue_surjective x a
  have := congrArg (fun φ ↦ φ.hom b) (Scheme.residue_residueFieldMap (Fr p Z) x)
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
  erw [this, Fr_stalkMap, map_pow]

/-- The ring homomorphism from `k` to the residue field at a point of a `k`-scheme. -/
def toResidue (Z : Over (Spec (.of k))) (x : Z.left) : k →+* Z.left.residueField x :=
  (Z.left.residue x).hom.comp ((Z.left.presheaf.germ ⊤ x trivial).hom.comp
    (Z.hom.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom))

omit [Finite k] [Fact p.Prime] in
lemma charP_residueField (Z : Over (Spec (.of k))) (x : Z.left) :
    CharP (Z.left.residueField x) p :=
  charP_of_injective_ringHom (toResidue Z x).injective p

theorem universallyInjective_Fr (Z : Over (Spec (.of k))) : UniversallyInjective (Fr p Z) := by
  apply ((tfae_universallyInjective (Fr p Z)).out 0 2).2
  refine ⟨fun x y h ↦ h, fun x ↦ ?_⟩
  letI := ((Fr p Z).residueFieldMap x).hom.toAlgebra
  have := charP_residueField p Z x
  have : CharP (Z.left.residueField ((Fr p Z) x)) p := charP_residueField p Z x
  have := Fintype.ofFinite k
  obtain ⟨e, -, he⟩ := FiniteField.card k p
  change IsPurelyInseparable _ _
  rw [isPurelyInseparable_iff_pow_mem _ p]
  intro a
  refine ⟨e, a, ?_⟩
  change (Fr p Z).residueFieldMap x a = _
  rw [Fr_residueFieldMap, Nat.card_eq_fintype_card, he]

lemma universallyInjective_of_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [UniversallyInjective (f ≫ g)] : UniversallyInjective f := by
  apply ((tfae_universallyInjective f).out 0 1).2
  intro K _ g₁ g₂ h
  have H : UniversallyInjective (f ≫ g) ↔ ∀ (K : Type) [Field K],
      Function.Injective (fun g' : Spec (.of K) ⟶ X ↦ g' ≫ f ≫ g) :=
    (tfae_universallyInjective (f ≫ g)).out 0 1
  apply H.1 ‹_› K
  simp only at h ⊢
  rw [← Category.assoc, h, Category.assoc]

variable {Y : Scheme.{0}} (s : Y ⟶ Spec (.of k))

/-- An étale `Y`-scheme, viewed as a `k`-scheme through `s : Y ⟶ Spec k`. -/
abbrev overK (U : Y.Etale) : Over (Spec (.of k)) := Over.mk (U.hom ≫ s)

lemma Fr_comm (U : Y.Etale) : Fr p (overK s U) ≫ U.hom = U.hom ≫ Fr p (Over.mk s) := by
  have := FiniteFields.Schemes.qPowerFrobenius_naturality p
    (Over.homMk U.hom rfl : overK s U ⟶ Over.mk s) 1
  exact congrArg CommaMorphism.left this

/-- The relative Frobenius `U ⟶ U ×_{Y, Fr} Y` of an étale `Y`-scheme `U`. -/
def relFrob (U : Y.Etale) : U.left ⟶ pullback U.hom (Fr p (Over.mk s)) :=
  pullback.lift (Fr p (overK s U)) U.hom (Fr_comm p s U)

@[reassoc (attr := simp)]
lemma relFrob_fst (U : Y.Etale) : relFrob p s U ≫ pullback.fst _ _ = Fr p (overK s U) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma relFrob_snd (U : Y.Etale) : relFrob p s U ≫ pullback.snd _ _ = U.hom :=
  pullback.lift_snd _ _ _

theorem isIso_relFrob (U : Y.Etale) : IsIso (relFrob p s U) := by
  have : Etale (relFrob p s U) := by
    have : Etale (relFrob p s U ≫ pullback.snd U.hom (Fr p (Over.mk s))) := by
      rw [relFrob_snd]; infer_instance
    exact Etale.of_comp _ (pullback.snd U.hom (Fr p (Over.mk s)))
  have hUI : UniversallyInjective (relFrob p s U) := by
    have : UniversallyInjective (relFrob p s U ≫ pullback.fst U.hom (Fr p (Over.mk s))) := by
      rw [relFrob_fst]; exact universallyInjective_Fr p _
    exact universallyInjective_of_comp _ (pullback.fst U.hom (Fr p (Over.mk s)))
  have : Mono (relFrob p s U) := by
    rw [← pullback.isIso_diagonal_iff]
    have : Surjective (pullback.diagonal (relFrob p s U)) :=
      (UniversallyInjective.iff_diagonal _).1 hUI
    rw [isIso_iff_isOpenImmersion_and_surjective]
    exact ⟨inferInstance, this⟩
  have : IsOpenImmersion (relFrob p s U) := IsOpenImmersion.of_flat_of_mono _
  have hsurj : Surjective (relFrob p s U) := by
    constructor
    intro z
    have : UniversallyInjective (pullback.fst U.hom (Fr p (Over.mk s))) :=
      MorphismProperty.pullback_fst (P := @UniversallyInjective) _ _ (universallyInjective_Fr p _)
    refine ⟨pullback.fst U.hom (Fr p (Over.mk s)) z, ?_⟩
    apply (pullback.fst U.hom (Fr p (Over.mk s))).injective
    rw [← Scheme.Hom.comp_apply, relFrob_fst]
    rfl
  rw [isIso_iff_isOpenImmersion_and_surjective]
  exact ⟨inferInstance, hsurj⟩

end WeilConjectures.Etale


