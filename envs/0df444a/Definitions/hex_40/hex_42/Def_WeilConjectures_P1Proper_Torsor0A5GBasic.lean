-- Prove2me | Definitions.hex_40.hex_42.Def_WeilConjectures_P1Proper_Torsor0A5GBasic
-- name    : WeilConjectures_P1Proper_Torsor0A5GBasic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:51.850159+00:00
-- url     : https://prove2.me/theorems/4042a653-2817-5ff0-bf35-141f0100d6d4
-- title:
--   Finite étale torsors under a finite abelian group, base change, and points of the closed fibre
-- statement:
--   - `FEtTorsor X M`: a finite étale surjective $p:E\to X$ with an action of the abelian group $M$ by automorphisms over $X$ ($act(0)=1$, $act(m+n)=act(m)act(n)$), free on nonempty test schemes and transitive on the fibres over connected test schemes. `pullback`: its base change along $g:Y\to X$, with action `pbAct`, cartesian over $X$.
--   - For a local ring $A$ and $f:X\to\operatorname{Spec}A$: `ptOf y` is the point $\operatorname{Spec}\kappa(y)\to Y$ (its spectrum is nonempty and connected, instances); a nonempty closed subset of a scheme universally closed over $A$ meets the closed fibre; `liftFibre` lifts a map to $U$ over the closed point to the fibre of $U\to X$.
-- source:
--   Auxiliary material of this formalization (algebraic geometry (torsors)), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite étale torsors under a finite abelian group, base change, and points of the closed fibre -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.Torsor0A5G

open FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u v

/-- A finite étale `M`-torsor over `X`. -/
structure FEtTorsor (X : Scheme.{u}) (M : Type v) [AddCommGroup M] where

  E : Scheme.{u}

  p : E ⟶ X
  isFinite_p : IsFinite p
  etale_p : AlgebraicGeometry.Etale p

  act : M → (E ⟶ E)
  act_p : ∀ m, act m ≫ p = p
  act_zero : act 0 = 𝟙 E
  act_add : ∀ m n, act (m + n) = act m ≫ act n
  surj : Function.Surjective p.base

  free : ∀ (T : Scheme.{u}) (_ : Nonempty T) (x : T ⟶ E) (m : M), x ≫ act m = x → m = 0

  trans : ∀ (T : Scheme.{u}) (_ : ConnectedSpace T) (x y : T ⟶ E), x ≫ p = y ≫ p →
    ∃ m, y = x ≫ act m

attribute [instance] FEtTorsor.isFinite_p FEtTorsor.etale_p
attribute [reassoc (attr := simp)] FEtTorsor.act_p

namespace FEtTorsor

variable {X Y : Scheme.{u}} {M : Type v} [AddCommGroup M] (P : FEtTorsor X M) (g : Y ⟶ X)

/-- The action of `M` on the base change of a torsor. -/
abbrev pbAct (m : M) : pullback P.p g ⟶ pullback P.p g :=
  pullback.map P.p g P.p g (P.act m) (𝟙 Y) (𝟙 X) (by simp) (by simp)

@[reassoc (attr := simp)]
lemma pbAct_fst (m : M) : P.pbAct g m ≫ pullback.fst P.p g = pullback.fst P.p g ≫ P.act m := by
  simp [pbAct]

@[reassoc (attr := simp)]
lemma pbAct_snd (m : M) : P.pbAct g m ≫ pullback.snd P.p g = pullback.snd P.p g := by
  simp [pbAct]

/-- The base change of a finite étale torsor. -/
def pullback : FEtTorsor Y M where
  E := Limits.pullback P.p g
  p := Limits.pullback.snd P.p g
  isFinite_p := MorphismProperty.pullback_snd _ _ P.isFinite_p
  etale_p := MorphismProperty.pullback_snd _ _ P.etale_p
  act := P.pbAct g
  act_p m := P.pbAct_snd g m
  act_zero := by
    apply Limits.pullback.hom_ext <;> simp [P.act_zero]
  act_add m n := by
    apply Limits.pullback.hom_ext <;> simp [P.act_add]
  surj := by
    have : Surjective P.p := ⟨P.surj⟩
    exact (MorphismProperty.pullback_snd (P := @Surjective) _ _ this).surj
  free T hT x m hx := P.free T hT (x ≫ Limits.pullback.fst P.p g) m (by
    rw [Category.assoc, ← P.pbAct_fst g m, ← Category.assoc, hx])
  trans T hT x y hxy := by
    obtain ⟨m, hm⟩ := P.trans T hT (x ≫ Limits.pullback.fst P.p g) (y ≫ Limits.pullback.fst P.p g)
      (by simp only [Category.assoc, Limits.pullback.condition, reassoc_of% hxy])
    refine ⟨m, Limits.pullback.hom_ext ?_ ?_⟩
    · simp [hm]
    · simp [hxy]

lemma pullback_E : (P.pullback g).E = Limits.pullback P.p g := rfl

lemma pullback_p : (P.pullback g).p = Limits.pullback.snd P.p g := rfl

lemma pullback_act (m : M) : (P.pullback g).act m = P.pbAct g m := rfl

lemma isPullback_pullback :
    IsPullback (Limits.pullback.fst P.p g) (P.pullback g).p P.p g :=
  IsPullback.of_hasPullback _ _

lemma act_pullback_fst (m : M) :
    (P.pullback g).act m ≫ Limits.pullback.fst P.p g = Limits.pullback.fst P.p g ≫ P.act m :=
  P.pbAct_fst g m

end FEtTorsor

variable {A : Type u} [CommRing A] [IsLocalRing A]

lemma ικ_base (y : Spec (CommRingCat.of (IsLocalRing.ResidueField A))) :
    (ικ A).base y = IsLocalRing.closedPoint A := by
  have : y = IsLocalRing.closedPoint (IsLocalRing.ResidueField A) := Subsingleton.elim _ _
  subst this
  exact IsLocalRing.comap_closedPoint (IsLocalRing.residue A)

theorem exists_fibre_mem {Y : Scheme.{u}} (g : Y ⟶ Spec (CommRingCat.of A)) [UniversallyClosed g]
    (Z : Set Y) (hZ : IsClosed Z) (hne : Z.Nonempty) : ∃ w : fibre g, (fibreι g).base w ∈ Z := by
  obtain ⟨z, hz⟩ := hne
  have hC : IsClosed (g.base '' Z) := g.isClosedMap _ hZ
  have hmem : IsLocalRing.closedPoint A ∈ g.base '' Z :=
    (IsLocalRing.specializes_closedPoint (R := A) (g.base z)).mem_closed hC ⟨z, hz, rfl⟩
  obtain ⟨z', hz', hgz'⟩ := hmem
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := g) (g := ικ A) z'
    (IsLocalRing.closedPoint (IsLocalRing.ResidueField A)) (by rw [hgz', ικ_base])
  exact ⟨w, by rw [hw]; exact hz'⟩

/-- The point `Spec κ(y) ⟶ Y`. -/
abbrev ptOf {Y : Scheme.{u}} (y : Y) : Spec (Y.residueField y) ⟶ Y := Y.fromSpecResidueField y

/-- The spectrum of a residue field is nonempty. -/
instance nonempty_spec_residueField {Y : Scheme.{u}} (y : Y) : Nonempty (Spec (Y.residueField y)) := inferInstance

/-- The spectrum of a residue field is connected. -/
instance connectedSpace_spec_residueField {Y : Scheme.{u}} (y : Y) : ConnectedSpace (Spec (Y.residueField y)) := inferInstance

lemma ptOf_base {Y : Scheme.{u}} (y : Y) (t : Spec (Y.residueField y)) : (ptOf y).base t = y := by
  have : t = IsLocalRing.closedPoint (Y.residueField y) := Subsingleton.elim _ _
  subst this
  exact Y.fromSpecResidueField_apply y _

variable {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of A))

/-- A map to `U` over the closed point, as a map to the closed fibre of `U ⟶ X`. -/
abbrev liftFibre {U T : Scheme.{u}} (p : U ⟶ X) (x : T ⟶ U) (k : T ⟶ Spec (CommRingCat.of
    (IsLocalRing.ResidueField A))) (hk : x ≫ p ≫ f = k ≫ ικ A) : T ⟶ pullback p (fibreι f) :=
  pullback.lift x (pullback.lift (x ≫ p) k (by simpa using hk)) (by simp)

@[reassoc (attr := simp)]
lemma liftFibre_fst {U T : Scheme.{u}} (p : U ⟶ X) (x : T ⟶ U) (k) (hk : x ≫ p ≫ f = k ≫ ικ A) :
    liftFibre f p x k hk ≫ pullback.fst p (fibreι f) = x := by simp [liftFibre]

@[reassoc (attr := simp)]
lemma liftFibre_snd {U T : Scheme.{u}} (p : U ⟶ X) (x : T ⟶ U) (k) (hk : x ≫ p ≫ f = k ≫ ικ A) :
    liftFibre f p x k hk ≫ fibreMap f p = pullback.lift (x ≫ p) k (by simpa using hk) := by
  simp [liftFibre, fibreMap]

end WeilConjectures.P1Proper.Torsor0A5G


