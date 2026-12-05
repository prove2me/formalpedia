-- Prove2me | Definitions.hex_44.hex_01.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedRes
-- name    : WeilConjectures_TraceFormula_FinitenessNoethClosedRes
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:34:34.619391+00:00
-- url     : https://prove2.me/theorems/4401a169-11f9-596d-b66f-fdf129d98f2d
-- title:
--   Strict henselizations along a ring map
-- statement:
--   For $g:X'\to X$ and a geometric point $s'$ of $X'$: `rho g s'` (local, instance) between strict henselizations; `gA A A'` $=\operatorname{Spec}A'\to\operatorname{Spec}A$, `kmap` the induced map of residue fields, compatible with `phiKap`; these residue fields are separably closed (instance).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_a1.Def_WeilConjectures_TraceFormula_FinitenessNoethGeneric

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Strict henselizations along a ring map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Polynomial

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Local

variable {X X' : Scheme.{0}} (g : X' ⟶ X) {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

lemma rho_shToΩ : rho g s' ≫ shToΩ s' = shToΩ (s' ≫ g) := by
  apply colimit.hom_ext
  intro V
  rw [← Category.assoc, ι_rho]
  simp only [Category.assoc]
  erw [ι_shToΩ, ι_shToΩ]
  rw [evalAt, evalAt, appTop_comp_assoc]
  congr 2
  exact pullback.lift_fst _ _ _

/-- The map of strict henselizations `rho g s'` is local. Registered as an instance. -/
instance isLocalHom_rho : IsLocalHom (rho g s').hom := by
  refine ⟨fun x hx ↦ ?_⟩
  rw [shToΩ_isUnit_iff] at hx ⊢
  rwa [← CommRingCat.comp_apply, rho_shToΩ] at hx

end Local

section Ring

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

/-- The morphism `Spec A' ⟶ Spec A` of an `A`-algebra `A'`. -/
abbrev gA (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] :
    Spec (.of A') ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A A'))

lemma rho_comp_algebraMap :
    (rho (gA A A') s').hom.comp (algebraMap A (OSh (s' ≫ gA A A'))) =
      (algebraMap A' (OSh s')).comp (algebraMap A A') := by
  have h := psi_tc (gA A A') s'
  rw [← P1BaseChange.specMap_algebraMap_OSh (s' ≫ gA A A'),
    ← P1BaseChange.specMap_algebraMap_OSh s'] at h
  unfold ShStalk.psi at h
  rw [← Spec.map_comp, ← Spec.map_comp] at h
  have h' := congrArg CommRingCat.Hom.hom (Spec.map_injective h)
  simpa using h'

variable (A) in

/-- The map of residue fields of the strict henselizations at `s' ≫ gA` and at `s'`. -/
abbrev kmap : HigherDirectImage.Curve.kap (s' ≫ gA A A') →+* HigherDirectImage.Curve.kap s' :=
  IsLocalRing.ResidueField.map (rho (gA A A') s').hom

lemma kmap_comp_phiKap :
    (kmap A s').comp (HigherDirectImage.Curve.phiKap (s' ≫ gA A A')) =
      (HigherDirectImage.Curve.phiKap s').comp (algebraMap A A') := by
  ext a
  change IsLocalRing.ResidueField.map (rho (gA A A') s').hom
      (IsLocalRing.residue _ (algebraMap A (OSh (s' ≫ gA A A')) a)) =
    IsLocalRing.residue _ (algebraMap A' (OSh s') (algebraMap A A' a))
  rw [IsLocalRing.ResidueField.map_residue]
  congr 1
  exact congrArg (fun φ : A →+* OSh s' ↦ φ a) (rho_comp_algebraMap s')

end Ring

section Res

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

/-- The residue field of the strict henselization at a separably closed point is separably closed. Registered as an instance. -/
instance instIsSepClosedKap (s : Spec (.of Ω) ⟶ Spec (.of A)) : IsSepClosed (HigherDirectImage.Curve.kap s) :=
  inferInstanceAs (IsSepClosed (IsLocalRing.ResidueField (OSh s)))

end Res

end WeilConjectures.TraceFormula.Finiteness


