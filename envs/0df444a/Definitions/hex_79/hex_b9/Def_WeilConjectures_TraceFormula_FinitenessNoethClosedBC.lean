-- Prove2me | Definitions.hex_79.hex_b9.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedBC
-- name    : WeilConjectures_TraceFormula_FinitenessNoethClosedBC
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:46:06.024984+00:00
-- url     : https://prove2.me/theorems/79b95115-fe2e-570a-85e9-64e3b345a3f0
-- title:
--   Base change of the projective line along a closed subscheme
-- statement:
--   Lemmas on $\mathbb P^1$: morphisms into $\mathbb P^1_B$ are determined by their two projections (`P1_hom_ext`); base change maps compose (`bcMap_comp'`, `bcMap_π_assoc`); compatibility of the closed fibre over a strict henselization with base change (`yshIso_phiY`, `iP1_bcMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_44.hex_01.Def_WeilConjectures_TraceFormula_FinitenessNoethClosedRes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Base change of the projective line along a closed subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

lemma P1_hom_ext {T : Scheme.{0}} {B : Type} [CommRing B] {a b : T ⟶ P1 B}
    (h1 : a ≫ P1Over.toBase (ULift.{0} ℤ) B = b ≫ P1Over.toBase (ULift.{0} ℤ) B)
    (h2 : a ≫ P1.π B = b ≫ P1.π B) : a = b :=
  pullback.hom_ext h1 h2

lemma bcMap_π_assoc {B B' : Type} [CommRing B] [CommRing B'] [Algebra B B'] {Z : Scheme.{0}}
    (k : Spec (.of B) ⟶ Z) :
    P1.bcMap B B' ≫ P1.π B ≫ k = P1.π B' ≫ Spec.map (CommRingCat.ofHom (algebraMap B B')) ≫ k := by
  rw [← Category.assoc, P1.bcMap_π, Category.assoc]

lemma bcMap_comp' {R S T : Type} [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
    [Algebra S T] [Algebra R T] (h : (algebraMap S T).comp (algebraMap R S) = algebraMap R T) :
    P1.bcMap S T ≫ P1.bcMap R S = P1.bcMap R T := by
  apply P1_hom_ext
  · rw [Category.assoc, bcMap_toBase, bcMap_toBase, bcMap_toBase]
  · rw [Category.assoc, P1.bcMap_π, bcMap_π_assoc, P1.bcMap_π, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, h]

section Geom

variable {A A' : Type} [CommRing A] [CommRing A'] [Algebra A A']
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s' : Spec (.of Ω) ⟶ Spec (.of A'))

set_option maxHeartbeats 1600000 in

lemma yshIso_phiY :
    letI := (rho (gA A A') s').hom.toAlgebra
    (P1BaseChange.yshIso s').hom ≫ phiY (P1.isPullback_bcMap A A') s' =
      P1.bcMap (OSh (s' ≫ gA A A')) (OSh s') ≫ (P1BaseChange.yshIso (s' ≫ gA A A')).hom := by
  letI := (rho (gA A A') s').hom.toAlgebra
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc]
    erw [phiY_psh, P1BaseChange.yshIso_hom_psh]
    rw [← Category.assoc]
    erw [P1BaseChange.yshIso_hom_psh]
    apply P1_hom_ext
    · rw [Category.assoc, bcMap_toBase, bcMap_toBase, Category.assoc, bcMap_toBase,
        bcMap_toBase]
    · rw [Category.assoc, P1.bcMap_π, bcMap_π_assoc, Category.assoc, P1.bcMap_π, bcMap_π_assoc,
        ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
      congr 3
      exact (rho_comp_algebraMap s').symm
  · have h1 : (P1BaseChange.yshIso s').hom ≫ pullback.snd _ _ = P1.π (OSh s') :=
      (P1BaseChange.isPullback_tc s').isoPullback_hom_snd
    have h2 : (P1BaseChange.yshIso (s' ≫ gA A A')).hom ≫ pullback.snd _ _ =
        P1.π (OSh (s' ≫ gA A A')) :=
      (P1BaseChange.isPullback_tc (s' ≫ gA A A')).isoPullback_hom_snd
    rw [Category.assoc, Category.assoc, phiY_snd, ← Category.assoc, h1, h2]
    rw [P1.bcMap_π]
    congr 1

lemma iP1_bcMap :
    letI := (rho (gA A A') s').hom.toAlgebra
    letI := (kmap A s').toAlgebra
    ProperBaseChangeP1.iP1 (IsLocalRing.maximalIdeal (OSh s')) ≫
        P1.bcMap (OSh (s' ≫ gA A A')) (OSh s') =
      P1.bcMap (HigherDirectImage.Curve.kap (s' ≫ gA A A')) (HigherDirectImage.Curve.kap s') ≫
        ProperBaseChangeP1.iP1 (IsLocalRing.maximalIdeal (OSh (s' ≫ gA A A'))) := by
  letI := (rho (gA A A') s').hom.toAlgebra
  letI := (kmap A s').toAlgebra
  letI : Algebra (OSh (s' ≫ gA A A')) (HigherDirectImage.Curve.kap s') :=
    ((algebraMap (OSh s') (HigherDirectImage.Curve.kap s')).comp (rho (gA A A') s').hom).toAlgebra
  rw [ProperBaseChangeP1.iP1, ProperBaseChangeP1.iP1, bcMap_comp' rfl]
  exact (bcMap_comp' (IsLocalRing.ResidueField.map_comp_residue _)).symm

end Geom

section Iso

open ProLim CohPb

variable (K : Type) [Field K] [PerfectField K] {A A' : Type} [CommRing A] [CommRing A']
  [Algebra A A'] [Algebra K A] [Algebra.FiniteType K A]
  (hA : Function.Surjective (algebraMap A A'))

end Iso

end WeilConjectures.TraceFormula.Finiteness


