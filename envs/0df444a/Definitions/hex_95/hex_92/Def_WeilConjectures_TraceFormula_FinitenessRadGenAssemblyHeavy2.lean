-- Prove2me | Definitions.hex_95.hex_92.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy2
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:38:50.197349+00:00
-- url     : https://prove2.me/theorems/95921acc-bd77-5a5d-8ed7-647b66af826f
-- title:
--   Generic goodness after a radicial extension
-- statement:
--   `radicialGenericHyp` proves `RadicialGenericHyp`: after a suitable Frobenius-twisted radicial extension, the normalized cover is smooth with étale boundary over the generic point.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_42.hex_d6.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_chart
import Theorems.hex_3d.hex_df.Thm_WeilConjectures_TraceFormula_Finiteness_exists_away_isIntegrallyClosed
import Theorems.hex_8d.hex_7f.Thm_WeilConjectures_TraceFormula_Finiteness_exists_e0_chart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Generic goodness after a radicial extension -/

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section ChartG1

attribute [local instance] ULift.algebra' Polynomial.algebra

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG1

section EtaleQuot

attribute [local instance] Polynomial.algebra

variable {R' K' N : Type} [CommRing R'] [IsDomain R'] [IsNoetherianRing R'] [Field K']
  [Algebra R' K'] [IsFractionRing R' K'] [CommRing N] [Algebra R'[X] N] [Algebra R' N]
  [IsScalarTower R' R'[X] N] [Algebra.FiniteType R' N]

end EtaleQuot

section ChartG2

attribute [local instance] ULift.algebra' Polynomial.algebra

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

variable (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG2

section GenEtale

attribute [local instance] Polynomial.algebra frobB algB0L' frobAlgebra isScalarTower_frob

variable (B0 : Type) [CommRing B0] [IsDomain B0] (e : ℕ) (C0 : Type) [CommRing C0]
  [Algebra B0[X] C0]

end GenEtale

section FinalChart

attribute [local instance] ULift.algebra' Polynomial.algebra algPolyMap algC0

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] [IsIntegral U']

end FinalChart

theorem radicialGenericHyp : RadicialGenericHyp := by
  intro K _ _ A _ _ _ _ D0 i0 _ _ _ U' p _ _ _
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨a3, ha3, -, hic⟩ := WeilConjectures.TraceFormula.Finiteness.exists_away_isIntegrallyClosed K A
  obtain ⟨a1, ha1, g1, hg1⟩ := WeilConjectures.TraceFormula.Finiteness.exists_away_chart A i0 0 1 (by decide)
  obtain ⟨a2, ha2, g2, hg2⟩ := WeilConjectures.TraceFormula.Finiteness.exists_away_chart A i0 1 0 (by decide)
  have hb : a1 * a2 ≠ 0 := mul_ne_zero ha1 ha2
  have ha : a1 * a2 * a3 ≠ 0 := mul_ne_zero hb ha3
  have : IsIntegrallyClosed (Localization.Away (a1 * a2 * a3)) := isIntegrallyClosed_away_mul ha3 hb
  have hu : ∀ (B : Type) [CommRing B] [Algebra A B], IsUnit (algebraMap A B (a1 * a2 * a3)) →
      IsUnit (algebraMap A B a1) ∧ IsUnit (algebraMap A B a2) := fun B _ _ h ↦ by
    rw [map_mul, map_mul] at h
    have h12 := isUnit_of_mul_isUnit_left h
    exact ⟨isUnit_of_mul_isUnit_left h12, isUnit_of_mul_isUnit_right h12⟩
  obtain ⟨e1, he1⟩ := WeilConjectures.TraceFormula.Finiteness.exists_e0_chart K i0 p 0 1 (by decide) ha g1
    (fun B _ _ h ↦ hg1 B (hu B h).1)
  obtain ⟨e2, he2⟩ := WeilConjectures.TraceFormula.Finiteness.exists_e0_chart K i0 p 1 0 (by decide) ha g2
    (fun B _ _ h ↦ hg2 B (hu B h).2)
  refine ⟨a1 * a2 * a3, ha, radicialDataFrob K A ha (max e1 e2), fun x hx ↦ ?_,
    ZB i0 p _, iZB i0 p _, inferInstance, range_iZB i0 p _, fun z hz ↦ ?_⟩
  · rcases P1.mem_range _ (πB i0 p _ x) with h | h
    · exact (he1 _ (le_max_left _ _)).1 x h hx
    · exact (he2 _ (le_max_right _ _)).1 x h hx
  · rcases P1.mem_range _ (πB i0 p _ (iZB i0 p _ z)) with h | h
    · exact (he1 _ (le_max_left _ _)).2 z h hz
    · exact (he2 _ (le_max_right _ _)).2 z h hz

end WeilConjectures.TraceFormula.Finiteness


