-- Prove2me | Definitions.hex_f4.hex_fb.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy5
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:53:52.646196+00:00
-- url     : https://prove2.me/theorems/f4fba586-eb69-53a0-883e-182e57aed0dd
-- title:
--   Elementary fibrations exist after a radicial extension
-- statement:
--   `radicialSmoothHyp` proves `RadicialSmoothHyp`, combining `radicialGenericHyp` with `radicialSmoothHyp_of_radicialGenericHyp` and `normalizationFiniteHyp`.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_4b.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataHeavy
import Definitions.hex_87.hex_78.Def_WeilConjectures_TraceFormula_FinitenessNormalRadHeavy
import Definitions.hex_95.hex_92.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Elementary fibrations exist after a radicial extension -/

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

theorem radicialSmoothHyp : RadicialSmoothHyp :=
  radicialSmoothHyp_of_radicialGenericHyp normalizationFiniteHyp radicialGenericHyp

end WeilConjectures.TraceFormula.Finiteness


