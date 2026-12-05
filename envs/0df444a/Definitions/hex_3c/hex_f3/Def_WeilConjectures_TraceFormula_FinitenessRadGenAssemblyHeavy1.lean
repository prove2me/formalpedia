-- Prove2me | Definitions.hex_3c.hex_f3.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:31.813152+00:00
-- url     : https://prove2.me/theorems/3cf3ae08-51a3-5a52-9a33-fb78aadd63b8
-- title:
--   Nonemptiness of the chart of the cover
-- statement:
--   If a point of `XB` lies over the chart `cB` (in the open where $g'$ does not vanish), the affine chart `QB` of the cover is nonempty (`nonempty_QB_of_mem`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_cf.hex_c3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_XB
import Definitions.hex_4a.hex_a6.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssembly

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Nonemptiness of the chart of the cover -/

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

attribute [local instance] algPolyMap algC0 in

theorem nonempty_QB_of_mem (g' : B'[X])
    (hg' : (cB i j hij B') ⁻¹' Set.range (jB i0 B') = {x | g' ∉ x.asIdeal})
    (x : XB i0 p B') (hx : πB i0 p B' x ∈ Set.range (cB i j hij B')) :
    Nonempty (QB i0 p i j hij B0) := by
  obtain ⟨ι, -, hrange, -, -, -, -⟩ := WeilConjectures.TraceFormula.Finiteness.exists_chart_XB i0 p i j hij B0 B' g' hg'
  have hxι : x ∈ Set.range ι := by rw [hrange]; exact hx
  obtain ⟨y, -⟩ := hxι
  have : Nontrivial (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩
  have : Nontrivial (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))
      (Subtype.ext h)⟩⟩
  have : Nontrivial (C0 i0 p i j hij B0) :=
    (Algebra.TensorProduct.includeRight : C0 i0 p i j hij B0 →ₐ[B0[X]]
      B'[X] ⊗[B0[X]] C0 i0 p i j hij B0).toRingHom.domain_nontrivial
  obtain ⟨q⟩ : Nonempty (PrimeSpectrum (C0 i0 p i j hij B0)) := inferInstance
  exact ⟨(QB i0 p i j hij B0).isoSpec.inv q⟩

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

end WeilConjectures.TraceFormula.Finiteness


