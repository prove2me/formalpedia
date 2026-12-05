-- Prove2me | Definitions.hex_2c.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:45:46.520961+00:00
-- url     : https://prove2.me/theorems/2cd503e6-1a0e-5de2-ab04-b68e68ce5b11
-- title:
--   Relative smoothness on a chart
-- statement:
--   On the chart of `XB` over `cB`, smoothness of the generic fibre of the integral closure gives an open neighbourhood smooth of relative dimension 1 around generic points (`smoothOfRelDim_chart`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_cf.hex_c3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_XB
import Theorems.hex_41.hex_0d.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isIntegral_tensor
import Theorems.hex_19.hex_e2.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isStandardSmooth_one_chart
import Definitions.hex_4a.hex_a6.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssembly

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative smoothness on a chart -/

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

attribute [local instance] algPolyMap algC0 in

theorem smoothOfRelDim_chart (g' : B'[X])
    (hg' : (cB i j hij B') ⁻¹' Set.range (jB i0 B') = {x | g' ∉ x.asIdeal})
    (g0 : B0[X]) (hu : IsUnit (algebraMap B0[X] (C0 i0 p i j hij B0) g0))
    (hi : ∀ c : C0 i0 p i j hij B0, ∃ n : ℕ,
      IsIntegral B0[X] (algebraMap B0[X] (C0 i0 p i j hij B0) g0 ^ n * c))
    [Algebra.Etale B0[X] (C0 i0 p i j hij B0)]
    (hπ : IsFinite (πB i0 p B')) (hU : AlgebraicGeometry.IsIntegral (U'B i0 p B'))
    (hsm : Algebra.Smooth K' (K'[X] ⊗[B'[X]]
      integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)))
    (x : XB i0 p B') (hx : πB i0 p B' x ∈ Set.range (cB i j hij B'))
    (hgen : ((hB i0 p B').base x).asIdeal = ⊥) :
    ∃ V : (XB i0 p B').Opens, x ∈ V ∧ SmoothOfRelativeDimension 1 (V.ι ≫ hB i0 p B') := by
  obtain ⟨ι, hιo, hrange, hcomp, _hpre, hfin, hdom⟩ := WeilConjectures.TraceFormula.Finiteness.exists_chart_XB i0 p i j hij B0 B' g' hg'
  have hxι : x ∈ Set.range ι := by rw [hrange]; exact hx
  obtain ⟨y, rfl⟩ := hxι
  have : Nontrivial (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) :=
    PrimeSpectrum.nonempty_iff_nontrivial.mp ⟨y⟩
  have : Nontrivial (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0) :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (α := integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))
      (Subtype.ext h)⟩⟩
  have : IsDomain (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0) := hdom hU inferInstance
  have hfin' := hfin hπ
  have : Module.Finite B'[X] (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) :=
    RingHom.finite_algebraMap.mp hfin'
  have : Algebra.FiniteType B' (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) :=
    Algebra.FiniteType.trans (S := B'[X]) inferInstance inferInstance
  have : Algebra.FinitePresentation B'
      (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) :=
    (Algebra.FinitePresentation.of_finiteType (R := B')
      (A := integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))).mp inferInstance
  have hgi := WeilConjectures.TraceFormula.Finiteness.exists_isIntegral_tensor (A := B'[X]) g0 hi
  have hg0 : algebraMap B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0) (algebraMap B0[X] B'[X] g0)
      ≠ 0 := by
    rw [← IsScalarTower.algebraMap_apply,
      ← (Algebra.TensorProduct.includeRight : C0 i0 p i j hij B0 →ₐ[B0[X]] _).commutes]
    exact (hu.map _).ne_zero
  have hι : ι ≫ hB i0 p B' = Spec.map (CommRingCat.ofHom (algebraMap B'
      (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)))) := by
    rw [hB, reassoc_of% hcomp, cB, P1.π, chartι_π, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hy : y.asIdeal.comap (algebraMap B'
      (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0))) = ⊥ := by
    rw [← hgen, ← Scheme.Hom.comp_apply, hι]
    rfl
  obtain ⟨r, hr, H⟩ := WeilConjectures.TraceFormula.Finiteness.exists_isStandardSmooth_one_chart (K' := K') _ hgi hg0 hsm y.asIdeal hy
  exact exists_smoothOfRelDim_of_chart (hB i0 p B') ι hι y r hr H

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

end WeilConjectures.TraceFormula.Finiteness


