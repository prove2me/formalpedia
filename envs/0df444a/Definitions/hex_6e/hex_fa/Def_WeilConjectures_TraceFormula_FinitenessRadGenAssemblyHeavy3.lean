-- Prove2me | Definitions.hex_6e.hex_fa.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
-- name    : WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:02:50.955405+00:00
-- url     : https://prove2.me/theorems/6efa5c7e-48c4-5ac2-a68a-4b67fa275b9a
-- title:
--   Étaleness of the boundary on a chart
-- statement:
--   On the chart of `XB` over `cB`, formal étaleness of the generic boundary quotient gives étaleness of the boundary near generic points (`etale_boundary_chart`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_cf.hex_c3.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_XB
import Theorems.hex_c0.hex_96.Thm_WeilConjectures_TraceFormula_Finiteness_exists_chart_vanishingIdeal
import Theorems.hex_6f.hex_26.Thm_WeilConjectures_TraceFormula_Finiteness_exists_etale_quotient_chart

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étaleness of the boundary on a chart -/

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

theorem etale_boundary_chart (g' : B'[X])
    (hg' : (cB i j hij B') ⁻¹' Set.range (jB i0 B') = {x | g' ∉ x.asIdeal})
    (hπ : IsFinite (πB i0 p B'))
    (het : Algebra.FormallyEtale K' ((K'[X] ⊗[B'[X]]
      integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) ⧸ genBoundary K'
        (N := integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) g'))
    (z : ZB i0 p B') (hz : πB i0 p B' (iZB i0 p B' z) ∈ Set.range (cB i j hij B'))
    (hgen : ((iZB i0 p B' ≫ hB i0 p B').base z).asIdeal = ⊥) :
    ∃ V : (ZB i0 p B').Opens, z ∈ V ∧ Etale (V.ι ≫ iZB i0 p B' ≫ hB i0 p B') := by
  obtain ⟨ι, hιo, hrange, hcomp, hpre, hfin, -⟩ := WeilConjectures.TraceFormula.Finiteness.exists_chart_XB i0 p i j hij B0 B' g' hg'
  have : Module.Finite B'[X] (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) :=
    RingHom.finite_algebraMap.mp (hfin hπ)
  have : Algebra.FiniteType B' (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) :=
    Algebra.FiniteType.trans (S := B'[X]) inferInstance inferInstance
  have hS : ι ⁻¹' (boundaryB i0 p B' : Set (XB i0 p B')) = {x | algebraMap B'[X]
      (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)) g' ∈ x.asIdeal} := by
    change ι ⁻¹' (Set.range (toNormB i0 p B'))ᶜ = _
    rw [Set.preimage_compl, hpre]
    ext x
    simp
  obtain ⟨κ, hκo, hκ, hκr⟩ := WeilConjectures.TraceFormula.Finiteness.exists_chart_vanishingIdeal ι (boundaryB i0 p B') _ hS
  have hzκ : z ∈ Set.range κ := by
    rw [hκr, Set.mem_preimage, hrange]
    exact hz
  obtain ⟨y, rfl⟩ := hzκ
  have hι : ι ≫ hB i0 p B' = Spec.map (CommRingCat.ofHom (algebraMap B'
      (integralClosure B'[X] (B'[X] ⊗[B0[X]] C0 i0 p i j hij B0)))) := by
    rw [hB, reassoc_of% hcomp, cB, P1.π, chartι_π, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have hκ' : κ ≫ iZB i0 p B' ≫ hB i0 p B' = Spec.map (CommRingCat.ofHom (algebraMap B' _)) := by
    rw [reassoc_of% hκ, hι, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  have h1 : (iZB i0 p B' ≫ hB i0 p B') (κ y) =
      Spec.map (CommRingCat.ofHom (algebraMap B' _)) y := by
    rw [← hκ']
    simp only [Scheme.Hom.comp_apply]
  have hy : y.asIdeal.comap (algebraMap B' _) = ⊥ := by
    rw [← hgen, h1]
    rfl
  obtain ⟨r, hr, H⟩ := WeilConjectures.TraceFormula.Finiteness.exists_etale_quotient_chart (K' := K') g' het _ rfl y.asIdeal hy
  exact exists_etale_of_chart (iZB i0 p B' ≫ hB i0 p B') κ hκ' y r hr H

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


