-- Prove2me | Definitions.hex_82.hex_ae.Def_WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNormBaseChange
-- name    : WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNormBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:43:49.853714+00:00
-- url     : https://prove2.me/theorems/82ae52e8-409e-53b9-8e20-a0eac8a50707
-- title:
--   The norm commutes with base change
-- statement:
--   The norm of a finite flat algebra is invariant under isomorphism and commutes with base change.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalProperties.Submodule
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_f3.hex_6e.Def_WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNorm

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm commutes with base change -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

private theorem eq_of_atPrime {A : Type*} [CommRing A] {x y : A}
    (h : ∀ q : PrimeSpectrum A, algebraMap A (Localization.AtPrime q.asIdeal) x =
      algebraMap A (Localization.AtPrime q.asIdeal) y) : x = y :=
  Module.eq_of_localization_maximal
    (fun (P : Ideal A) _ ↦ Localization.AtPrime P)
    (fun (P : Ideal A) _ ↦ Algebra.linearMap A (Localization.AtPrime P))
    x y (fun P _ ↦ h ⟨P, inferInstance⟩)

theorem chartFiniteFlatNorm_algEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Module.FinitePresentation R S] [Module.FinitePresentation R T]
    [Module.Flat R S] [Module.Flat R T] (e : S ≃ₐ[R] T) (x : S) :
    chartFiniteFlatNorm (R := R) (e x) = chartFiniteFlatNorm (R := R) x := by
  apply eq_of_atPrime
  intro p
  rw [chartFiniteFlatNorm_atPrime, chartFiniteFlatNorm_atPrime, chartNormAt, chartNormAt]
  let A := Localization.AtPrime p.asIdeal
  let e' : A ⊗[R] S ≃ₐ[A] A ⊗[R] T := Algebra.TensorProduct.congr (.refl : A ≃ₐ[A] A) e
  have he : e' (1 ⊗ₜ[R] x) = 1 ⊗ₜ[R] e x := by simp [e']
  exact (congrArg (Algebra.norm A) he.symm).trans
    (Algebra.norm_eq_of_algEquiv e' (1 ⊗ₜ[R] x))

theorem chartFiniteFlatNorm_baseChange {R S A : Type*} [CommRing R] [CommRing S] [CommRing A]
    [Algebra R S] [Algebra R A] [Module.FinitePresentation R S] [Module.Flat R S] (x : S) :
    chartFiniteFlatNorm (1 ⊗ₜ[R] x : A ⊗[R] S) = algebraMap R A (chartFiniteFlatNorm x) := by
  apply eq_of_atPrime
  intro q
  let p := q.comap (algebraMap R A)
  let P := Localization.AtPrime p.asIdeal
  let Q := Localization.AtPrime q.asIdeal
  let : q.asIdeal.LiesOver p.asIdeal := ⟨rfl⟩
  let : Algebra P Q := Localization.AtPrime.algebraOfLiesOver p.asIdeal q.asIdeal
  have : Localization.AtPrime.IsLiesOverAlgebra p.asIdeal q.asIdeal := inferInstance
  have : IsScalarTower R P Q := inferInstance
  have hfree : Module.Free P (P ⊗[R] S) := Module.free_of_flat_of_isLocalRing
  rw [chartFiniteFlatNorm_atPrime]
  change Algebra.norm Q (1 ⊗ₜ[A] (1 ⊗ₜ[R] x) : Q ⊗[A] (A ⊗[R] S)) =
    algebraMap A Q (algebraMap R A (chartFiniteFlatNorm x))
  let e := Algebra.TensorProduct.cancelBaseChange R A Q Q S
  have he : e (1 ⊗ₜ[A] (1 ⊗ₜ[R] x)) = (1 ⊗ₜ[R] x : Q ⊗[R] S) := by simp [e]
  have hP : Algebra.norm P (1 ⊗ₜ[R] x : P ⊗[R] S) =
      algebraMap R P (chartFiniteFlatNorm x) := (chartFiniteFlatNorm_atPrime p x).symm
  rw [← Algebra.norm_eq_of_algEquiv e (1 ⊗ₜ[A] (1 ⊗ₜ[R] x)), he,
    chartNorm_tower (A := P), hP]
  exact (IsScalarTower.algebraMap_apply R P Q _).symm.trans
    (IsScalarTower.algebraMap_apply R A Q _)

end WeilConjectures.PoincareDuality.TraceFK


