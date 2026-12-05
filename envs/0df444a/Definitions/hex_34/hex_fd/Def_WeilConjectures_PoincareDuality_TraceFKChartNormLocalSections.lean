-- Prove2me | Definitions.hex_34.hex_fd.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalSections
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormLocalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:58.267711+00:00
-- url     : https://prove2.me/theorems/34fdfbf5-7e83-5780-a632-0e2454774a38
-- title:
--   Local norms as sections of the structure sheaf
-- statement:
--   `chartNormAt p x`: the norm of $x$ over $R_{\mathfrak p}$; these local norms form a section of the structure sheaf.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.AlgebraicGeometry.StructureSheaf
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.KrullDimension.Zero
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Norm.Defs
import Definitions.hex_4c.hex_98.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local norms as sections of the structure sheaf -/

noncomputable section

open AlgebraicGeometry Opposite CategoryTheory TopologicalSpace
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The norm of `x` over the localization at `p`. -/
def chartNormAt (p : PrimeSpectrum R) (x : S) : Localization.AtPrime p.asIdeal :=
  Algebra.norm (Localization.AtPrime p.asIdeal) (1 ⊗ₜ[R] x : Localization.AtPrime p.asIdeal ⊗[R] S)

/-- The localized module `P⁻¹R` as the localization `P⁻¹R`. -/
def chartRingLoc (P : Submonoid R) : LocalizedModule P R ≃ₗ[Localization P] Localization P :=
  (LocalizedModule.equivTensorProduct P R).trans (TensorProduct.AlgebraTensorModule.rid R _ _)

@[simp]
theorem chartRingLoc_mk (P : Submonoid R) (a : R) (b : P) :
    chartRingLoc P (LocalizedModule.mk a b) = IsLocalization.mk' (Localization P) a b := by
  simp only [chartRingLoc, LinearEquiv.trans_apply, LocalizedModule.equivTensorProduct_apply_mk,
    TensorProduct.AlgebraTensorModule.rid_tmul, Localization.mk_eq_mk'_apply,
    IsLocalization.smul_mk'_one]

set_option backward.isDefEq.respectTransparency.types false in

theorem chartNormAt_isLocallyFraction [Module.FinitePresentation R S] [Module.Flat R S] (x : S) :
    (StructureSheaf.isLocallyFraction R R).pred
      (U := (⊤ : Opens (PrimeSpectrum R)))
      (fun p ↦ (chartRingLoc p.1.asIdeal.primeCompl).symm (chartNormAt p.1 x)) := by
  intro p
  obtain ⟨s, hs, hfree⟩ := exists_basicOpen_free_norm (S := S) p.val
  let A := Localization.Away s
  let z := Algebra.norm A (1 ⊗ₜ[R] x : A ⊗[R] S)
  obtain ⟨⟨a, b⟩, hz⟩ := IsLocalization.mk'_surjective (.powers s) z
  refine ⟨PrimeSpectrum.basicOpen s, hs, homOfLE le_top, a, b.val, fun q ↦ ?_⟩
  let P := q.val.asIdeal.primeCompl
  let B := Localization.AtPrime q.val.asIdeal
  have hle : Submonoid.powers s ≤ P := Submonoid.powers_le.mpr q.property
  let : Algebra A B := IsLocalization.localizationAlgebraOfSubmonoidLe A B (.powers s) P hle
  have : IsScalarTower R A B :=
    IsLocalization.localization_isScalarTower_of_submonoid_le A B (.powers s) P hle
  refine ⟨hle b.property, (chartRingLoc P).injective ?_⟩
  change (chartRingLoc P) ((chartRingLoc P).symm (chartNormAt q.val x)) =
    (chartRingLoc P) (LocalizedModule.mk a ⟨b.val, hle b.property⟩)
  rw [LinearEquiv.apply_symm_apply, chartRingLoc_mk]
  change chartNormAt q.val x = IsLocalization.mk' B a ⟨b.val, hle b.property⟩
  rw [chartNormAt, chartNorm_tower (A := A)]
  change algebraMap A B z = _
  change IsLocalization.mk' A a b = z at hz
  rw [← hz]
  exact IsLocalization.lift_mk' (S := A) (g := algebraMap R B)
    (fun y : Submonoid.powers s ↦ IsLocalization.map_units B (⟨y.val, hle y.property⟩ : P)) a b

end WeilConjectures.PoincareDuality.TraceFK


