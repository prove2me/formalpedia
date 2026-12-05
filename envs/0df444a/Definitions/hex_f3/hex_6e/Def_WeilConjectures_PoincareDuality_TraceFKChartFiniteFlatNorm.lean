-- Prove2me | Definitions.hex_f3.hex_6e.Def_WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNorm
-- name    : WeilConjectures_PoincareDuality_TraceFKChartFiniteFlatNorm
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:09:20.429171+00:00
-- url     : https://prove2.me/theorems/f36e59e7-088c-5060-bf48-ee0c4350779b
-- title:
--   The norm of a finite flat algebra
-- statement:
--   For $S$ finite flat of finite presentation over $R$, `chartFiniteFlatNorm` $:S\to R$ is the norm, glued from the norms of the free localizations $S_{\mathfrak p}$ over $R_{\mathfrak p}$.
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
import Definitions.hex_2b.hex_0f.Def_WeilConjectures_PoincareDuality_TraceFKChartNormScalarOne

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The norm of a finite flat algebra -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open scoped TensorProduct

namespace WeilConjectures.PoincareDuality.TraceFK

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- Global sections of the structure sheaf of `Spec R`. -/
private abbrev GlobalRing (R : Type*) [CommRing R] :=
  (structureSheafInType R R).obj.obj (op (⊤ : Opens (PrimeSpectrum R)))

/-- `R` is the ring of global sections of `Spec R`. -/
private def sectionsEquiv (R : Type*) [CommRing R] : R ≃+* GlobalRing R :=
  RingEquiv.ofBijective (algebraMap R (GlobalRing R)) StructureSheaf.algebraMap_obj_top_bijective

/-- The norm, as a global section glued from the local norms. -/
private def normSection [Module.FinitePresentation R S] [Module.Flat R S] : S →* GlobalRing R where
  toFun x := ⟨_, chartNormAt_isLocallyFraction x⟩
  map_one' := by
    apply Subtype.ext
    funext p
    let q : PrimeSpectrum R := p.val
    have : q.asIdeal.IsPrime := q.isPrime
    change (chartRingLoc q.asIdeal.primeCompl).symm (chartNormAt q (1 : S)) = 1
    rw [chartRingLoc_symm_apply, chartNormAt, ← Algebra.TensorProduct.one_def, map_one, map_one]
  map_mul' x y := by
    apply Subtype.ext
    funext p
    let q : PrimeSpectrum R := p.val
    have : q.asIdeal.IsPrime := q.isPrime
    let e := chartRingLoc q.asIdeal.primeCompl
    change e.symm (chartNormAt q (x * y)) =
      e.symm (chartNormAt q x) * e.symm (chartNormAt q y)
    simp only [e, chartRingLoc_symm_apply, chartNormAt]
    rw [show (1 ⊗ₜ[R] (x * y) : Localization.AtPrime q.asIdeal ⊗[R] S) =
      (1 ⊗ₜ[R] x) * (1 ⊗ₜ[R] y) by rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
      map_mul, map_mul]

/-- The norm `S ⟶ R` of a finite flat algebra of finite presentation. -/
def chartFiniteFlatNorm [Module.FinitePresentation R S] [Module.Flat R S] : S →* R :=
  (sectionsEquiv R).symm.toMonoidHom.comp normSection

theorem chartFiniteFlatNorm_atPrime [Module.FinitePresentation R S] [Module.Flat R S]
    (p : PrimeSpectrum R) (x : S) :
    algebraMap R (Localization.AtPrime p.asIdeal) (chartFiniteFlatNorm x) = chartNormAt p x := by
  let q : (⊤ : Opens (PrimeSpectrum R)) := ⟨p, trivial⟩
  have h : sectionsEquiv R (chartFiniteFlatNorm x) = normSection x :=
    (sectionsEquiv R).apply_symm_apply _
  have hq := congrArg (fun (a : GlobalRing R) ↦ a.val q) h
  change LocalizedModule.mk (chartFiniteFlatNorm x) (1 : p.asIdeal.primeCompl) =
    (chartRingLoc p.asIdeal.primeCompl).symm (chartNormAt p x) at hq
  exact (IsLocalization.mk'_one (Localization.AtPrime p.asIdeal) (chartFiniteFlatNorm x)).symm.trans
    ((chartRingLoc_mk _ _ _).symm.trans
      ((congrArg (chartRingLoc p.asIdeal.primeCompl) hq).trans (LinearEquiv.apply_symm_apply _ _)))

end WeilConjectures.PoincareDuality.TraceFK


