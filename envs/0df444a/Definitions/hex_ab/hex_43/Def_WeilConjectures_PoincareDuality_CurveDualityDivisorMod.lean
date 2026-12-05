-- Prove2me | Definitions.hex_ab.hex_43.Def_WeilConjectures_PoincareDuality_CurveDualityDivisorMod
-- name    : WeilConjectures_PoincareDuality_CurveDualityDivisorMod
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:24:43.461595+00:00
-- url     : https://prove2.me/theorems/ab4320f5-ab93-5db2-923a-2e6fa3728e46
-- title:
--   Divisors modulo n and their degrees
-- statement:
--   `residues P n`: reduction of divisors modulo $n$ (surjective, with kernel $n$ times divisors); `sumCoeffs`: the degree; `ordersMod n`: divisors of units modulo $n$-th powers, as divisors modulo $n$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_09.Def_WeilConjectures_PoincareDuality_CurveDualityCurveKummer

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Divisors modulo n and their degrees -/

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicCurve FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality.KummerRows

namespace WeilConjectures.PoincareDuality.OpenDivisors

set_option backward.isDefEq.respectTransparency.types false

/-- Reduction of integer divisors modulo `n`. -/
def residues (P : Type*) (n : ℕ) : (P →₀ ℤ) →+ (P →₀ ZMod n) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod n))

@[simp] theorem residues_apply {P : Type*} (n : ℕ) (D : P →₀ ℤ) (p : P) :
    residues P n D p = (D p : ZMod n) := rfl

theorem residues_surjective (P : Type*) (n : ℕ) : Function.Surjective (residues P n) :=
  Finsupp.mapRange_surjective _ (Int.cast_zero) ZMod.intCast_surjective

theorem residues_ker (P : Type*) (n : ℕ) :
    (residues P n).ker = (nsmulAddMonoidHom (α := P →₀ ℤ) n).range := by
  ext D
  change residues P n D = 0 ↔ D ∈ (nsmulAddMonoidHom (α := P →₀ ℤ) n).range
  constructor
  · intro h
    refine ⟨Finsupp.mapRange (fun a => a / (n : ℤ)) (Int.zero_ediv _ ) D, ?_⟩
    ext p
    have hp := DFunLike.congr_fun h p
    change (D p : ZMod n) = 0 at hp
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hp
    change (n : ℤ) * (D p / (n : ℤ)) = D p
    rw [mul_comm, Int.ediv_mul_cancel hd]
  · rintro ⟨D, rfl⟩
    ext p
    simp [residues_apply, nsmul_eq_mul]

/-- Divisors modulo `n` times divisors are divisors with coefficients in `ZMod n`. -/
def residuesEquiv (P : Type*) (n : ℕ) : Mod (P →₀ ℤ) n ≃+ (P →₀ ZMod n) :=
  (QuotientAddGroup.quotientAddEquivOfEq (residues_ker P n).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (residues P n) (residues_surjective P n))

@[simp] theorem residuesEquiv_reduce {P : Type*} (n : ℕ) (D : P →₀ ℤ) :
    residuesEquiv P n (reduce _ n D) = residues P n D := rfl

/-- The sum of the coefficients of a divisor. -/
def sumCoeffs (P : Type*) (A : Type*) [AddCommMonoid A] : (P →₀ A) →+ A :=
  Finsupp.liftAddHom (fun _ => AddMonoidHom.id A)

@[simp] theorem sumCoeffs_single (P : Type*) (A : Type*) [AddCommMonoid A] (p : P) (a : A) :
    sumCoeffs P A (Finsupp.single p a) = a := by simp [sumCoeffs]

variable {K : Type} [Field K] [IsAlgClosed K] {X : Scheme.{0}} [IsIntegral X] [CompactSpace X]
  (c : X ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 c] [IsProper c]

/-- The divisor map on units modulo `n`-th powers, with values in divisors modulo `n`. -/
def ordersMod (n : ℕ) : Mod (Additive X.functionFieldˣ) n →+ (Points c →₀ ZMod n) :=
  (residuesEquiv (Points c) n).toAddMonoidHom.comp (mapMod n (unitDivHom c))

@[simp] theorem ordersMod_reduce (n : ℕ) (u : X.functionFieldˣ) :
    ordersMod c n (reduce _ n (Additive.ofMul u)) = residues (Points c) n (unitDiv c u) := rfl

end WeilConjectures.PoincareDuality.OpenDivisors


