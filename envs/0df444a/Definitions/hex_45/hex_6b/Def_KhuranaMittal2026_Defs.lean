-- Prove2me | Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
-- name    : KhuranaMittal2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:28:21.815309+00:00
-- url     : https://prove2.me/theorems/456ba59a-69e6-52fc-8c9a-b02852c81d29
-- title:
--   Stable range one, unit-central rings, ξ-rings, Herstein's conjecture, and the matrix ring T of Theorem 2.4
-- statement:
--   StableRangeOne R: whenever a r + b s = 1, some a + b c is a unit. UnitCentral R: every unit commutes with every element. IsXiRing R: for every x some x^2 c - x is central. HersteinFactor S: S is a division ring, or S has a central two-sided ideal P with P = S or S/P a field (written out: P proper, commutators in P, elements outside P invertible mod P). HasHersteinDecomposition R: an injective ring map R -> Π S_i onto each coordinate, each S_i a HersteinFactor. HersteinConjecture: every ξ-ring (in Type) has such a decomposition. tmat δ1 δ2 a m = [[a, δ1 a, m], [0, a, δ2 a], [0, 0, a]] for derivations δ1, δ2 from a commutative ring A to an A-algebra K; Tring δ1 δ2 is the subring of all such matrices.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Introduction and Theorem 2.4

import Mathlib

/-!
# Definitions for Khurana and Mittal (2026), "Unit-central rings with stable range one"

arXiv:2612.21484. Rings are associative with `1`, not necessarily commutative.

* `StableRangeOne R`: for all `a b` with `aR + bR = R` (some `a * r + b * s = 1`) there is `c` with
  `a + b * c` a unit.
* `UnitCentral R`: every unit of `R` is central.
* `IsXiRing R` (Utumi): for every `x` there is `c` with `x ^ 2 * c - x` central.
* `HersteinFactor S`: `S` is a division ring, or there is a two-sided ideal `P` of `S` contained in
  the centre with `P = S` or `S / P` a field (spelled out without the quotient: `P ≠ S`, all
  commutators lie in `P`, and every element outside `P` is invertible modulo `P`).
* `HasHersteinDecomposition R`: `R` is a subdirect sum (an injective ring map into a product whose
  coordinate maps are onto) of rings that are `HersteinFactor`s.
* `HersteinConjecture`: every ξ-ring (in `Type`) has such a decomposition (Herstein 1958,
  as recorded by Martindale).
* `tmat δ₁ δ₂ a m`: the matrix `[[a, δ₁ a, m], [0, a, δ₂ a], [0, 0, a]]` over `K`, for a commutative
  ring `A`, an `A`-algebra `K`, derivations `δ₁ δ₂ : A → K` and `a : A`, `m : K`;
  `Tring δ₁ δ₂` is the subring of all such matrices (the ring `T` of Theorem 2.4).
-/

namespace KhuranaMittal2026

/-- Stable range one: every right unimodular row `(a, b)` is reducible. -/
def StableRangeOne (R : Type*) [Ring R] : Prop :=
  ∀ a b : R, (∃ r s : R, a * r + b * s = 1) → ∃ c : R, IsUnit (a + b * c)

/-- Every unit is central. -/
def UnitCentral (R : Type*) [Ring R] : Prop :=
  ∀ u : R, IsUnit u → ∀ x : R, u * x = x * u

/-- Utumi's ξ-rings: for every `x` some `x ^ 2 * c - x` is central. -/
def IsXiRing (R : Type*) [Ring R] : Prop :=
  ∀ x : R, ∃ c : R, ∀ y : R, (x ^ 2 * c - x) * y = y * (x ^ 2 * c - x)

/-- The factors allowed in Herstein's conjecture. -/
def HersteinFactor (S : Type*) [Ring S] : Prop :=
  (Nontrivial S ∧ ∀ x : S, x ≠ 0 → IsUnit x) ∨
    ∃ P : TwoSidedIdeal S, (∀ p ∈ P, ∀ y : S, p * y = y * p) ∧
      (P = ⊤ ∨ (P ≠ ⊤ ∧ (∀ x y : S, x * y - y * x ∈ P) ∧
        ∀ x : S, x ∉ P → ∃ y : S, x * y - 1 ∈ P ∧ y * x - 1 ∈ P))

/-- `R` is a subdirect sum of `HersteinFactor` rings. -/
def HasHersteinDecomposition (R : Type) [Ring R] : Prop :=
  ∃ (ι : Type) (S : ι → Type) (_ : ∀ i, Ring (S i)) (f : R →+* ((i : ι) → S i)),
    Function.Injective f ∧ (∀ i, Function.Surjective (fun r => f r i)) ∧ ∀ i, HersteinFactor (S i)

/-- Herstein's conjecture (1958), for rings in `Type`. -/
def HersteinConjecture : Prop :=
  ∀ (R : Type) [Ring R], IsXiRing R → HasHersteinDecomposition R

section T

variable {A K : Type*} [CommRing A] [CommRing K] [Algebra A K]

/-- The matrix `[[a, δ₁ a, m], [0, a, δ₂ a], [0, 0, a]]`. -/
def tmat (δ₁ δ₂ : Derivation ℤ A K) (a : A) (m : K) : Matrix (Fin 3) (Fin 3) K :=
  !![algebraMap A K a, δ₁ a, m; 0, algebraMap A K a, δ₂ a; 0, 0, algebraMap A K a]

theorem tmat_mul (δ₁ δ₂ : Derivation ℤ A K) (a b : A) (m n : K) :
    tmat δ₁ δ₂ a m * tmat δ₁ δ₂ b n =
      tmat δ₁ δ₂ (a * b) (algebraMap A K a * n + δ₁ a * δ₂ b + m * algebraMap A K b) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tmat, Matrix.mul_apply, Fin.sum_univ_three, Derivation.leibniz, Algebra.smul_def] <;> ring

theorem tmat_add (δ₁ δ₂ : Derivation ℤ A K) (a b : A) (m n : K) :
    tmat δ₁ δ₂ a m + tmat δ₁ δ₂ b n = tmat δ₁ δ₂ (a + b) (m + n) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tmat]

theorem tmat_neg (δ₁ δ₂ : Derivation ℤ A K) (a : A) (m : K) :
    -tmat δ₁ δ₂ a m = tmat δ₁ δ₂ (-a) (-m) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tmat]

theorem tmat_one (δ₁ δ₂ : Derivation ℤ A K) : tmat δ₁ δ₂ 1 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tmat, Derivation.map_one_eq_zero]

theorem tmat_zero (δ₁ δ₂ : Derivation ℤ A K) : tmat δ₁ δ₂ 0 0 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tmat]

/-- The ring `T` of Theorem 2.4. -/
def Tring (δ₁ δ₂ : Derivation ℤ A K) : Subring (Matrix (Fin 3) (Fin 3) K) where
  carrier := {M | ∃ a m, M = tmat δ₁ δ₂ a m}
  mul_mem' := by
    rintro _ _ ⟨a, m, rfl⟩ ⟨b, n, rfl⟩
    exact ⟨_, _, tmat_mul δ₁ δ₂ a b m n⟩
  one_mem' := ⟨1, 0, (tmat_one δ₁ δ₂).symm⟩
  add_mem' := by
    rintro _ _ ⟨a, m, rfl⟩ ⟨b, n, rfl⟩
    exact ⟨_, _, tmat_add δ₁ δ₂ a b m n⟩
  zero_mem' := ⟨0, 0, (tmat_zero δ₁ δ₂).symm⟩
  neg_mem' := by
    rintro _ ⟨a, m, rfl⟩
    exact ⟨_, _, tmat_neg δ₁ δ₂ a m⟩

end T

end KhuranaMittal2026


