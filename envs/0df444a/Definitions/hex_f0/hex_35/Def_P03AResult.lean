-- Prove2me | Definitions.hex_f0.hex_35.Def_P03AResult
-- name    : P03AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:58:00.69097+00:00
-- url     : https://prove2.me/theorems/f035e297-2c42-5bc3-83e4-1bab4359dc0b
-- title:
--   Fixed-field semilinear operators and their kernel census
-- statement:
--   An operator is a sum of scalar multiples of automorphism powers. The height is t and the leading scalar is fixed. The histogram counts tuples rather than distinct functions, and Gaussian coefficients count actual subspaces of coordinate spaces.
-- source:
--   P03, semilinear operators, 20261206T084730Z.

module
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
set_option Elab.async false
noncomputable section
namespace KernelCensus
open Finset Module
variable {K E : Type} [Field K] [Field E] [Algebra K E]
/-- No fixed scalars beyond the base field. -/
def Fixed (σ : E ≃ₐ[K] E) := ∀ x, σ x = x → ∃ a : K, algebraMap K E a = x

def op (σ : E ≃ₐ[K] E) (a : E) {t : ℕ} (c : Fin t → E) : E →ₗ[K] E :=
  (∑ i : Fin t, (c i) • (σ^i.val).toLinearEquiv.toLinearMap) +
    a • (σ^t).toLinearEquiv.toLinearMap

/-- Gaussian coefficient, defined as the number of r-planes in standard dimension d. -/
def gaussian (K : Type) [Field K] (d r : ℕ) :=
  Nat.card {U : Submodule K (Fin d → K) // finrank K U = r}

def histogram (σ : E ≃ₐ[K] E) (a : E) (t d : ℕ) :=
  Nat.card {c : Fin t → E // finrank K (LinearMap.ker (op σ a c)) = d}

/-- The census is of coefficient tuples. Different tuples need not denote
different endomorphisms at the full extension degree. -/
def Census [Fintype K] [Fintype E] (σ : E ≃ₐ[K] E) (a : E) (t : ℕ) :=
  (∀ c : Fin t → E, finrank K (LinearMap.ker (op σ a c)) ≤ t) ∧
  (∀ (U : Submodule K E), finrank K U = t → ∃! c : Fin t → E, LinearMap.ker (op σ a c) = U) ∧
  ∀ r ≤ t, (∑ j ∈ range (t+1), gaussian K j r * histogram σ a t j) =
    gaussian K (finrank K E) r * Fintype.card E ^ (t-r)
end KernelCensus
end


