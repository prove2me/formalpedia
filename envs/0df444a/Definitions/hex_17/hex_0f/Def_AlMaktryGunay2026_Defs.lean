-- Prove2me | Definitions.hex_17.hex_0f.Def_AlMaktryGunay2026_Defs
-- name    : AlMaktryGunay2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T00:01:48.990622+00:00
-- url     : https://prove2.me/theorems/170fae8e-f1b1-5946-a340-8be56c6a6be6
-- title:
--   Upper triangular matrices Ut_n(R), the nilpotent Jordan block J_n, DU_n(R) = R[t]/(t^n), permutation polynomials on a set, scalar polynomial functions, ordered evaluation
-- statement:
--   Ut n R is the set of upper triangular n x n matrices over R. jordanJ n R is the matrix with 1 in each entry (i, i+1) and 0 elsewhere. DU n R is AdjoinRoot (X^n), the ring R[t]/(t^n), which the paper identifies with the algebra of upper triangular Toeplitz matrices. IsPermOn S f says that A maps to f(A) is a bijection from S onto S. scalarFn n f is the function Ut n F to matrices, A maps to f(A). ordEval f r evaluates a multivariate polynomial f in Fin k variables at a tuple r of elements of a possibly noncommutative algebra, placing the variables of each monomial in index order: the sum over monomials m of coeff(m) times r_0^{m_0} r_1^{m_1} ... r_{k-1}^{m_{k-1}}.
-- source:
--   A. A. A. Al-Maktry and G. Günay, Scalar polynomial functions of triangular matrices over finite fields, arXiv:2612.15468 (2026), Sections 2 to 6

import Mathlib

/-!
# Definitions for A. A. A. Al-Maktry and G. Günay (2026), "Scalar polynomial functions of
triangular matrices over finite fields", arXiv:2612.15468.

* `Ut n F` is the ring `Ut_n(F)` of upper triangular `n × n` matrices over `F`, as a set of
  matrices indexed by `Fin n` (Mathlib's `Matrix.IsUpperTriangular`: entries below the diagonal
  vanish).
* `jordanJ n` is the nilpotent Jordan block `J_n` of the paper (Lemma 2.6): ones on the first
  superdiagonal, zeros elsewhere.
* `DU n R` is the ring of generalized dual numbers `DU_n(R) = R[x]/(x^n)`.
* A scalar polynomial `f ∈ R[x]` acts on any `R`-algebra by substitution, `Polynomial.aeval`.
  `IsPermOn S f` says that `f` induces a permutation of the subset `S` (a bijection of `S` onto
  itself), which is the paper's "permutation polynomial on `S`".
* `scalarFn n f` is the scalar polynomial function `[f]` on `Ut_n(F)` induced by `f`.
* `ordEval f r` evaluates a commutative multivariate polynomial at elements `r 0, ..., r (k-1)`
  of a possibly noncommutative algebra with the paper's Convention 5.1: each monomial
  `x_0^{a_0} ⋯ x_{k-1}^{a_{k-1}}` is evaluated as `r 0 ^ a_0 * ⋯ * r (k-1) ^ a_{k-1}`, in the
  order of the variables.
-/

namespace AlMaktryGunay2026

open Polynomial

/-- The upper triangular `n × n` matrices over `R`. -/
def Ut (n : ℕ) (R : Type*) [Zero R] : Set (Matrix (Fin n) (Fin n) R) :=
  {A | A.IsUpperTriangular}

/-- The nilpotent Jordan block `J_n`: `(J_n) i j = 1` if `j = i + 1`, and `0` otherwise. -/
def jordanJ (n : ℕ) (R : Type*) [Zero R] [One R] : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

/-- The generalized dual numbers `DU_n(R) = R[x]/(x^n)`. -/
abbrev DU (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  AdjoinRoot (X ^ n : R[X])

/-- `f` is a (scalar) permutation polynomial on the subset `S` of an `R`-algebra `A`: the map
`a ↦ f(a)` is a bijection from `S` onto `S`. -/
def IsPermOn {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (S : Set A)
    (f : R[X]) : Prop :=
  Set.BijOn (fun a => aeval a f) S S

/-- The scalar polynomial function `[f]` on `Ut_n(F)`, as a function on the subtype. -/
noncomputable def scalarFn (n : ℕ) {F : Type*} [Field F] (f : F[X]) :
    Ut n F → Matrix (Fin n) (Fin n) F :=
  fun A => aeval A.1 f

/-- Ordered evaluation (Convention 5.1) of `f ∈ R[x_0, ..., x_{k-1}]` at `r : Fin k → A`. -/
noncomputable def ordEval {k : ℕ} {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (f : MvPolynomial (Fin k) R) (r : Fin k → A) : A :=
  ∑ m ∈ f.support, algebraMap R A (f.coeff m) * (List.ofFn fun i => r i ^ m i).prod

end AlMaktryGunay2026


