-- Prove2me | Definitions.hex_b2.hex_7a.Def_Def_FrobeniusSuppliedSyzygy
-- name    : Def_FrobeniusSuppliedSyzygy
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:30:11.843965+00:00
-- url     : https://prove2.me/theorems/b27a0fd0-e8d4-552f-ba30-ebcb27334850
-- title:
--   F₂ shared arithmetic DAGs and Frobenius pairwise decompositions
-- statement:
--   Defines F₂ multivariate polynomials, the Boolean generators, monomial and linear Frobenius divided differences, a finite topologically ranked shared arithmetic DAG with polynomial gate semantics, the explicit symmetric pairwise K matrix, and the conditional extraction proposition with formal syzygy identity, degree and output gate-count bounds.
-- source:
--   Research candidate NOTE:035 §1, using NOTE:025 §§1,3; fixed source commit 0b6adbc100ab80cf4864cc41ce8e1e649a3e5a2c.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

noncomputable section

open scoped BigOperators

namespace FrobeniusSuppliedSyzygy

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

/-- The Boolean generator Bᵢ = xᵢ² + xᵢ. -/
def booleanGenerator {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i) ^ 2 + MvPolynomial.X i

/-- Ordered Frobenius divided difference on a monomial: variables before i
are squared, while the i-exponent ranges from e-1 through 2e-2. -/
def deltaMonomial {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) : Poly n :=
  ∑ k ∈ Finset.range (m i),
    MvPolynomial.monomial
      (m.sum fun j e =>
        Finsupp.single j (if j.val < i.val then 2 * e else if j = i then e - 1 + k else e)) (1 : F2)

/-- Frobenius divided difference Δᵢ, extended linearly from monomials. -/
def delta {n : ℕ} (i : Fin n) (p : Poly n) : Poly n :=
  ∑ m ∈ p.support, MvPolynomial.C (p.coeff m) * deltaMonomial i m

/-- One arithmetic gate in a finite shared DAG. References are typed by the
common node count, so gates can share earlier computations. -/
inductive DAGNode (n m : ℕ) where
  | constant (c : F2)
  | variable (i : Fin n)
  | add (left right : Fin m)
  | multiply (left right : Fin m)

/-- A finite, acyclic shared arithmetic DAG. The rank decreases along each wire;
the values field is its polynomial interpretation, constrained by the gate rules.
Gate count measures arithmetic operations, apart from ordinary wiring/index bits. -/
structure SharedDAG (n : ℕ) where
  gateCount : ℕ
  gates : Fin gateCount → DAGNode n gateCount
  rank : Fin gateCount → ℕ
  rank_lt : ∀ i, rank i < gateCount
  topological : ∀ i,
    match gates i with
    | .add a b => rank a < rank i ∧ rank b < rank i
    | .multiply a b => rank a < rank i ∧ rank b < rank i
    | _ => True
  values : Fin gateCount → Poly n
  semantics : ∀ i, values i =
    match gates i with
    | .constant c => MvPolynomial.C c
    | .variable j => MvPolynomial.X j
    | .add a b => values a + values b
    | .multiply a b => values a * values b
  outputs : Fin n → Fin gateCount

def evalOutput {n : ℕ} (D : SharedDAG n) (i : Fin n) : Poly n :=
  D.values (D.outputs i)

/-- The explicit symmetric, zero-diagonal pairwise output. For i<j this is
sᵢsⱼ + BᵢΔⱼsᵢ + Δᵢsⱼ, and the lower-triangular entry copies it. -/
def pairwiseEntry {n : ℕ} (D : SharedDAG n) (i j : Fin n) : Poly n :=
  if i = j then 0 else if i.val < j.val then
    evalOutput D i * evalOutput D j +
      booleanGenerator i * delta j (evalOutput D i) +
      delta i (evalOutput D j)
  else
    evalOutput D i * evalOutput D j +
      booleanGenerator j * delta i (evalOutput D j) +
      delta j (evalOutput D i)

/-- A supplied shared-DAG Boolean syzygy admits the stated explicit small
pairwise decomposition. The output is another acyclic shared DAG with references
to every K-entry; its additional gate count is bounded by the source estimate. -/
def SyzygyExtractionStatement : Prop :=
  ∃ C : ℕ, 0 < C ∧
  ∀ (n T : ℕ) (D : SharedDAG n),
    (∀ i, MvPolynomial.totalDegree (evalOutput D i) ≤ T) →
    (∑ i : Fin n, booleanGenerator i * evalOutput D i = 0) →
    ∃ (E : SharedDAG n) (kout : Fin n → Fin n → Fin E.gateCount),
      E.gateCount ≤ D.gateCount + C * (n * (D.gateCount + 1) + n * n) ∧
      (∀ i j, E.values (kout i j) = pairwiseEntry D i j) ∧
      (∀ i j, pairwiseEntry D i j = pairwiseEntry D j i) ∧
      (∀ i, pairwiseEntry D i i = 0) ∧
      (∀ i, evalOutput D i = ∑ j : Fin n,
        booleanGenerator j * pairwiseEntry D i j) ∧
      (∀ i j, MvPolynomial.totalDegree (pairwiseEntry D i j) ≤ 2 * T)


end FrobeniusSuppliedSyzygy


