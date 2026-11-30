-- Prove2me | Definitions.hex_0e.hex_0e.Def_FrobeniusZeroOutputExactDegreeFiltration
-- name    : FrobeniusZeroOutputExactDegreeFiltration
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:15:17.207752+00:00
-- url     : https://prove2.me/theorems/0e0e79b5-8c8e-55bd-ba3e-5e9e95c2499a
-- title:
--   Ordered Frobenius gate-pair formulas and exact degree filtration
-- statement:
--   Defines ordered binary formula syntax over F₂ multivariate polynomials, its gate-pair semantics, ordinary syntactic degree, the Boolean generators, the μ-weighted polynomial filtration, and the full zero-output and arbitrary-pair criteria. Finite shared DAGs are interpreted through degree-preserving unfolding; size remains unrestricted.
-- source:
--   NOTE:148; source commit 949a78f3c5e5ec4d03bcf85d3cab06f24e9f1b3c

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

noncomputable section

open scoped BigOperators

namespace FrobeniusZeroOutputExactDegreeFiltration

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev GateVector (n : ℕ) := Fin n → Poly n
abbrev Exponent (n : ℕ) := Fin n → ℕ

/-- Finite ordered binary formulas represent unrestricted-size DAGs after unfolding;
this unfolding preserves the recursively defined ordinary syntax degree. -/
inductive Gate (n : ℕ) where
  | const (c : F2)
  | variable (i : Fin n)
  | add (left right : Gate n)
  | mul (left right : Gate n)
  deriving Repr

/-- The formal output together with its ordered Frobenius gate vector. -/
def gatePair {n : ℕ} : Gate n → Poly n × GateVector n
  | .const c => (MvPolynomial.C c, fun _ => 0)
  | .variable i => (MvPolynomial.X i, fun j => if j = i then 1 else 0)
  | .add a b =>
      let (p, u) := gatePair a
      let (q, v) := gatePair b
      (p + q, fun i => u i + v i)
  | .mul a b =>
      let (p, u) := gatePair a
      let (q, v) := gatePair b
      (p * q, fun i => q ^ 2 * u i + p * v i)

def syntaxDegree {n : ℕ} : Gate n → ℕ
  | .const _ => 0
  | .variable _ => 1
  | .add a b => max (syntaxDegree a) (syntaxDegree b)
  | .mul a b => syntaxDegree a + syntaxDegree b

def booleanGenerator {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i) ^ 2 + MvPolynomial.X i

def exponentMonomial {n : ℕ} (β : Exponent n) : Poly n :=
  ∏ i : Fin n, (MvPolynomial.X i) ^ β i

def mu {n : ℕ} (β : Exponent n) : ℕ :=
  ∑ i : Fin n, (β i + 1) / 2

/-- The signed index convention makes the filtration at a negative level exactly {0}. -/
def inFiltration {n : ℕ} (r : ℤ) (p : Poly n) : Prop :=
  if r < 0 then p = 0 else
    ∀ β ∈ p.support, (mu β : ℤ) ≤ r

def unitVector {n : ℕ} (i : Fin n) : GateVector n :=
  fun j => if j = i then 1 else 0

def commutatorVector {n : ℕ} (i j : Fin n) : GateVector n :=
  fun k => booleanGenerator j * unitVector i k + booleanGenerator i * unitVector j k

def zeroOutputGenerated {n : ℕ} (d : ℕ) (u : GateVector n) : Prop :=
  ∃ g : Gate n, (gatePair g).1 = 0 ∧ (gatePair g).2 = u ∧ syntaxDegree g ≤ d

def zeroOutputFiltration {n : ℕ} (d : ℕ) (u : GateVector n) : Prop :=
  (∀ i, inFiltration ((d : ℤ) - 1) (u i)) ∧
    (∑ i : Fin n, booleanGenerator i * u i) = 0

def zeroOutputMonomialSpan {n : ℕ} (d : ℕ) (u : GateVector n) : Prop :=
  u ∈ Submodule.span F2
    {v : GateVector n | ∃ (i j : Fin n) (β : Exponent n),
      i.val < j.val ∧ mu β + 2 ≤ d ∧
      v = fun k => exponentMonomial β * commutatorVector i j k}

/-- Exact zero-output filtration theorem, including the specified monomial
pair-commutator span and its equivalent kernel/filtration characterization. -/
def ExactZeroOutputSpace : Prop :=
  ∀ (n d : ℕ) (u : GateVector n),
    (zeroOutputGenerated d u ↔ zeroOutputMonomialSpan d u) ∧
      (zeroOutputMonomialSpan d u ↔ zeroOutputFiltration d u)

/-- Complete pair criterion: bounded degree and the Frobenius identity are sufficient
as well as necessary, with the exact coordinatewise filtration. -/
def ExactPairCriterion : Prop :=
  ∀ (n d : ℕ) (f : Poly n) (u : GateVector n),
    (∃ g : Gate n, (gatePair g).1 = f ∧ (gatePair g).2 = u ∧ syntaxDegree g ≤ d) ↔
      (MvPolynomial.totalDegree f ≤ d ∧
       (∀ i, inFiltration ((d : ℤ) - 1) (u i)) ∧
       (∑ i : Fin n, booleanGenerator i * u i) = f ^ 2 + f)

def FullStatement : Prop := ExactZeroOutputSpace ∧ ExactPairCriterion

end FrobeniusZeroOutputExactDegreeFiltration


