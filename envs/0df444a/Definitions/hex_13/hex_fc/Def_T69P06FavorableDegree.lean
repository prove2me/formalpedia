-- Prove2me | Definitions.hex_13.hex_fc.Def_T69P06FavorableDegree
-- name    : T69P06FavorableDegree
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:00:37.133657+00:00
-- url     : https://prove2.me/theorems/13fcec5c-13c5-5b3b-9d57-f5b34bc30eb4
-- title:
--   Ordered Frobenius gate-vector formulas and favorable degree
-- statement:
--   Defines binary arithmetic formula syntax over F₂-valued multivariate polynomials, its ordered Frobenius gate-vector semantics, ordinary syntactic degree, Boolean-cube vanishing, favorable divisibility by 1+f, and an explicit disjoint-variable extremal family. The proposition explicitly requires an attaining representation and a universal lower bound. Finite shared DAGs can be unfolded without changing their gate-vector values or syntactic degree; no size bound is asserted.
-- source:
--   NOTE:151 and NOTE:148; source commit 949a78f3c5e5ec4d03bcf85d3cab06f24e9f1b3c

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic

noncomputable section

open scoped BigOperators

namespace FavorableFrobenius

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev GateVector (n : ℕ) := Fin n → Poly n

/-- Ordered binary division-free arithmetic formulas, retaining their gate syntax.
Unfolding a finite shared DAG into a tree preserves computed pairs and syntactic
degree. Thus formulas model DAGs when encoding size is unrestricted. -/
inductive Gate (n : ℕ) where
  | const (c : F2)
  | variable (i : Fin n)
  | add (left right : Gate n)
  | mul (left right : Gate n)
  deriving Repr

/-- The value and ordered Frobenius gate vector computed by a gate. -/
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

/-- Ordinary syntax degree, including syntactic gates irrespective of cancellation. -/
def syntaxDegree {n : ℕ} : Gate n → ℕ
  | .const _ => 0
  | .variable _ => 1
  | .add a b => max (syntaxDegree a) (syntaxDegree b)
  | .mul a b => syntaxDegree a + syntaxDegree b

def booleanGenerator {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i) ^ 2 + MvPolynomial.X i

def booleanZero {n : ℕ} (f : Poly n) : Prop :=
  ∀ x : Fin n → F2, MvPolynomial.eval x f = 0

def favorable {n : ℕ} (f : Poly n) (u : GateVector n) : Prop :=
  ∀ i, ∃ q : Poly n, u i = (1 + f) * q

def frobeniusWitness (D : ℕ) (hD : 2 ≤ D) : Poly (2 * D - 2) := by
  let n := 2 * D - 2
  let x : Poly n := MvPolynomial.X (⟨0, by omega⟩ : Fin n)
  let y : Poly n := MvPolynomial.X (⟨D - 1, by omega⟩ : Fin n)
  let a (j : Fin (D - 2)) : Poly n :=
    MvPolynomial.X (⟨j.val + 1, by omega⟩ : Fin n)
  let c (j : Fin (D - 2)) : Poly n :=
    MvPolynomial.X (⟨D + j.val, by omega⟩ : Fin n)
  exact (x ^ 2 + x) * (∏ j : Fin (D - 2), a j) +
    (y ^ 2 + y) * (∏ j : Fin (D - 2), c j)

/-- Exact worst-case degree: a uniform upper bound and an equality-attaining instance.
Circuit size is unrestricted; the attaining example uses disjoint variable blocks. -/
def ExactWorstDegreeStatement : Prop :=
  ∀ D : ℕ, ∀ hD : 2 ≤ D,
    (∀ n (f : Poly n), f ≠ 0 → booleanZero f →
      MvPolynomial.totalDegree f ≤ D →
      ∃ g : Gate n, (gatePair g).1 = f ∧
        favorable f (gatePair g).2 ∧ syntaxDegree g ≤ 2 * D - 2) ∧
    (let f := frobeniusWitness D hD
     f ≠ 0 ∧ booleanZero f ∧
       MvPolynomial.totalDegree f ≤ D ∧
       (∃ g : Gate (2 * D - 2), (gatePair g).1 = f ∧
         favorable f (gatePair g).2 ∧ syntaxDegree g = 2 * D - 2) ∧
       (∀ g : Gate (2 * D - 2), (gatePair g).1 = f →
         favorable f (gatePair g).2 →
         2 * D - 2 ≤ syntaxDegree g))

end FavorableFrobenius


