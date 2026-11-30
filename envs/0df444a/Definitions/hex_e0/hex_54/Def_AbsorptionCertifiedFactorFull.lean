-- Prove2me | Definitions.hex_e0.hex_54.Def_AbsorptionCertifiedFactorFull
-- name    : AbsorptionCertifiedFactorFull
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:51:11.058719+00:00
-- url     : https://prove2.me/theorems/e05443e6-c459-5ae4-b65f-96da7c068b0c
-- title:
--   Formal absorption clauses and variable-disjoint tree path witnesses
-- statement:
--   Defines Boolean-defect placeholder certificates, the three original AND/OR gate clause violations under output substitution, exact polynomial factor identities, syntactic variable-disjoint binary AND/OR trees and selected subtrees, and explicit sibling-product witness expressions with separately counted added gates. FullStatement includes both local substitution/degree assertions and the multilevel path constructions; it is an open proposition.
-- source:
--   Research candidate event P06:381; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic

noncomputable section
namespace AbsorptionCertifiedFactorFull

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev CertPoly (n : ℕ) := MvPolynomial (Fin n ⊕ Unit) F2

def booleanDefect {n : ℕ} (p : Poly n) : Poly n := p * (1 + p)

def andFactor {n : ℕ} (p r h : Poly n) : Prop := 1 + r = (1 + p) * h
def orFactor {n : ℕ} (p r h : Poly n) : Prop := r = p * h

/-- Falsification polynomials of the three original Tseitin clauses for
z = p AND r, after choosing the formal representative z := p. -/
def andViolation {n : ℕ} (p r : Poly n) : Fin 3 → Poly n
  | 0 => p * (1 + p)
  | 1 => (1 + r) * p
  | 2 => p * r * (1 + p)

/-- Falsification polynomials of the three original Tseitin clauses for
z = p OR r, after choosing the formal representative z := p. -/
def orViolation {n : ℕ} (p r : Poly n) : Fin 3 → Poly n
  | 0 => p * (1 + p)
  | 1 => r * (1 + p)
  | 2 => (1 + p) * (1 + r) * p

/-- A zero-constant placeholder certificate is linear in the Boolean-defect
placeholder and uses a formal polynomial coefficient. -/
def defectCertificate {n : ℕ} (q : Poly n) : CertPoly n :=
  MvPolynomial.rename Sum.inl q * MvPolynomial.X (Sum.inr ())

def substituteDefect {n : ℕ} (p : Poly n) (cert : CertPoly n) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun x => match x with
      | .inl i => MvPolynomial.X i
      | .inr _ => booleanDefect p) cert

def zeroDefectPlaceholder {n : ℕ} (cert : CertPoly n) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun x => match x with
      | .inl i => MvPolynomial.X i
      | .inr _ => 0) cert

def LocalClaim : Prop :=
  ∀ (n : ℕ) (p r h : Poly n),
    p.totalDegree ≤ n → r.totalDegree ≤ n → h.totalDegree ≤ n →
      ((andFactor p r h → ∃ q : Fin 3 → Poly n,
        ∀ i, let cert := defectCertificate (q i)
          zeroDefectPlaceholder cert = 0 ∧
          substituteDefect p cert = andViolation p r i ∧
          (andViolation p r i).totalDegree ≤ 3 * n) ∧
      (orFactor p r h → ∃ q : Fin 3 → Poly n,
        ∀ i, let cert := defectCertificate (q i)
          zeroDefectPlaceholder cert = 0 ∧
          substituteDefect p cert = orViolation p r i ∧
          (orViolation p r i).totalDegree ≤ 3 * n))

inductive Tree (n : ℕ)
  | leaf (index : Fin n)
  | and (left right : Tree n)
  | or (left right : Tree n)

/-- The syntactic support counts every variable occurring in a subtree. -/
def Tree.support {n : ℕ} : Tree n → Finset (Fin n)
  | .leaf i => {i}
  | .and l r | .or l r => l.support ∪ r.support

def Tree.disjoint {n : ℕ} : Tree n → Prop
  | .leaf _ => True
  | .and l r | .or l r => l.disjoint ∧ r.disjoint ∧ Disjoint l.support r.support

def Tree.onlyAnd {n : ℕ} : Tree n → Prop
  | .leaf _ => True
  | .and l r => l.onlyAnd ∧ r.onlyAnd
  | .or _ _ => False

def Tree.onlyOr {n : ℕ} : Tree n → Prop
  | .leaf _ => True
  | .or l r => l.onlyOr ∧ r.onlyOr
  | .and _ _ => False

def Tree.poly {n : ℕ} : Tree n → Poly n
  | .leaf i => MvPolynomial.X i
  | .and l r => l.poly * r.poly
  | .or l r => l.poly + r.poly + l.poly * r.poly

/-- A false step chooses the left child; a true step chooses the right child. -/
def Tree.subtree {n : ℕ} : Tree n → List Bool → Option (Tree n)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .and l r, b :: rest | .or l r, b :: rest =>
      (if b then r else l).subtree rest

/-- The path witness is an expression over pre-existing sibling representatives.
An atom is an existing wire; the counted operations are the new constant-one,
complement, and multiplication gates. -/
inductive WitnessExpr (n : ℕ)
  | one
  | atom (value : Poly n)
  | complement (child : WitnessExpr n)
  | mul (left right : WitnessExpr n)

def WitnessExpr.poly {n : ℕ} : WitnessExpr n → Poly n
  | .one => 1
  | .atom p => p
  | .complement e => 1 + e.poly
  | .mul l r => l.poly * r.poly

def WitnessExpr.addedGates {n : ℕ} : WitnessExpr n → ℕ
  | .one => 1
  | .atom _ => 0
  | .complement e => 1 + e.addedGates
  | .mul l r => 1 + l.addedGates + r.addedGates

def Tree.andWitness {n : ℕ} : Tree n → List Bool → Option (WitnessExpr n)
  | _, [] => some .one
  | .and l r, b :: rest =>
      ((if b then r else l).andWitness rest).map fun tail =>
        .mul tail (.atom (if b then l.poly else r.poly))
  | _, _ :: _ => none

def Tree.orWitness {n : ℕ} : Tree n → List Bool → Option (WitnessExpr n)
  | _, [] => some .one
  | .or l r, b :: rest =>
      ((if b then r else l).orWitness rest).map fun tail =>
        .mul tail (.complement (.atom (if b then l.poly else r.poly)))
  | _, _ :: _ => none

/-- The sibling-product construction produces the two distinct strict factor
identities required by an outer OR or AND absorption, with explicit path cost. -/
def MultilevelClaim : Prop :=
  ∀ (n : ℕ) (t p : Tree n) (path : List Bool),
    t.disjoint → t.subtree path = some p →
      t.poly.totalDegree ≤ n ∧ p.poly.totalDegree ≤ n ∧
      ((t.onlyAnd → ∃ witness, t.andWitness path = some witness ∧
          t.poly = p.poly * witness.poly ∧ witness.poly.totalDegree ≤ n ∧
          witness.addedGates ≤ 2 * path.length + 1) ∧
       (t.onlyOr → ∃ witness, t.orWitness path = some witness ∧
          1 + t.poly = (1 + p.poly) * witness.poly ∧
          witness.poly.totalDegree ≤ n ∧
          witness.addedGates ≤ 2 * path.length + 1))

def FullStatement : Prop := LocalClaim ∧ MultilevelClaim

end AbsorptionCertifiedFactorFull


