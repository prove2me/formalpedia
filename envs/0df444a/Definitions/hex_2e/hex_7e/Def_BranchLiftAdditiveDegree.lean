-- Prove2me | Definitions.hex_2e.hex_7e.Def_BranchLiftAdditiveDegree
-- name    : BranchLiftAdditiveDegree
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:26:47.956194+00:00
-- url     : https://prove2.me/theorems/2e7e1175-5899-5c9a-8a63-6a57951207ae
-- title:
--   CNF restrictions and placeholder-linear IPS certificates over F₂
-- statement:
--   Defines duplicate-free literal sets, clause falsification polynomials, formal Boolean restriction, placeholders for clauses and Boolean axioms, both formal IPS identities, coefficient support outside the fixed variables, and joint total degree. FullStatement is the open additive-degree lift from all restricted branches to the original CNF.
-- source:
--   P06 candidate event P06:362; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators

namespace BranchLiftAdditiveDegree

abbrev F2 := ZMod 2
abbrev Literal (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Finset (Literal n)
abbrev CNF (n m : ℕ) := Fin m → Clause n
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev CertVar (n m : ℕ) := Fin n ⊕ (Fin m ⊕ Fin n)
abbrev CertPoly (n m : ℕ) := MvPolynomial (CertVar n m) F2

def boolValue (v : Bool) : F2 := if v then 1 else 0

/-- Positive literals have falsity factor 1+x; negative literals have factor x. -/
def falseLiteral {n : ℕ} (lit : Literal n) : Poly n :=
  if lit.2 then 1 + MvPolynomial.X lit.1 else MvPolynomial.X lit.1

/-- Finsets remove repeated occurrences of the same literal, but do not remove
complementary literals. -/
def violation {n : ℕ} (clause : Clause n) : Poly n :=
  ∏ lit ∈ clause, falseLiteral lit

def booleanAxiom {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i)^2 + MvPolynomial.X i

/-- Substitute only the selected variables by their Boolean assignment values. -/
def restrictPoly {n : ℕ} (fixed : Finset (Fin n)) (a : Fin n → Bool) (p : Poly n) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => if i ∈ fixed then MvPolynomial.C (boolValue (a i)) else MvPolynomial.X i) p

/-- Coefficients mention no fixed variable, as required for branch certificates. -/
def UnfixedOnly {n : ℕ} (fixed : Finset (Fin n)) (p : Poly n) : Prop :=
  ∀ i ∈ fixed, ∀ exponent ∈ p.support, exponent i = 0

/-- An explicitly placeholder-linear certificate. Both kinds of placeholder are
indeterminates, and totalDegree below weights each x, y, and z equally. -/
def linearCertificate {n m : ℕ} (q : Fin m → Poly n) (r : Fin n → Poly n) : CertPoly n m :=
  (∑ j : Fin m, MvPolynomial.rename (fun i => Sum.inl i) (q j) *
    MvPolynomial.X (Sum.inr (Sum.inl j))) +
  (∑ i : Fin n, MvPolynomial.rename (fun j => Sum.inl j) (r i) *
    MvPolynomial.X (Sum.inr (Sum.inr i)))

/-- Set all clause and Boolean-axiom placeholders to zero. -/
def setPlaceholdersZero {n m : ℕ} (c : CertPoly n m) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | .inl i => MvPolynomial.X i
      | .inr _ => 0) c

/-- Substitute the supplied clause and Boolean-axiom polynomials for placeholders. -/
def substituteAxioms {n m : ℕ} (clauses : Fin m → Poly n)
    (c : CertPoly n m) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | .inl i => MvPolynomial.X i
      | .inr (.inl j) => clauses j
      | .inr (.inr i) => booleanAxiom i) c

def IsLinearIPSCertificate {n m : ℕ} (clauses : Fin m → Poly n)
    (d : ℕ) (c : CertPoly n m) : Prop :=
  (∃ q : Fin m → Poly n, ∃ r : Fin n → Poly n, c = linearCertificate q r) ∧
  setPlaceholdersZero c = 0 ∧ substituteAxioms clauses c = 1 ∧ c.totalDegree ≤ d

def IsBranchCertificate {n m : ℕ} (formula : CNF n m)
    (fixed : Finset (Fin n)) (a : Fin n → Bool) (d : ℕ) (c : CertPoly n m) : Prop :=
  (∃ q : Fin m → Poly n, ∃ r : Fin n → Poly n,
    c = linearCertificate q r ∧
    (∀ j, UnfixedOnly fixed (q j)) ∧
    (∀ i, UnfixedOnly fixed (r i)) ∧
    (∀ i ∈ fixed, r i = 0)) ∧
  setPlaceholdersZero c = 0 ∧
  substituteAxioms (fun j => restrictPoly fixed a (violation (formula j))) c = 1 ∧
  c.totalDegree ≤ d

/-- Lifting every restricted certificate to the original CNF incurs at most one
unit of total degree for each fixed variable. The proposition does not claim a
bound on the size or time needed to obtain the branch certificates. -/
def FullStatement : Prop :=
  ∀ (n m : ℕ) (formula : CNF n m) (fixed : Finset (Fin n)) (d : ℕ),
    (∀ a : Fin n → Bool, ∃ c : CertPoly n m, IsBranchCertificate formula fixed a d c) →
      ∃ c : CertPoly n m,
        IsLinearIPSCertificate (fun j => violation (formula j)) (fixed.card + d) c

end BranchLiftAdditiveDegree


