-- Prove2me | Definitions.hex_85.hex_63.Def_T69P06LongClause
-- name    : T69P06LongClause
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:07:57.295176+00:00
-- url     : https://prove2.me/theorems/85637dea-1e92-5e3a-8d12-d1692ca13915
-- title:
--   Formal IPS encoding of the long-clause family
-- statement:
--   Def.lean uses eval₂ with the coefficient inclusion F₂ → MvPolynomial to define genuine polynomial substitution into the target polynomial ring. It defines distinct original-variable and IPS-placeholder indices, the clause-violation and Boolean-axiom polynomials, formal refutations, a formula-circuit model of the explicit witness, and the full canonical-witness properties linked to the target polynomial. The minimum-degree lower bound remains open in Lean.
-- source:
--   P06 candidate event P06:370; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
namespace IncidenceWidthOneIPS

abbrev F2 := ZMod 2

/-- Variables of the standard IPS encoding: original variables and one placeholder
for each clause indicator and Boolean axiom. -/
inductive Var (n : ℕ)
  | input (i : Fin n)
  | longClause
  | unitClause (i : Fin n)
  | booleanAxiom (i : Fin n)
  deriving DecidableEq

abbrev Poly (n : ℕ) := MvPolynomial (Var n) F2

def inputX {n : ℕ} (i : Fin n) : Poly n := MvPolynomial.X (.input i)

def longClauseIndicator {n : ℕ} : Poly n :=
  ∏ i : Fin n, (1 + inputX i)

def booleanAxiom {n : ℕ} (i : Fin n) : Poly n :=
  inputX i ^ 2 + inputX i

/-- Substitute each IPS placeholder by its clause-violation or Boolean-axiom
polynomial, leaving original variables unchanged. -/
def inputSubstitution {n : ℕ} : Var n → Poly n
  | .input i => inputX i
  | .longClause => longClauseIndicator
  | .unitClause i => inputX i
  | .booleanAxiom i => booleanAxiom i

/-- Set all clause and Boolean-axiom placeholders to zero. -/
def zeroPlaceholderSubstitution {n : ℕ} : Var n → Poly n
  | .input i => inputX i
  | .longClause => 0
  | .unitClause _ => 0
  | .booleanAxiom _ => 0

/-- A formal IPS refutation has zero constant term in its placeholders and
becomes 1 after substituting the input polynomials. -/
def IsRefutation {n : ℕ} (C : Poly n) : Prop :=
  MvPolynomial.eval₂ MvPolynomial.C zeroPlaceholderSubstitution C = 0 ∧
  MvPolynomial.eval₂ MvPolynomial.C inputSubstitution C = 1

/-- The standard degree-n witness for the long clause together with all
negative unit clauses. -/
def canonicalCertificate {n : ℕ} : Poly n :=
  MvPolynomial.X .longClause + 1 +
    ∏ i : Fin n, (1 + MvPolynomial.X (.unitClause i))

/-- The publishable lower-bound target uses formal total degree before Boolean
reduction; all original variables and all IPS placeholders are degree-one
variables in the same polynomial ring. -/
def HasIPSRefutationOfDegreeAtMost (n d : ℕ) : Prop :=
  ∃ C : Poly n, IsRefutation C ∧ C.totalDegree ≤ d

/-- Arithmetic formula circuits for explicitly accounting for the witness size. -/
inductive Circuit (n : ℕ)
  | variable (v : Var n)
  | constant (c : F2)
  | add (left right : Circuit n)
  | mul (left right : Circuit n)

def Circuit.size {n : ℕ} : Circuit n → ℕ
  | .variable _ => 1
  | .constant _ => 1
  | .add left right => 1 + left.size + right.size
  | .mul left right => 1 + left.size + right.size

def Circuit.eval {n : ℕ} : Circuit n → Poly n
  | .variable v => MvPolynomial.X v
  | .constant c => MvPolynomial.C c
  | .add left right => left.eval + right.eval
  | .mul left right => left.eval * right.eval

def unitProductCircuit {n : ℕ} : List (Fin n) → Circuit n
  | [] => .constant 1
  | i :: is =>
      .mul (.add (.constant 1) (.variable (.unitClause i))) (unitProductCircuit is)

def canonicalCircuit {n : ℕ} : Circuit n :=
  .add (.variable .longClause)
    (.add (.constant 1) (unitProductCircuit (List.finRange n)))

/-- The explicit witness is a formula of linear size (and hence also a DAG of
linear size). -/
def HasLinearSizeCanonicalWitness (n : ℕ) : Prop :=
  (canonicalCircuit (n := n)).size ≤ 4 * n + 5

/-- The explicit formula computes the claimed polynomial, is a formal
refutation, has degree at most n, and has linear formula size. -/
def CanonicalWitnessProperties (n : ℕ) : Prop :=
  (canonicalCircuit (n := n)).eval = canonicalCertificate (n := n) ∧
  IsRefutation (n := n) (canonicalCertificate (n := n)) ∧
  (canonicalCertificate (n := n)).totalDegree ≤ n ∧
  HasLinearSizeCanonicalWitness n



end IncidenceWidthOneIPS
end


