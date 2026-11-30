-- Prove2me | Definitions.hex_9e.hex_bc.Def_Def_BooleanCorrectionIPSUniform
-- name    : Def_BooleanCorrectionIPSUniform
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:40:44.897888+00:00
-- url     : https://prove2.me/theorems/9ebcf003-4b1e-5305-b26d-46f7125c50c2
-- title:
--   Uniform CNF IPS and formal Boolean correction over F₂
-- statement:
--   Defines explicit CNFs and their falsification polynomials, topologically ordered shared DAGs and label-charged encoding lengths, IPS substitution identities and degree of the same output, Boolean-zero inputs, formal coefficient correction, and two separately uniform polynomial-bound propositions.
-- source:
--   Research candidate NOTE:186, P06-CAND-20261128-GENERAL-BOOLEAN-CORRECTION-EQUIVALENCE; fixed source commit cdd65cfb91ed5caa9a103c91955fa52e5f927b69.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic

namespace BooleanCorrectionIPSUniform

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

/-- A topologically ordered arithmetic DAG. An input index names a formal input;
all gate references point strictly backward, so the list is an actual shared DAG. -/
inductive Gate (ι : Type*) where
  | input (i : ι)
  | zero
  | one
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

structure DAG (ι : Type*) where
  gates : List (Gate ι)
  outputs : List Nat
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
  outputsValid : ∀ o ∈ outputs, o < gates.length

 def gateValue {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (values : List R) : Gate ι → R
  | .input i => input i
  | .zero => 0
  | .one => 1
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0

def dagValues {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : DAG ι) (input : ι → R) : List R :=
  c.gates.foldl (fun values gate =>
    values ++ [gateValue input values gate]) []

def dagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : DAG ι) (input : ι → R) (o : Nat) : R :=
  (dagValues c input).getD o 0

def dagPoly {ι : Type*} (c : DAG ι) (o : Nat) : Poly ι :=
  dagOutput c (fun i => MvPolynomial.X i) o

def dagOutputsPoly {ι : Type*} (c : DAG ι) : List (Poly ι) :=
  c.outputs.map (dagPoly c)

/-- Declared explicit unary-label encoding: one unit per gate and per output,
plus the unary lengths of every variable and gate label. In particular, labels
are charged rather than being free names. -/
def dagEncodingBits {ι : Type*} [Fintype ι] (c : DAG ι)
    (labelCost : ι → Nat) : Nat :=
  c.gates.length + c.outputs.length +
    (c.gates.foldl (fun z g => z + match g with
      | .input i => labelCost i + 1
      | .zero | .one => 0
      | .add a b | .mul a b => a + b + 2) 0) +
    c.outputs.foldl (fun z o => z + o + 1) 0

/-- Explicit CNF literals: `positive = true` denotes x, false denotes ¬x.
A clause is a finite set, so repeated literals have already been removed. -/
abbrev Literal (n : Nat) := Fin n × Bool
abbrev CNF (n : Nat) := List (Finset (Literal n))

def literalFalsity {n : Nat} (l : Literal n) : Poly (Fin n) :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1

def clausePolynomial {n : Nat} (clause : Finset (Literal n)) : Poly (Fin n) :=
  ∏ l ∈ clause, literalFalsity l

def boolAxiom {n : Nat} (i : Fin n) : Poly (Fin n) :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

def cnfPolynomial {n : Nat} (φ : CNF n) (j : Fin φ.length) : Poly (Fin n) :=
  clausePolynomial (φ.get ⟨j.val, j.isLt⟩)

def boolPoint {n : Nat} (a : Fin n → Bool) (i : Fin n) : F2 :=
  if a i then 1 else 0

def BooleanZero {n : Nat} (p : Poly (Fin n)) : Prop :=
  ∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) p = 0

def CNFUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∀ a : Fin n → Bool, ∃ j : Fin φ.length,
    MvPolynomial.eval (boolPoint a) (cnfPolynomial φ j) = 1

/-- Unary explicit encoding of a clause list and all variable labels, including
one polarity bit and delimiters per literal. -/
def cnfEncodingBits {n : Nat} (φ : CNF n) : Nat :=
  n + φ.length + φ.foldl (fun z clause => z + 1 +
    (clause.toList.foldl (fun w l => w + l.1.val + 2) 0)) 0

abbrev IPSVar (n m : Nat) := Sum (Fin n) (Sum (Fin m) (Fin n))
abbrev IPSPoly (n m : Nat) := Poly (IPSVar n m)

def ipsZeroSubstitution {n m : Nat} : IPSVar n m → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

def ipsGeneratorSubstitution {n : Nat} (φ : CNF n) :
    IPSVar n φ.length → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl j) => cnfPolynomial φ j
  | Sum.inr (Sum.inr i) => boolAxiom i

def circuitIPSCertificate {n : Nat} (φ : CNF n)
    (c : DAG (IPSVar n φ.length)) (o : Nat) : Prop :=
  o ∈ c.outputs ∧
    MvPolynomial.aeval (ipsZeroSubstitution (n := n) (m := φ.length)) (dagPoly c o) = 0 ∧
    MvPolynomial.aeval (ipsGeneratorSubstitution φ) (dagPoly c o) = 1

/-- The polynomial identity for a correction witness, stated separately to avoid
encoding an output polynomial as an opaque certificate object. -/
def CorrectionIdentity {n : Nat} (P : DAG (Fin n)) (o : Nat)
    (Q : DAG (Fin n)) : Prop :=
  dagPoly P o = ∑ i : Fin n,
    boolAxiom i * (dagOutputsPoly Q).getD i.val 0

/-- Exact uniform correction statement with formal identity. -/
def UniformBooleanCorrectionExact : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (P : DAG (Fin n)) (o : Nat),
    o ∈ P.outputs → BooleanZero (dagPoly P o) →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity P o Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀

/-- A: every explicitly encoded UNSAT CNF has a bounded-size, bounded semantic
degree circuit IPS certificate; all x, clause placeholders y, and Boolean
placeholders z are variables of degree one in the joint certificate polynomial. -/
def UniformCNFIPS : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (φ : CNF n), CNFUnsatisfiable φ →
    ∃ (C : DAG (IPSVar n φ.length)) (o : Nat),
      circuitIPSCertificate φ C o ∧
      (dagPoly C o).totalDegree ≤ (cnfEncodingBits φ + n + 1) ^ k * c₀ ∧
      dagEncodingBits C (fun v => match v with
        | Sum.inl i => i.val + 1
        | Sum.inr (Sum.inl j) => j.val + 1
        | Sum.inr (Sum.inr i) => i.val + 1) ≤
        (cnfEncodingBits φ + n + 1) ^ k * c₀

/-- Candidate theorem only: neither uniform statement is asserted individually. -/
def BooleanCorrectionIPSUniformEquivalence : Prop :=
  UniformCNFIPS ↔ UniformBooleanCorrectionExact

end
end BooleanCorrectionIPSUniform


