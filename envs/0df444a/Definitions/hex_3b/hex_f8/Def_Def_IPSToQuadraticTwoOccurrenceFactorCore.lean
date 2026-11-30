-- Prove2me | Definitions.hex_3b.hex_f8.Def_Def_IPSToQuadraticTwoOccurrenceFactorCore
-- name    : Def_IPSToQuadraticTwoOccurrenceFactorCore
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:53:22.958991+00:00
-- url     : https://prove2.me/theorems/3bf8fcf9-8617-51ec-9185-01bfc73ddec1
-- title:
--   Explicit K₂ factors and shared Boolean correction certificates
-- statement:
--   Defines F₂ monomial-list factors, actual supports and factor-occurrence limits, bitmap input encoding, Boolean-zero promise, shared coefficient DAGs and identities, general Boolean correction, and original-CNF IPS certificates. Each of the three statements quantifies one fixed polynomial bound for all instances. The proposition asserts their equivalence and is not proved.
-- source:
--   Research candidate NOTE:276, P06-continuation-20261129-quadratic-factor-core; fixed source commit ebb73b45440d942cd7b502b0edee1edd3120eb4b.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic

namespace IPSToQuadraticTwoOccurrenceFactorCore

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

/-- A finite, topologically ordered arithmetic DAG. References in every gate
point strictly backward, and outputs refer to existing gates. -/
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
  c.gates.foldl (fun values gate => values ++ [gateValue input values gate]) []

def dagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : DAG ι) (input : ι → R) (o : Nat) : R :=
  (dagValues c input).getD o 0

def dagPoly {ι : Type*} (c : DAG ι) (o : Nat) : Poly ι :=
  dagOutput c (fun i => MvPolynomial.X i) o

def dagOutputsPoly {ι : Type*} (c : DAG ι) : List (Poly ι) :=
  c.outputs.map (dagPoly c)

/-- Unary explicit DAG encoding charges each gate, output, and each variable/gate
reference label; no circuit sharing is hidden by recursive syntax. -/
def dagEncodingBits {ι : Type*} (c : DAG ι) (labelCost : ι → Nat) : Nat :=
  c.gates.length + c.outputs.length +
    (c.gates.foldl (fun z g => z + match g with
      | .input i => labelCost i + 1
      | .zero | .one => 0
      | .add a b | .mul a b => a + b + 2) 0) +
    c.outputs.foldl (fun z o => z + o + 1) 0

/-- A factor is the explicitly listed sum of distinct square-free monomials over
F₂. The empty set denotes the constant monomial 1. -/
structure ExplicitFactor (n : Nat) where
  terms : List (Finset (Fin n))
  termsNodup : terms.Nodup

def factorPoly {n : Nat} (f : ExplicitFactor n) : Poly (Fin n) :=
  f.terms.foldl (fun p s => p + s.prod (fun i => MvPolynomial.X i)) 0

def factorSupport {n : Nat} (f : ExplicitFactor n) : Finset (Fin n) :=
  f.terms.foldl (fun acc s => acc ∪ s) ∅

def factorProduct {n : Nat} (factors : List (ExplicitFactor n)) : Poly (Fin n) :=
  factors.foldl (fun p f => p * factorPoly f) 1

def variableFactorOccurrences {n : Nat} (factors : List (ExplicitFactor n))
    (i : Fin n) : Nat :=
  factors.countP (fun f => i ∈ factorSupport f)

/-- Exact K₂ restriction: each factor is multilinear, has at most three support
variables and degree at most two, and each variable belongs to at most two
factor supports. Repeated appearances inside a factor count only once. -/
def K2Valid {n : Nat} (factors : List (ExplicitFactor n)) : Prop :=
  (∀ f ∈ factors, (factorSupport f).card ≤ 3 ∧
    ∀ s ∈ f.terms, s.card ≤ 2) ∧
  (∀ i : Fin n, variableFactorOccurrences factors i ≤ 2)

/-- Bitmap encoding charges n bits per listed monomial, plus factor and
monomial delimiters; factor order and repeated factors are explicit. -/
def k2EncodingBits {n : Nat} (factors : List (ExplicitFactor n)) : Nat :=
  n + factors.length + factors.foldl
    (fun z f => z + 1 + f.terms.length * (n + 1)) 0

def boolPoint {n : Nat} (a : Fin n → Bool) (i : Fin n) : F2 :=
  if a i then 1 else 0

def BooleanZero {n : Nat} (p : Poly (Fin n)) : Prop :=
  ∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) p = 0

structure K2Instance (n : Nat) where
  factors : List (ExplicitFactor n)
  valid : K2Valid factors

def K2SemanticDegreeBound {n : Nat} (I : K2Instance n) : Prop :=
  (factorProduct I.factors).totalDegree ≤ 2 * I.factors.length

def K2BooleanZero {n : Nat} (I : K2Instance n) : Prop :=
  BooleanZero (factorProduct I.factors)

def CorrectionIdentity {n : Nat} (P : Poly (Fin n)) (Q : DAG (Fin n)) : Prop :=
  P = ∑ i : Fin n, (MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i) *
    (dagOutputsPoly Q).getD i.val 0

/-- The K₂ open statement: one fixed polynomial bound works for every explicit
instance, with existence (not construction) of one shared coefficient DAG. -/
def K2BooleanCorrectionExact : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (I : K2Instance n), K2BooleanZero I →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity (factorProduct I.factors) Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (n + k2EncodingBits I.factors +
            (factorProduct I.factors).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (n + k2EncodingBits I.factors +
          (factorProduct I.factors).totalDegree + 1) ^ k * c₀

/-- The unrestricted P₀₆ comparison statement uses the identical shared-DAG,
formal-identity, semantic-degree, and encoding conventions, but arbitrary input
DAGs rather than K₂ products. -/
def GeneralBooleanCorrectionExact : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (P : DAG (Fin n)) (o : Nat),
    o ∈ P.outputs → BooleanZero (dagPoly P o) →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity (dagPoly P o) Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀

abbrev Literal (n : Nat) := Fin n × Bool
abbrev CNF (n : Nat) := List (Finset (Literal n))
abbrev IPSVar (n m : Nat) := Fin n ⊕ (Fin m ⊕ Fin n)

def literalFalsity {n : Nat} (l : Literal n) : Poly (Fin n) :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1

def clausePolynomial {n : Nat} (clause : Finset (Literal n)) : Poly (Fin n) :=
  ∏ l ∈ clause, literalFalsity l

def cnfPolynomial {n : Nat} (φ : CNF n) (j : Fin φ.length) : Poly (Fin n) :=
  clausePolynomial (φ.get j)

def cnfUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∀ a : Fin n → Bool, ∃ j : Fin φ.length,
    MvPolynomial.eval (boolPoint a) (cnfPolynomial φ j) = 1

def cnfEncodingBits {n : Nat} (φ : CNF n) : Nat :=
  n + φ.length + φ.foldl (fun z clause => z + 1 +
    clause.toList.foldl (fun w l => w + l.1.val + 2) 0) 0

def ipsZeroSubstitution {n m : Nat} : IPSVar n m → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

def ipsGeneratorSubstitution {n : Nat} (φ : CNF n) :
    IPSVar n φ.length → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl j) => cnfPolynomial φ j
  | Sum.inr (Sum.inr i) => MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

def UniformCNFIPS : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (φ : CNF n), cnfUnsatisfiable φ →
    ∃ (C : DAG (IPSVar n φ.length)) (o : Nat), o ∈ C.outputs ∧
      MvPolynomial.aeval (ipsZeroSubstitution (n := n) (m := φ.length)) (dagPoly C o) = 0 ∧
      MvPolynomial.aeval (ipsGeneratorSubstitution φ) (dagPoly C o) = 1 ∧
      (dagPoly C o).totalDegree ≤ (cnfEncodingBits φ + n + 1) ^ k * c₀ ∧
      dagEncodingBits C (fun v => match v with
        | Sum.inl i => i.val + 1
        | Sum.inr (Sum.inl j) => j.val + 1
        | Sum.inr (Sum.inr i) => i.val + 1) ≤
        (cnfEncodingBits φ + n + 1) ^ k * c₀


/-- The three uniform principles have the same truth value. -/
def K2GeneralEquivalence : Prop :=
  (UniformCNFIPS ↔ GeneralBooleanCorrectionExact) ∧
    (GeneralBooleanCorrectionExact ↔ K2BooleanCorrectionExact)

end
end IPSToQuadraticTwoOccurrenceFactorCore


