-- Prove2me | Definitions.hex_a7.hex_8a.Def_Def_ExtensionLinearFactorIPSCore
-- name    : Def_ExtensionLinearFactorIPSCore
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:57:56.071897+00:00
-- url     : https://prove2.me/theorems/a78aca93-1e6f-5e4d-9f11-88b52f709950
-- title:
--   F₂ CNF IPS, Boolean correction, and F₄ linear-factor core
-- statement:
--   Defines the four-element extension representation F₂[ω]/(ω²+ω+1) in basis (1,ω), verifies the defining relation and nontriviality of ω, and represents F₄ polynomials by their two F₂ polynomial coordinates. The restricted product has ordered triples but requires distinct underlying unordered hyperedges; admissibility states connectedness, linearity, 3-uniformity, and 4-regularity. The F₄ correction circuits have F₄ constants and are evaluated only on F₂ Boolean points. A separate genuine F₂ DAG models the Boolean-correction intermediate statement and the original F₂ CNF IPS statement. CNF clauses are finite sets of signed literals with their falsity polynomials; the IPS certificate is one shared-DAG output subject simultaneously to both substitution identities and polynomial bounds on semantic degree and encoding. The target is explicitly the conjunction of the two iff claims linking all three uniform principles.
-- source:
--   NOTE:273, P06 continuation 2026-11-28 F4 linear-factor core; candidate-only source, root open.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic

namespace ExtensionLinearFactorIPSCore

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (n : Nat) := MvPolynomial (Fin n) F2

/-- The quotient-field representation F₂[ω]/(ω²+ω+1), in basis (1,ω).
Multiplication uses ω²=ω+1; the two coordinates are always F₂. -/
structure F4 where
  one : F2
  omega : F2
  deriving DecidableEq

def f4Zero : F4 := ⟨0, 0⟩
def f4One : F4 := ⟨1, 0⟩
def ω : F4 := ⟨0, 1⟩
def f4Add (x y : F4) : F4 := ⟨x.one + y.one, x.omega + y.omega⟩
def f4Mul (x y : F4) : F4 :=
  ⟨x.one * y.one + x.omega * y.omega,
   x.one * y.omega + x.omega * y.one + x.omega * y.omega⟩
def f4OfF2 (x : F2) : F4 := ⟨x, 0⟩
def f4OfBool (b : Bool) : F4 := f4OfF2 (if b then 1 else 0)

theorem omega_relation : f4Add (f4Add (f4Mul ω ω) ω) f4One = f4Zero := by decide

theorem omega_nontrivial : ω ≠ f4Zero ∧ ω ≠ f4One := by
  constructor <;> decide

/-- Pair of F₂ polynomials is a formal polynomial over F₄; its operations are
exactly coefficientwise F₄ operations in the basis (1,ω). -/
structure F4Poly (n : Nat) where
  one : Poly n
  omega : Poly n
  deriving DecidableEq

def pzero {n} : F4Poly n := ⟨0, 0⟩
def pone {n} : F4Poly n := ⟨1, 0⟩
def pinput {n} (i : Fin n) : F4Poly n := ⟨MvPolynomial.X i, 0⟩
def padd {n} (p q : F4Poly n) : F4Poly n := ⟨p.one + q.one, p.omega + q.omega⟩
def pmul {n} (p q : F4Poly n) : F4Poly n :=
  ⟨p.one * q.one + p.omega * q.omega,
   p.one * q.omega + p.omega * q.one + p.omega * q.omega⟩
def pdegree {n} (p : F4Poly n) : Nat := max p.one.totalDegree p.omega.totalDegree

def evalPair {n} (x : Fin n → F2) (p : F4Poly n) : F4 :=
  ⟨MvPolynomial.eval x p.one, MvPolynomial.eval x p.omega⟩
def boolPoint {n} (x : Fin n → Bool) : Fin n → F2 := fun i => if x i then 1 else 0

def boolAxiom {n} (i : Fin n) : Poly n :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

def boolAxiomPair {n} (i : Fin n) : F4Poly n := ⟨boolAxiom i, 0⟩

inductive Gate (n : Nat) where
  | input (i : Fin n)
  | zero
  | one
  | constant (value : F4)
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

/-- Topologically ordered list representation: all references are to earlier
nodes and outputs are charged explicitly. -/
structure DAG (n : Nat) where
  gates : List (Gate n)
  outputs : List Nat
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
  outputsValid : ∀ o ∈ outputs, o < gates.length

def gateValue {n} (values : List (F4Poly n)) : Gate n → F4Poly n
  | .input i => pinput i
  | .zero => pzero
  | .one => pone
  | .constant value => ⟨MvPolynomial.C value.one, MvPolynomial.C value.omega⟩
  | .add a b => padd (values.getD a pzero) (values.getD b pzero)
  | .mul a b => pmul (values.getD a pzero) (values.getD b pzero)

def dagValues {n} (c : DAG n) : List (F4Poly n) :=
  c.gates.foldl (fun values gate => values ++ [gateValue values gate]) []
def dagPoly {n} (c : DAG n) (o : Nat) : F4Poly n :=
  (dagValues c).getD o pzero
def dagOutputs {n} (c : DAG n) : List (F4Poly n) := c.outputs.map (dagPoly c)

def dagEncodingBits {n} (c : DAG n) : Nat :=
  c.gates.length + c.outputs.length +
    c.gates.foldl (fun z g => z + match g with
      | .input i => i.val + 1
      | .zero | .one => 0
      | .constant _ => 2
      | .add a b | .mul a b => a + b + 2) 0 +
    c.outputs.foldl (fun z o => z + o + 1) 0

inductive F2Gate (ι : Type*) where
  | input (i : ι)
  | zero
  | one
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

structure F2DAG (ι : Type*) where
  gates : List (F2Gate ι)
  outputs : List Nat
  referencesEarlier : ∀ pos, ∀ hpos : pos < gates.length,
    match gates[pos]? with
    | some (.add a b) => a < pos ∧ b < pos
    | some (.mul a b) => a < pos ∧ b < pos
    | _ => True
  outputsValid : ∀ o ∈ outputs, o < gates.length

def f2GateValue {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (input : ι → R) (values : List R) : F2Gate ι → R
  | .input i => input i
  | .zero => 0
  | .one => 1
  | .add a b => values.getD a 0 + values.getD b 0
  | .mul a b => values.getD a 0 * values.getD b 0

def f2DagValues {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : F2DAG ι) (input : ι → R) : List R :=
  c.gates.foldl (fun values gate => values ++ [f2GateValue input values gate]) []

def f2DagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : F2DAG ι) (input : ι → R) (o : Nat) : R :=
  (f2DagValues c input).getD o 0

def f2DagPoly {ι : Type*} (c : F2DAG ι) (o : Nat) : MvPolynomial ι F2 :=
  f2DagOutput c (fun i => MvPolynomial.X i) o

def f2DagOutputsPoly {ι : Type*} (c : F2DAG ι) : List (MvPolynomial ι F2) :=
  c.outputs.map (f2DagPoly c)

def f2DagEncodingBits {ι : Type*} (c : F2DAG ι) (labelCost : ι → Nat) : Nat :=
  c.gates.length + c.outputs.length +
    c.gates.foldl (fun z g => z + match g with
      | .input i => labelCost i + 1
      | .zero | .one => 0
      | .add a b | .mul a b => a + b + 2) 0 +
    c.outputs.foldl (fun z o => z + o + 1) 0

abbrev Edge (n : Nat) := Fin n × Fin n × Fin n
def edgeVertices {n} (e : Edge n) : Finset (Fin n) := {e.1, e.2.1, e.2.2}
def incident {n} (v : Fin n) (e : Edge n) : Prop := v = e.1 ∨ v = e.2.1 ∨ v = e.2.2
def adjacent {n} (edges : List (Edge n)) (u v : Fin n) : Prop :=
  ∃ e, e ∈ edges ∧ incident u e ∧ incident v e

def Connected {n} (edges : List (Edge n)) : Prop :=
  ∀ u v : Fin n, Relation.ReflTransGen (adjacent edges) u v

def Linear {n} (edges : List (Edge n)) : Prop :=
  ∀ e ∈ edges, ∀ f ∈ edges, e ≠ f → (edgeVertices e ∩ edgeVertices f).card ≤ 1

def FourRegular {n} (edges : List (Edge n)) : Prop :=
  ∀ v : Fin n, (edges.filter (fun e => decide (incident v e))).length = 4

def ThreeUniform {n} (edges : List (Edge n)) : Prop :=
  ∀ e ∈ edges, (edgeVertices e).card = 3

def Admissible {n} (edges : List (Edge n)) : Prop :=
  edges.Nodup ∧
    (∀ e ∈ edges, ∀ f ∈ edges, edgeVertices e = edgeVertices f → e = f) ∧
    4 * n = 3 * edges.length ∧
    ThreeUniform edges ∧ Linear edges ∧ FourRegular edges ∧ Connected edges
def edgeEncodingBits {n} (edges : List (Edge n)) : Nat :=
  n + edges.length + edges.foldl (fun z e =>
    z + e.1.val + e.2.1.val + e.2.2.val + 3) 0

def factor {n} (e : Edge n) : F4Poly n :=
  padd (padd (pinput e.1) (pmul (⟨0, 1⟩ : F4Poly n) (pinput e.2.1)))
    (pmul (⟨1, 1⟩ : F4Poly n) (pinput e.2.2))
def product {n} (edges : List (Edge n)) : F4Poly n :=
  edges.foldl (fun p e => pmul p (factor e)) pone

def BooleanZero {n} (p : F4Poly n) : Prop :=
  ∀ x : Fin n → Bool, evalPair (boolPoint x) p = f4Zero

def CorrectionIdentity {n} (edges : List (Edge n)) (q : DAG n) : Prop :=
  (dagOutputs q).length = n ∧
  (product edges).one = ∑ i : Fin n,
    boolAxiom i * ((dagOutputs q).getD i.val pzero).one ∧
  (product edges).omega = ∑ i : Fin n,
    boolAxiom i * ((dagOutputs q).getD i.val pzero).omega

def labelCost {n} (i : Fin n) := i.val + 1

def UniformF4LinearCorrection : Prop :=
  ∃ k c : Nat, ∀ (n : Nat) (edges : List (Edge n)), Admissible edges →
    BooleanZero (product edges) →
    ∃ q : DAG n, CorrectionIdentity edges q ∧
      (∀ i : Fin n, pdegree ((dagOutputs q).getD i.val pzero) ≤
        (n + edgeEncodingBits edges + (product edges).one.totalDegree +
          (product edges).omega.totalDegree + 1) ^ k * c) ∧
      dagEncodingBits q ≤
        (n + edgeEncodingBits edges + (product edges).one.totalDegree +
          (product edges).omega.totalDegree + 1) ^ k * c

/- Fixed F₂ uniform Boolean correction over actual F₂ arithmetic DAGs. -/
def FixedF2P06 : Prop :=
  ∃ k c : Nat, ∀ (n : Nat) (p : F2DAG (Fin n)) (o : Nat),
    o ∈ p.outputs →
    (∀ x : Fin n → Bool,
      MvPolynomial.eval (boolPoint x) (f2DagPoly p o) = 0) →
    ∃ q : F2DAG (Fin n), q.outputs.length = n ∧
      f2DagPoly p o = ∑ i : Fin n, boolAxiom i *
        (f2DagOutputsPoly q).getD i.val 0 ∧
      (∀ i : Fin n, MvPolynomial.totalDegree
        ((f2DagOutputsPoly q).getD i.val 0) ≤
        (n + f2DagEncodingBits p Fin.val + (f2DagPoly p o).totalDegree + 1) ^ k * c) ∧
      f2DagEncodingBits q Fin.val ≤
        (n + f2DagEncodingBits p Fin.val + (f2DagPoly p o).totalDegree + 1) ^ k * c

abbrev Literal (n : Nat) := Fin n × Bool
abbrev CNF (n : Nat) := List (Finset (Literal n))
abbrev IPSVar (n m : Nat) := Fin n ⊕ (Fin m ⊕ Fin n)

def literalFalsity {n : Nat} (l : Literal n) : MvPolynomial (Fin n) F2 :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1

def clausePolynomial {n : Nat} (clause : Finset (Literal n)) :
    MvPolynomial (Fin n) F2 :=
  ∏ l ∈ clause, literalFalsity l

def cnfPolynomial {n : Nat} (φ : CNF n) (j : Fin φ.length) :
    MvPolynomial (Fin n) F2 :=
  clausePolynomial (φ.get ⟨j.val, j.isLt⟩)

def cnfUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∀ x : Fin n → Bool, ∃ j : Fin φ.length,
    MvPolynomial.eval (boolPoint x) (cnfPolynomial φ j) = 1

def cnfEncodingBits {n : Nat} (φ : CNF n) : Nat :=
  n + φ.length + φ.foldl (fun z clause => z + 1 +
    clause.toList.foldl (fun w l => w + l.1.val + 2) 0) 0

def ipsZeroSubstitution {n m : Nat} : IPSVar n m → MvPolynomial (Fin n) F2
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

def ipsGeneratorSubstitution {n : Nat} (φ : CNF n) :
    IPSVar n φ.length → MvPolynomial (Fin n) F2
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl j) => cnfPolynomial φ j
  | Sum.inr (Sum.inr i) => boolAxiom i

/-- One selected output meets both IPS identities; its degree and shared-DAG
encoding are bounded by the same instance-independent polynomial. -/
def UniformCNFIPS : Prop :=
  ∃ k c : Nat, ∀ (n : Nat) (φ : CNF n), cnfUnsatisfiable φ →
    ∃ (C : F2DAG (IPSVar n φ.length)) (o : Nat), o ∈ C.outputs ∧
      MvPolynomial.aeval (ipsZeroSubstitution (n := n) (m := φ.length))
        (f2DagPoly C o) = 0 ∧
      MvPolynomial.aeval (ipsGeneratorSubstitution φ) (f2DagPoly C o) = 1 ∧
      (f2DagPoly C o).totalDegree ≤ (cnfEncodingBits φ + n + 1) ^ k * c ∧
      f2DagEncodingBits C (fun v => match v with
        | Sum.inl i => i.val + 1
        | Sum.inr (Sum.inl j) => j.val + 1
        | Sum.inr (Sum.inr i) => i.val + 1) ≤
        (cnfEncodingBits φ + n + 1) ^ k * c

def ExtensionLinearFactorIPSCore : Prop :=
  (UniformCNFIPS ↔ FixedF2P06) ∧
    (FixedF2P06 ↔ UniformF4LinearCorrection)

end
end ExtensionLinearFactorIPSCore


