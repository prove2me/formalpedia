-- Prove2me | Definitions.hex_31.hex_62.Def_Def_RegularPositiveNAECore
-- name    : Def_RegularPositiveNAECore
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:57:55.529342+00:00
-- url     : https://prove2.me/theorems/316206a6-3ada-5c44-a486-5d232c7381fa
-- title:
--   Strict F₂ CNF IPS and connected linear four-regular positive NAE correction
-- statement:
--   Def.lean formalizes strict F₂ CNF falsity polynomials, unsatisfiability, explicit bit encodings, a topologically ordered shared arithmetic DAG, and an IPS certificate whose single selected output satisfies both substitution identities and the source total-degree bound. It also defines general formal Boolean correction and connected, linear, simple unordered-edge, 3-uniform, 4-regular positive NAE instances with exact iff propositions connecting the three uniform assertions. No proof of the equivalences is supplied; the regularization argument remains incomplete and the candidate is OPEN.
-- source:
--   NOTE:277, ips-to-regular-positive-nae-factor-core; source commit ebb73b45440d942cd7b502b0edee1edd3120eb4b; source records this regularization argument as incomplete.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

namespace RegularPositiveNAECore

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

def edgeVars {n m : Nat} (edge : Fin m → Fin 3 → Fin n) (e : Fin m) : Finset (Fin n) :=
  Finset.univ.image (edge e)

/-- Explicit ordering is only a presentation: repeated permutations do not
count as distinct edges. -/
structure R4Instance (n m : Nat) where
  positiveVertices : 0 < n
  positiveEdges : 0 < m
  edge : Fin m → Fin 3 → Fin n
  edgeInjective : ∀ e, Function.Injective (edge e)
  edgeSetInjective : ∀ e f, edgeVars edge e = edgeVars edge f → e = f
  linear : ∀ e f, e ≠ f →
    (edgeVars edge e ∩ edgeVars edge f).card ≤ 1
  fourRegular : ∀ v : Fin n,
    (Finset.univ.filter fun e : Fin m => v ∈ edgeVars edge e).card = 4
  connected : ∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
    ∃ u ∈ S, ∃ v ∉ S, ∃ e : Fin m,
      u ∈ edgeVars edge e ∧ v ∈ edgeVars edge e

def naeFactor {n : Nat} (a b c : Fin n) : Poly (Fin n) :=
  MvPolynomial.X a + MvPolynomial.X b + MvPolynomial.X c +
    MvPolynomial.X a * MvPolynomial.X b +
    MvPolynomial.X a * MvPolynomial.X c +
    MvPolynomial.X b * MvPolynomial.X c

def regularNAEProduct {n m : Nat} (H : R4Instance n m) : Poly (Fin n) :=
  ∏ e : Fin m, naeFactor (H.edge e 0) (H.edge e 1) (H.edge e 2)

def boolPoint {n : Nat} (a : Fin n → Bool) : Fin n → F2 :=
  fun i => if a i then 1 else 0

def BooleanZero {n : Nat} (p : Poly (Fin n)) : Prop :=
  ∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) p = 0

/-- Number of bits for the explicit vertex/edge records; each endpoint label
is charged its binary length, including a delimiter bit. -/
def instanceEncodingBits (n m : Nat) : Nat :=
  n + m + 3 * m * (Nat.log2 (n + 1) + 1)

/-- Topologically ordered shared arithmetic circuit with formal semantics. -/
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

/-- Label-aware bit size of the circuit encoding. References and output indices
are charged in unary, so the measure is explicit and at least the gate count. -/
def dagEncodingBits {ι : Type*} (c : DAG ι) (labelCost : ι → Nat) : Nat :=
  c.gates.length + c.outputs.length +
    c.gates.foldl (fun z g => z + match g with
      | .input i => labelCost i + 1
      | .zero | .one => 0
      | .add a b | .mul a b => a + b + 2) 0 +
    c.outputs.foldl (fun z o => z + o + 1) 0

def boolAxiom {n : Nat} (i : Fin n) : Poly (Fin n) :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

abbrev Literal (n : Nat) := Fin n × Bool
abbrev CNF (n : Nat) := List (Finset (Literal n))
abbrev IPSVar (n m : Nat) := Fin n ⊕ (Fin m ⊕ Fin n)

def literalFalsity {n : Nat} (l : Literal n) : Poly (Fin n) :=
  if l.2 then 1 + MvPolynomial.X l.1 else MvPolynomial.X l.1

def clausePolynomial {n : Nat} (clause : Finset (Literal n)) : Poly (Fin n) :=
  ∏ l ∈ clause, literalFalsity l

def cnfPolynomial {n : Nat} (φ : CNF n) (j : Fin φ.length) : Poly (Fin n) :=
  clausePolynomial (φ.get j)

def CNFUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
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
  | Sum.inr (Sum.inr i) => boolAxiom i

/-- Both identities are substitutions of the same selected output wire. -/
def circuitIPSCertificate {n : Nat} (φ : CNF n)
    (c : DAG (IPSVar n φ.length)) (o : Nat) : Prop :=
  o ∈ c.outputs ∧
    MvPolynomial.aeval (ipsZeroSubstitution (n := n) (m := φ.length))
      (dagPoly c o) = 0 ∧
    MvPolynomial.aeval (ipsGeneratorSubstitution φ) (dagPoly c o) = 1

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

def CorrectionIdentity {n : Nat} (P : Poly (Fin n)) (Q : DAG (Fin n)) : Prop :=
  P = ∑ i : Fin n, boolAxiom i * (dagOutputsPoly Q).getD i.val 0

/-- Uniform correction for the all-positive NAE factor class. The constants
are independent of n, m, H, and the particular Boolean-zero product. -/
def UniformRegularNAECorrection : Prop :=
  ∃ k c₀ : Nat, ∀ (n m : Nat) (H : R4Instance n m),
    BooleanZero (regularNAEProduct H) →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity (regularNAEProduct H) Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (instanceEncodingBits n m +
            (regularNAEProduct H).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (instanceEncodingBits n m +
          (regularNAEProduct H).totalDegree + 1) ^ k * c₀

def UniformBooleanCorrectionExact : Prop :=
  ∃ k c₀ : Nat, ∀ (n : Nat) (P : DAG (Fin n)) (o : Nat),
    o ∈ P.outputs →
    (∀ a : Fin n → Bool, MvPolynomial.eval (boolPoint a) (dagPoly P o) = 0) →
    ∃ Q : DAG (Fin n), Q.outputs.length = n ∧
      CorrectionIdentity (dagPoly P o) Q ∧
      (∀ i : Fin n,
        MvPolynomial.totalDegree ((dagOutputsPoly Q).getD i.val 0) ≤
          (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀) ∧
      dagEncodingBits Q Fin.val ≤
        (n + dagEncodingBits P Fin.val + (dagPoly P o).totalDegree + 1) ^ k * c₀

def RegularPositiveNAEFactorCore : Prop :=
  (UniformCNFIPS ↔ UniformBooleanCorrectionExact) ∧
    (UniformBooleanCorrectionExact ↔ UniformRegularNAECorrection)

end
end RegularPositiveNAECore


