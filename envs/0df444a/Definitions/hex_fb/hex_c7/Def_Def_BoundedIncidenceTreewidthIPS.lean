-- Prove2me | Definitions.hex_fb.hex_c7.Def_Def_BoundedIncidenceTreewidthIPS
-- name    : Def_BoundedIncidenceTreewidthIPS
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:19:32.487145+00:00
-- url     : https://prove2.me/theorems/fbc7a001-b330-53c7-9529-b46917315415
-- title:
--   Encoded CNFs, incidence decompositions, and finite-machine IPS construction
-- statement:
--   Defines a finite rooted bag tree for the actual bipartite variable-clause incidence graph, running intersection and width, F₂ clause and Boolean generators, real shared arithmetic DAGs, same-output formal IPS identities and placeholder-linearity. Concrete self-delimiting binary encodings are specified for CNFs and output DAGs. The single uniform machine is mathlib Turing.TM2ComputableAux and its runtime is checked by TM2OutputsInTime, not by an abstract witness function. This is an open construction claim and no theorem proof is supplied.
-- source:
--   P06:311–312, event P06:v2:20261128T202945Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Digits.Defs

namespace BoundedIncidenceTreewidthIPS

open Classical
noncomputable section

abbrev F2 := ZMod 2
abbrev Poly (ι : Type*) := MvPolynomial ι F2

/-- Division-free arithmetic gates. Input and constant nodes are explicitly
represented; an addition or multiplication node may refer to any earlier node. -/
inductive Gate (ι : Type*) where
  | input (i : ι)
  | zero
  | one
  | add (left right : Nat)
  | mul (left right : Nat)
  deriving DecidableEq

/-- A topologically ordered shared arithmetic DAG, with designated outputs. -/
structure ArithmeticDAG (ι : Type*) where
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
    (c : ArithmeticDAG ι) (input : ι → R) : List R :=
  c.gates.foldl (fun values gate => values ++ [gateValue input values gate]) []

def dagOutput {ι R : Type*} [Zero R] [One R] [Add R] [Mul R]
    (c : ArithmeticDAG ι) (input : ι → R) (o : Nat) : R :=
  (dagValues c input).getD o 0

def dagPoly {ι : Type*} (c : ArithmeticDAG ι) (o : Nat) : Poly ι :=
  dagOutput c (fun i => MvPolynomial.X i) o

/-- Count every explicit DAG node, including input and constant nodes. -/
def dagGateCount {ι : Type*} (c : ArithmeticDAG ι) : Nat := c.gates.length

/-- Literals are pairs of a variable and a polarity bit: `true` is positive. -/
abbrev Literal (n : Nat) := Fin n × Bool
abbrev Clause (n : Nat) := Finset (Literal n)
abbrev CNF (n : Nat) := List (Clause n)

def literalFalsity {n : Nat} (lit : Literal n) : Poly (Fin n) :=
  if lit.2 then 1 + MvPolynomial.X lit.1 else MvPolynomial.X lit.1

def clauseVariables {n : Nat} (clause : Clause n) : Finset (Fin n) :=
  clause.image Prod.fst

def clauseFalsity {n : Nat} (clause : Clause n) : Poly (Fin n) :=
  ∏ lit ∈ clause, literalFalsity lit

def cnfFalsity {n : Nat} (φ : CNF n) (j : Fin φ.length) : Poly (Fin n) :=
  clauseFalsity (φ.get ⟨j.val, j.isLt⟩)

def booleanAxiom {n : Nat} (i : Fin n) : Poly (Fin n) :=
  MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i

def booleanPoint {n : Nat} (a : Fin n → Bool) (i : Fin n) : F2 :=
  if a i then 1 else 0

/-- Semantic unsatisfiability of the explicitly listed CNF over Boolean inputs. -/
def CNFUnsatisfiable {n : Nat} (φ : CNF n) : Prop :=
  ∀ a : Fin n → Bool, ∃ j : Fin φ.length,
    MvPolynomial.eval (booleanPoint a) (cnfFalsity φ j) = 1

/-- A finite rooted binary bag tree. Unary and binary nodes suffice to represent
arbitrary finite tree decompositions after bag-preserving binary refinement. -/
inductive DecompositionTree (n : Nat) where
  | leaf (bag : Finset (Fin n))
  | unary (bag : Finset (Fin n)) (child : DecompositionTree n)
  | binary (bag : Finset (Fin n)) (left right : DecompositionTree n)

def treeBags {n : Nat} : DecompositionTree n → List (Finset (Fin n))
  | .leaf bag => [bag]
  | .unary bag child => bag :: treeBags child
  | .binary bag left right => [bag] ++ treeBags left ++ treeBags right

def rootBag {n : Nat} : DecompositionTree n → Finset (Fin n)
  | .leaf bag => bag
  | .unary bag _ => bag
  | .binary bag _ _ => bag

def variableOccurs {n : Nat} (x : Fin n) (tree : DecompositionTree n) : Prop :=
  ∃ bag, bag ∈ treeBags tree ∧ x ∈ bag

/-- The local form of the running-intersection condition on a rooted tree: an
occurrence in a child subtree must reach the root through its child-root bag,
and occurrences in both branches must pass through the parent bag. -/
def runningIntersection {n : Nat} (x : Fin n) : DecompositionTree n → Prop
  | .leaf _ => True
  | .unary bag child =>
      runningIntersection x child ∧
        (variableOccurs x child → x ∈ bag → x ∈ rootBag child)
  | .binary bag left right =>
      runningIntersection x left ∧ runningIntersection x right ∧
        (variableOccurs x left → variableOccurs x right → x ∈ bag) ∧
        (variableOccurs x left → x ∈ bag → x ∈ rootBag left) ∧
        (variableOccurs x right → x ∈ bag → x ∈ rootBag right)

def variableVertex {n m : Nat} (i : Fin n) : Fin (n + m) :=
  ⟨i.val, by omega⟩

def clauseVertex {n m : Nat} (j : Fin m) : Fin (n + m) :=
  ⟨n + j.val, by omega⟩

/-- An actual tree decomposition of the bipartite variable-clause incidence graph. -/
def IsIncidenceTreeDecomposition {n : Nat} (φ : CNF n) (w : Nat)
    (tree : DecompositionTree (n + φ.length)) : Prop :=
  (∀ x : Fin (n + φ.length), variableOccurs x tree) ∧
    (∀ (i : Fin n) (j : Fin φ.length), i ∈ clauseVariables (φ.get j) →
      ∃ bag, bag ∈ treeBags tree ∧
        variableVertex (m := φ.length) i ∈ bag ∧
        clauseVertex (n := n) j ∈ bag) ∧
    (∀ x : Fin (n + φ.length), runningIntersection x tree) ∧
    (∀ bag, bag ∈ treeBags tree → bag.card ≤ w + 1)

abbrev IPSVariable (n m : Nat) := Sum (Fin n) (Sum (Fin m) (Fin n))
abbrev IPSPolynomial (n m : Nat) := Poly (IPSVariable n m)

def embedOriginalVariables {n m : Nat} (p : Poly (Fin n)) : IPSPolynomial n m :=
  MvPolynomial.rename (fun i : Fin n => (Sum.inl i : IPSVariable n m)) p

def clausePlaceholder {n m : Nat} (j : Fin m) : IPSPolynomial n m :=
  MvPolynomial.X (Sum.inr (Sum.inl j))

def booleanPlaceholder {n m : Nat} (i : Fin n) : IPSPolynomial n m :=
  MvPolynomial.X (Sum.inr (Sum.inr i))

/-- Explicitly linear in every clause and Boolean-axiom placeholder. -/
def placeholderLinearForm {n m : Nat}
    (clauseCoeff : Fin m → Poly (Fin n))
    (booleanCoeff : Fin n → Poly (Fin n)) : IPSPolynomial n m :=
  (∑ j : Fin m,
    embedOriginalVariables (clauseCoeff j) * clausePlaceholder j) +
  (∑ i : Fin n,
    embedOriginalVariables (booleanCoeff i) * booleanPlaceholder i)

def PlaceholderLinear {n m : Nat} (c : ArithmeticDAG (IPSVariable n m))
    (o : Nat) : Prop :=
  ∃ clauseCoeff : Fin m → Poly (Fin n),
    ∃ booleanCoeff : Fin n → Poly (Fin n),
      dagPoly c o = placeholderLinearForm clauseCoeff booleanCoeff

def zeroPlaceholderSubstitution {n m : Nat} :
    IPSVariable n m → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl _) => 0
  | Sum.inr (Sum.inr _) => 0

def generatorSubstitution {n : Nat} (φ : CNF n) :
    IPSVariable n φ.length → Poly (Fin n)
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr (Sum.inl j) => cnfFalsity φ j
  | Sum.inr (Sum.inr i) => booleanAxiom i

/-- Both exact formal IPS identities are required of the same DAG output. -/
def FormalIPSCertificate {n : Nat} (φ : CNF n)
    (c : ArithmeticDAG (IPSVariable n φ.length)) (o : Nat) : Prop :=
  o ∈ c.outputs ∧
    MvPolynomial.aeval
      (zeroPlaceholderSubstitution (n := n) (m := φ.length)) (dagPoly c o) = 0 ∧
    MvPolynomial.aeval (generatorSubstitution φ) (dagPoly c o) = 1

/-- A self-delimiting binary integer code: unary digit count followed by digits. -/
def natBits (n : Nat) : List Bool :=
  let digits := (Nat.toDigits 2 n).map (fun c => c == '1')
  List.replicate digits.length true ++ [false] ++ digits

def literalBits {n : Nat} (lit : Literal n) : List Bool :=
  [lit.2] ++ natBits lit.1.val

def clauseBits {n : Nat} (clause : Clause n) : List Bool :=
  natBits clause.card ++ clause.toList.flatMap literalBits

def cnfBits {n : Nat} (φ : CNF n) : List Bool :=
  natBits n ++ natBits φ.length ++ φ.flatMap clauseBits

def variableBits {n m : Nat} : IPSVariable n m → List Bool
  | Sum.inl i => [false, false] ++ natBits i.val
  | Sum.inr (Sum.inl j) => [false, true] ++ natBits j.val
  | Sum.inr (Sum.inr i) => [true, false] ++ natBits i.val

def gateBits {n m : Nat} : Gate (IPSVariable n m) → List Bool
  | .input v => [false, false] ++ variableBits v
  | .zero => [false, true, false]
  | .one => [false, true, true]
  | .add a b => [true, false] ++ natBits a ++ natBits b
  | .mul a b => [true, true] ++ natBits a ++ natBits b

def dagBits {n m : Nat} (c : ArithmeticDAG (IPSVariable n m)) (o : Nat) : List Bool :=
  natBits c.gates.length ++ c.gates.flatMap gateBits ++
    natBits c.outputs.length ++ c.outputs.flatMap natBits ++ natBits o

def AllVariablesUsed {n : Nat} (φ : CNF n) : Prop :=
  ∀ i : Fin n, ∃ clause, clause ∈ φ ∧ i ∈ clauseVariables clause

/-- One deterministic finite Turing machine takes only the CNF, not a
decomposition or width parameter, and produces an encoded formal certificate. -/
def FullClaim : Prop :=
  ∃ machine : Turing.TM2ComputableAux Bool Bool, ∃ K : Nat,
    ∀ (n w : Nat) (φ : CNF n), AllVariablesUsed φ →
      CNFUnsatisfiable φ →
      (∃ tree : DecompositionTree (n + φ.length),
        IsIncidenceTreeDecomposition φ w tree) →
      ∃ (c : ArithmeticDAG (IPSVariable n φ.length)) (o : Nat),
        FormalIPSCertificate φ c o ∧
        PlaceholderLinear c o ∧
        MvPolynomial.totalDegree (dagPoly c o) ≤
          K * (cnfBits φ).length * (Nat.log2 ((cnfBits φ).length + 2) + 1) ∧
        dagGateCount c ≤ 2 ^ (K * (w + 1)) * ((cnfBits φ).length + 2) ^ K ∧
        Nonempty (Turing.TM2OutputsInTime machine.tm
          ((cnfBits φ).map machine.inputAlphabet.invFun)
          (some ((dagBits c o).map machine.outputAlphabet.invFun))
          (2 ^ (K * (w + 1)) * ((cnfBits φ).length + 2) ^ K))

end
end BoundedIncidenceTreewidthIPS


