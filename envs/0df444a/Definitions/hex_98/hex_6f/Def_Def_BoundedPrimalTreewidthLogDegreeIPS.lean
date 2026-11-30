-- Prove2me | Definitions.hex_98.hex_6f.Def_Def_BoundedPrimalTreewidthLogDegreeIPS
-- name    : Def_BoundedPrimalTreewidthLogDegreeIPS
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:12:22.894474+00:00
-- url     : https://prove2.me/theorems/986ff9e6-cb34-507d-89ca-73d94d220d9b
-- title:
--   Finite primal tree decompositions and shared-DAG IPS certificates
-- statement:
--   Defines explicit F₂ CNFs and their clause-falsity polynomials, Boolean axioms, a finite rooted binary bag-tree representation with vertex/edge/clause coverage, running intersection and width, topologically ordered shared arithmetic DAGs, formal zero/generator substitutions, placeholder-linearity across both clause and Boolean placeholders, joint semantic total degree, and the source's logarithmic scale. The open claim bounds the same DAG output's two formal IPS identities, degree, and node count.
-- source:
--   P06:368; fixed GitLab source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4: https://gitlab.com/tradecatlabs/vibe-mathing-cn-internal/-/blob/9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4/research-archive/math-seats/live/2026-11-29/P06v220261129T231945Z01-P06v220261129T231945Z01.jsonl#L1

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic

namespace BoundedPrimalTreewidthLogDegreeIPS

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

def primalEdge {n : Nat} (φ : CNF n) (u v : Fin n) : Prop :=
  u ≠ v ∧ ∃ clause, clause ∈ φ ∧
    u ∈ clauseVariables clause ∧ v ∈ clauseVariables clause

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

/-- Standard primal-graph tree-decomposition conditions, with explicit coverage
of every clause's variable set (the clause variables form a primal clique). -/
def IsPrimalTreeDecomposition {n : Nat} (φ : CNF n) (w : Nat)
    (tree : DecompositionTree n) : Prop :=
  (∀ x : Fin n, variableOccurs x tree) ∧
    (∀ u v : Fin n, primalEdge φ u v →
      ∃ bag, bag ∈ treeBags tree ∧ u ∈ bag ∧ v ∈ bag) ∧
    (∀ x : Fin n, runningIntersection x tree) ∧
    (∀ bag, bag ∈ treeBags tree → bag.card ≤ w + 1) ∧
    (∀ clause, clause ∈ φ →
      ∃ bag, bag ∈ treeBags tree ∧ clauseVariables clause ⊆ bag)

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

def logarithmicScale (n w : Nat) : Nat :=
  (w + 1) * (Nat.log2 (n + 1) + 1)

/-- Open source assertion. The two identities, placeholder-linearity, semantic
total degree, and gate bound all refer to one selected output of one shared DAG. -/
def FullClaim : Prop :=
  ∃ K : Nat, ∀ (n w : Nat) (φ : CNF n),
    2 ≤ n →
    CNFUnsatisfiable φ →
    (∃ tree : DecompositionTree n, IsPrimalTreeDecomposition φ w tree) →
    ∃ (c : ArithmeticDAG (IPSVariable n φ.length)) (o : Nat),
      FormalIPSCertificate φ c o ∧
      PlaceholderLinear c o ∧
      MvPolynomial.totalDegree (dagPoly c o) ≤ K * logarithmicScale n w ∧
      dagGateCount c ≤ 2 ^ (K * logarithmicScale n w)

end
end BoundedPrimalTreewidthLogDegreeIPS


