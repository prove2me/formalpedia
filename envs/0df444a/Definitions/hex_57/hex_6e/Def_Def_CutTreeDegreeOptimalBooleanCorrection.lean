-- Prove2me | Definitions.hex_57.hex_6e.Def_Def_CutTreeDegreeOptimalBooleanCorrection
-- name    : Def_CutTreeDegreeOptimalBooleanCorrection
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:29:52.00163+00:00
-- url     : https://prove2.me/theorems/576ec232-64eb-5220-9fee-946dcc3f8c8a
-- title:
--   Explicit factor/tree encodings and a shared-DAG output machine
-- statement:
--   Def.lean defines exponent-compression multilinearization using Finsupp.mapRange; factors as finite sets of monomial support bitmaps; self-delimiting binary natural numbers, fixed-width monomial bitmaps, and prefix-coded strict trees with each leaf's factor index. inputLength is the exact size of the complete n,m,factor,tree bitstream, including tree labels. The cut boundary is the variable-support intersection between the subtree factors and its complement. Strict full trees prohibit empty children and allow only the empty tree for m=0. ArithmeticDAG is a topologically ordered shared DAG with per-wire polynomial semantics and n+1 designated outputs; dagBits serializes gate count, ordered tagged gates, output count, and output references. FullClaim quantifies one Bool-to-Bool TM2ComputableAux and one C, requires the machine to emit that DAG encoding within the explicit width-sensitive time bound, and requires exact remainder, formal identity, degree bounds, gate bound, and exact zero/empty boundary outputs. This is an open proposition with no proof supplied.
-- source:
--   Research candidate NOTE:272, P06 continuation 2026-11-28 cut contraction

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Computability.TuringMachine.Computable
import Mathlib.Data.Nat.Digits.Defs

noncomputable section

namespace CutTreeDegreeOptimalBooleanCorrection

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

/-- An explicit sparse multilinear factor: each listed monomial is encoded by
its `n`-bit variable-support bitmap; membership means coefficient one in F₂. -/
abbrev ExplicitFactor (n : ℕ) := Finset (Finset (Fin n))

def factorPoly {n : ℕ} (A : ExplicitFactor n) : Poly n :=
  ∑ s ∈ A, ∏ i ∈ s, MvPolynomial.X i

def compressedExponent {n : ℕ} (e : Fin n →₀ ℕ) : Fin n →₀ ℕ :=
  Finsupp.mapRange (fun k : ℕ => if k = 0 then 0 else 1) (by simp) e

/-- Formal multilinearization: each exponent in each monomial support is
replaced by its positive-support indicator, with coefficients preserved. -/
def multilinearize {n : ℕ} (p : Poly n) : Poly n :=
  p.support.sum (fun e =>
    MvPolynomial.monomial (compressedExponent e) (p.coeff e))

def IsMultiAffine {n : ℕ} (p : Poly n) : Prop :=
  ∀ e ∈ p.support, ∀ i : Fin n, e i ≤ 1
def factorVariables {n : ℕ} (A : ExplicitFactor n) : Finset (Fin n) :=
  A.biUnion (fun s => s)

/-- A full binary factor tree, with an empty-tree case for the empty product. -/
inductive FactorTree (m : ℕ) where
  | empty : FactorTree m
  | leaf (factor : Fin m) : FactorTree m
  | node (left right : FactorTree m) : FactorTree m
  deriving DecidableEq, Repr

namespace FactorTree

def leafList {m : ℕ} : FactorTree m → List (Fin m)
  | .empty => []
  | .leaf j => [j]
  | .node l r => leafList l ++ leafList r

def leafSet {m : ℕ} (t : FactorTree m) : Finset (Fin m) := t.leafList.toFinset

def nodes {m : ℕ} : FactorTree m → List (FactorTree m)
  | .empty => []
  | t@(.leaf _) => [t]
  | t@(.node l r) => t :: nodes l ++ nodes r

/-- Every internal node has two nonempty full subtrees. The empty tree is
admitted only for the empty factor product. -/
def IsStrictFull {m : ℕ} : FactorTree m → Prop
  | .empty => m = 0
  | .leaf _ => True
  | .node l r =>
      l ≠ FactorTree.empty ∧ r ≠ FactorTree.empty ∧
        IsStrictFull l ∧ IsStrictFull r
end FactorTree

/-- Self-delimiting binary natural: unary digit-count, separator, then the
base-two digits. -/
def natBits (k : ℕ) : List Bool :=
  let digits := (Nat.toDigits 2 k).map (fun c => c == '1')
  List.replicate digits.length true ++ [false] ++ digits

def monomialBits {n : ℕ} (s : Finset (Fin n)) : List Bool :=
  List.ofFn (fun i : Fin n => decide (i ∈ s))

def factorBits {n : ℕ} (A : ExplicitFactor n) : List Bool :=
  natBits A.card ++ A.toList.flatMap monomialBits

def treeBits {m : ℕ} : FactorTree m → List Bool
  | .empty => [false, false]
  | .leaf j => [false, true] ++ natBits j.val
  | .node l r => [true] ++ treeBits l ++ treeBits r

def inputBits {n m : ℕ} (A : Fin m → ExplicitFactor n)
    (t : FactorTree m) : List Bool :=
  natBits n ++ natBits m ++
    (List.ofFn (fun j : Fin m => factorBits (A j))).flatten ++ treeBits t

def productOn {n m : ℕ} (A : Fin m → ExplicitFactor n)
    (s : Finset (Fin m)) : Poly n :=
  ∏ j ∈ s, factorPoly (A j)

def allVariables {n m : ℕ} (A : Fin m → ExplicitFactor n)
    (s : Finset (Fin m)) : Finset (Fin n) :=
  s.biUnion (fun j => factorVariables (A j))

/-- Variables occurring on both sides of the factor cut induced by a subtree. -/
def cutBoundary {n m : ℕ} (A : Fin m → ExplicitFactor n)
    (t : FactorTree m) : Finset (Fin n) :=
  allVariables A t.leafSet ∩ allVariables A (Finset.univ \ t.leafSet)

def maxCutWidth {n m : ℕ} (A : Fin m → ExplicitFactor n)
    (t : FactorTree m) : ℕ :=
  (t.nodes.map (fun s => (cutBoundary A s).card)).foldl max 0

/-- Exact size of the self-delimiting input bitstream, including factor and
tree records, variable labels, and all monomial bitmap bits. -/
def inputLength {n m : ℕ} (A : Fin m → ExplicitFactor n)
    (t : FactorTree m) : ℕ :=
  (inputBits A t).length

def factorDegree {n : ℕ} (A : ExplicitFactor n) : ℕ :=
  (factorPoly A).totalDegree

def totalFactorDegree {n m : ℕ} (A : Fin m → ExplicitFactor n) : ℕ :=
  ∑ j : Fin m, factorDegree (A j)

inductive GateKind where
  | zero | one | add | mul
  deriving DecidableEq, Repr
structure DagGate (n g : ℕ) where
  kind : GateKind
  left : Fin (n + g)
  right : Fin (n + g)

def GateBefore {n g : ℕ} (i : Fin g) (k : DagGate n g) : Prop :=
  match k.kind with
  | .zero | .one => True
  | .add | .mul => k.left.val < n + i.val ∧ k.right.val < n + i.val

/-- A finite shared arithmetic DAG. Input wires are the variables; each
subsequent wire is a constant or a binary addition/multiplication gate. -/
structure ArithmeticDAG (n g o : ℕ) where
  gates : Fin g → DagGate n g
  topological : ∀ i, GateBefore i (gates i)
  outputs : Fin o → Fin (n + g)
  values : (Fin (n + g) → Poly n)
  inputValues : ∀ i : Fin n, values (Fin.castAdd g i) = MvPolynomial.X i
  gateValues : ∀ i : Fin g,
    values (Fin.natAdd n i) =
      match (gates i).kind with
      | .zero => 0
      | .one => 1
      | .add => values (gates i).left + values (gates i).right
      | .mul => values (gates i).left * values (gates i).right

def ArithmeticDAG.gateCount {n g o : ℕ} (_ : ArithmeticDAG n g o) : ℕ := g

def ArithmeticDAG.outputValue {n g o : ℕ} (D : ArithmeticDAG n g o)
    (i : Fin o) : Poly n := D.values (D.outputs i)

def gateBits {n g : ℕ} (k : DagGate n g) : List Bool :=
  match k.kind with
  | .zero => [false, false]
  | .one => [false, true]
  | .add => [true, false] ++ natBits k.left.val ++ natBits k.right.val
  | .mul => [true, true] ++ natBits k.left.val ++ natBits k.right.val

/-- Self-delimiting output encoding: gate count, tagged gates in topological
order, output count, and output wire references. -/
def dagBits {n g o : ℕ} (D : ArithmeticDAG n g o) : List Bool :=
  natBits g ++
    (List.ofFn (fun i : Fin g => gateBits (D.gates i))).flatten ++
    natBits o ++
    (List.ofFn (fun i : Fin o => natBits (D.outputs i).val)).flatten

def boolAxiom {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i)^2 + MvPolynomial.X i

/-- One result of a uniform certificate generator. -/
abbrev Certificate (n : ℕ) := Σ g : ℕ, ArithmeticDAG n g (n + 1)

def CertificateCorrect {n m g : ℕ} (C : ℕ)
    (A : Fin m → ExplicitFactor n) (t : FactorTree m)
    (D : ArithmeticDAG n g (n + 1)) : Prop :=
  D.outputValue ⟨0, by omega⟩ = multilinearize (productOn A Finset.univ) ∧
  IsMultiAffine (D.outputValue ⟨0, by omega⟩) ∧
  D.outputValue ⟨0, by omega⟩ +
    (∑ i : Fin n, boolAxiom i *
      D.outputValue ⟨i.val + 1, by omega⟩) = productOn A Finset.univ ∧
  (D.outputValue ⟨0, by omega⟩).totalDegree ≤ totalFactorDegree A ∧
  (∀ i : Fin n,
    D.outputValue ⟨i.val + 1, by omega⟩ = 0 ∨
      (D.outputValue ⟨i.val + 1, by omega⟩).totalDegree + 2 ≤
        totalFactorDegree A) ∧
  D.gateCount ≤ C *
    (inputLength A t + m * (maxCutWidth A t + 1) + n + 1) *
      2 ^ (2 * maxCutWidth A t) ∧
  (dagBits D).length ≤ C * (g + n + 1) *
    (Nat.log2 (g + n + inputLength A t + 2) + 1) ∧
  (m = 0 →
    D.outputValue ⟨0, by omega⟩ = 1 ∧
      ∀ i : Fin n, D.outputValue ⟨i.val + 1, by omega⟩ = 0) ∧
  ((∃ j : Fin m, A j = ∅) →
    D.outputValue ⟨0, by omega⟩ = 0 ∧
      ∀ i : Fin n, D.outputValue ⟨i.val + 1, by omega⟩ = 0) ∧
  ((productOn A Finset.univ ≠ 0 ∧
      multilinearize (productOn A Finset.univ) = 0) →
    ∀ Q : Fin n → Poly n,
      productOn A Finset.univ = (∑ i : Fin n, boolAxiom i * Q i) →
        ∃ i : Fin n, totalFactorDegree A ≤ (Q i).totalDegree + 2)

/-- One deterministic finite machine reads the complete self-delimiting factor
and tree encoding and emits the self-delimiting shared-DAG encoding. The same
uniform constant controls gate count and construction time. -/
def FullClaim : Prop :=
  ∃ machine : Turing.TM2ComputableAux Bool Bool, ∃ C : ℕ,
    ∀ (n m : ℕ) (A : Fin m → ExplicitFactor n) (t : FactorTree m),
      FactorTree.IsStrictFull t →
      t.leafList.Nodup →
      t.leafSet = Finset.univ →
      ∃ g : ℕ, ∃ D : ArithmeticDAG n g (n + 1),
        CertificateCorrect C A t D ∧
        Nonempty (Turing.TM2OutputsInTime machine.tm
          ((inputBits A t).map machine.inputAlphabet.invFun)
          (some ((dagBits D).map machine.outputAlphabet.invFun))
          (2 ^ (C * (maxCutWidth A t + 1)) *
            (inputLength A t + n + 2) ^ C))
end CutTreeDegreeOptimalBooleanCorrection


