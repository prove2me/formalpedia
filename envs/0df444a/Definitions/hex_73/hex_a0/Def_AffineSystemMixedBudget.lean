-- Prove2me | Definitions.hex_73.hex_a0.Def_AffineSystemMixedBudget
-- name    : AffineSystemMixedBudget
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:42:33.428121+00:00
-- url     : https://prove2.me/theorems/73a0900a-5166-56d4-829f-1c433bddd376
-- title:
--   Affine expansions, supported CNF, and shared division-free IPS DAGs
-- statement:
--   Def.lean explicitly defines F₂ affine forms, their formal polynomial interpretation, arbitrary original constraints and their supplied constant linear-combination matrix, finite CNF clauses and falsification polynomials, Boolean-assignment unsatisfiability of the affine system with the CNF, all IPS placeholder substitutions, placeholder-linearity, joint total degree, and a finite topologically ordered arithmetic DAG with shared references, binary addition/multiplication, counted zero/one constant gates, no division, and an input-plus-gate node count. The open statement gives one absolute constant and the explicit 2^|U|(m+|U|+1) node bound; no proof budget replaces the DAG-size assertion.
-- source:
--   Research candidate event P06:360, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators

namespace AffineSystemMixedBudget

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev Literal (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Finset (Literal n)

/-- A formally affine polynomial over F₂. -/
structure AffineForm (n : ℕ) where
  constant : F2
  coeff : Fin n → F2

def AffineForm.toPoly {n : ℕ} (A : AffineForm n) : Poly n :=
  MvPolynomial.C A.constant + ∑ i, MvPolynomial.C (A.coeff i) * MvPolynomial.X i

def boolValue (v : Bool) : F2 := if v then 1 else 0

def falseLiteral {n : ℕ} (lit : Literal n) : Poly n :=
  if lit.2 then 1 + MvPolynomial.X lit.1 else MvPolynomial.X lit.1

def violation {n : ℕ} (clause : Clause n) : Poly n :=
  ∏ lit ∈ clause, falseLiteral lit

def booleanAxiom {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i)^2 + MvPolynomial.X i

def evalBool {n : ℕ} (p : Poly n) (x : Fin n → Bool) : F2 :=
  MvPolynomial.eval₂ (RingHom.id F2) (fun i => boolValue (x i)) p

/-- All clause literals are among the designated variables U. -/
def ClausesSupportedOn {n c : ℕ} (U : Finset (Fin n))
    (clauses : Fin c → Clause n) : Prop :=
  ∀ j lit, lit ∈ clauses j → lit.1 ∈ U

def AffineCNFUnsatisfiable {n c k : ℕ} (rows : Fin k → AffineForm n)
    (clauses : Fin c → Clause n) : Prop :=
  ¬ ∃ x : Fin n → Bool,
    (∀ r, evalBool ((rows r).toPoly) x = 0) ∧
    (∀ j, evalBool (violation (clauses j)) x = 0)

def matrixNonzeroCount {p k : ℕ} (t : Fin k → Fin p → F2) : ℕ :=
  (Finset.univ.filter fun ij : Fin k × Fin p => t ij.1 ij.2 ≠ 0).card

def polynomialInputSize {n : ℕ} (p : Poly n) : ℕ :=
  p.support.card * (n + 1) + ∑ e ∈ p.support, ∑ i : Fin n, e i

abbrev CertVar (n p c : ℕ) := Fin n ⊕ (Fin p ⊕ (Fin c ⊕ Fin n))
abbrev CertPoly (n p c : ℕ) := MvPolynomial (CertVar n p c) F2
abbrev Placeholder (p c n : ℕ) := Fin p ⊕ (Fin c ⊕ Fin n)

def placeholderVariable {n p c : ℕ} (v : Placeholder p c n) : CertPoly n p c :=
  MvPolynomial.X (Sum.inr v)

def placeholderLinear {n p c : ℕ} (q : Placeholder p c n → Poly n) : CertPoly n p c :=
  ∑ v, MvPolynomial.rename Sum.inl (q v) * placeholderVariable v

def setAllPlaceholdersZero {n p c : ℕ} (C : CertPoly n p c) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | .inl i => MvPolynomial.X i
      | .inr _ => 0) C

def substituteAxioms {n p c : ℕ} (raw : Fin p → Poly n)
    (clauses : Fin c → Clause n) (C : CertPoly n p c) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | .inl i => MvPolynomial.X i
      | .inr (.inl j) => raw j
      | .inr (.inr (.inl j)) => violation (clauses j)
      | .inr (.inr (.inr i)) => booleanAxiom i) C

/-- A finite topologically ordered arithmetic DAG. Every gate points only to
an input or an earlier gate, so references share nodes and never use division. -/
inductive Gate
  | zero
  | one
  | add (left right : ℕ)
  | mul (left right : ℕ)

def Gate.eval {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (g : Gate) (values : List α) : α :=
  match g with
  | .zero => 0
  | .one => 1
  | .add l r => values[l]?.getD 0 + values[r]?.getD 0
  | .mul l r => values[l]?.getD 0 * values[r]?.getD 0

/-- Inputs and every arithmetic gate count as nodes; pointers can share any
earlier node, while binary arithmetic gates have fan-in two. -/
structure ArithmeticDAG (v : ℕ) where
  gates : List Gate
  output : ℕ
  earlier : ∀ i (_hi : i < gates.length),
    match gates[i]? with
    | none => False
    | some (.zero) => True
    | some (.one) => True
    | some (.add l r) => l < v + i ∧ r < v + i
    | some (.mul l r) => l < v + i ∧ r < v + i
  outputBound : output < v + gates.length


def dagNodeCount {v : ℕ} (D : ArithmeticDAG v) : ℕ := v + D.gates.length

def ArithmeticDAG.eval {v : ℕ} {α : Type} [Zero α] [One α] [Add α] [Mul α]
    (D : ArithmeticDAG v) (inputs : Fin v → α) : α :=
  let initial := List.ofFn inputs
  let values := D.gates.foldl (fun values gate => values ++ [gate.eval values]) initial
  values[D.output]?.getD 0

def PlaceholderLinear {n p c : ℕ} (C : CertPoly n p c) : Prop :=
  ∃ q : Placeholder p c n → Poly n, C = placeholderLinear q

def jointDegreeAtMost {n p c : ℕ} (C : CertPoly n p c) (d : ℕ) : Prop :=
  C.totalDegree ≤ d

/-- Each listed affine row is the supplied constant linear combination of
the original constraint polynomials. -/
def AffineExpansionInput {n p k : ℕ} (raw : Fin p → Poly n)
    (rows : Fin k → AffineForm n) (t : Fin k → Fin p → F2) : Prop :=
  ∀ r, (rows r).toPoly = ∑ j, MvPolynomial.C (t r j) * raw j

def UnsatInput {n p c k : ℕ} (U : Finset (Fin n))
    (raw : Fin p → Poly n) (clauses : Fin c → Clause n)
    (rows : Fin k → AffineForm n) (t : Fin k → Fin p → F2) : Prop :=
  ClausesSupportedOn U clauses ∧ AffineExpansionInput raw rows t ∧
  AffineCNFUnsatisfiable rows clauses

/-- Includes variable/constraint/row/clause counts, literal occurrences,
polynomial support and exponent data, and nonzero affine expansion entries. -/
def inputEncodingSize {n p c k : ℕ} (U : Finset (Fin n))
    (raw : Fin p → Poly n) (clauses : Fin c → Clause n)
    (rows : Fin k → AffineForm n) (t : Fin k → Fin p → F2) : ℕ :=
  n + p + c + k + U.card +
    matrixNonzeroCount t * (k + p + 1) +
    (∑ j, polynomialInputSize (raw j)) +
    (∑ j, (clauses j).card * (n + 1)) +
    (∑ r : Fin k, ((if (rows r).constant = 0 then 0 else 1) +
      (Finset.univ.filter fun i : Fin n => (rows r).coeff i ≠ 0).card * (n + 1)))

def decodedVariable {n p c : ℕ} (i : Fin (n + p + c + n)) : CertVar n p c :=
  if h₁ : i.val < n then
    Sum.inl ⟨i.val, h₁⟩
  else if h₂ : i.val < n + p then
    Sum.inr (Sum.inl ⟨i.val - n, by omega⟩)
  else if h₃ : i.val < n + p + c then
    Sum.inr (Sum.inr (Sum.inl ⟨i.val - n - p, by omega⟩))
  else
    Sum.inr (Sum.inr (Sum.inr ⟨i.val - n - p - c, by omega⟩))

def decodedInput {n p c : ℕ} (i : Fin (n + p + c + n)) : CertPoly n p c :=
  MvPolynomial.X (decodedVariable i)

def placeholderLinearInDAG {n p c : ℕ} (D : ArithmeticDAG (n + p + c + n)) : Prop :=
  PlaceholderLinear (D.eval (fun i => decodedInput i))

def MixedBudgetStatement : Prop :=
  ∃ K : ℕ, 0 < K ∧
    ∀ (n p c k : ℕ) (U : Finset (Fin n))
      (raw : Fin p → Poly n) (clauses : Fin c → Clause n)
      (rows : Fin k → AffineForm n) (t : Fin k → Fin p → F2),
      UnsatInput U raw clauses rows t →
      ∃ D : ArithmeticDAG (n + p + c + n),
        placeholderLinearInDAG D ∧
        setAllPlaceholdersZero (D.eval (fun i => decodedInput i)) = 0 ∧
        substituteAxioms raw clauses (D.eval (fun i => decodedInput i)) = 1 ∧
        jointDegreeAtMost (D.eval (fun i => decodedInput i)) (U.card + 1) ∧
        dagNodeCount D ≤ K * 2 ^ U.card *
          (inputEncodingSize U raw clauses rows t + U.card + 1)

end AffineSystemMixedBudget


