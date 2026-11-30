-- Prove2me | Definitions.hex_f9.hex_6f.Def_Def_BalancedImplicationsLinearMass
-- name    : Def_BalancedImplicationsLinearMass
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:44:05.899581+00:00
-- url     : https://prove2.me/theorems/f96f9ab9-1991-5300-991c-de541eaeb425
-- title:
--   Balanced implication paths and fixed-variable IPS branch synthesis
-- statement:
--   Defines literal/clause falsification polynomials, binary and p-to-complement unit edges, empty-clause and midpoint polynomial identities, joint-degree placeholder-linear certificates, topologically ordered shared circuits, and restricted branch certificates. The final proposition combines a supplied-two-path bound with a general-CNF conditional branch-synthesis bound.
-- source:
--   Research candidate P06:364 and prerequisites P06:362–363; source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped BigOperators

namespace BalancedImplicationsLinearMass

abbrev F2 := ZMod 2
abbrev Literal (n : ℕ) := Fin n × Bool
abbrev Clause (n : ℕ) := Finset (Literal n)
abbrev CNF (n m : ℕ) := Fin m → Clause n
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2
abbrev CertVar (n m : ℕ) := Fin n ⊕ (Fin m ⊕ Fin n)
abbrev CertPoly (n m : ℕ) := MvPolynomial (CertVar n m) F2

/-- A literal is represented by its truth polynomial; the Boolean flag selects
whether the variable or its complement is true. -/
def literalValue {n : ℕ} (l : Literal n) : Poly n :=
  if l.2 then MvPolynomial.X l.1 else 1 + MvPolynomial.X l.1

/- Falsification polynomial of a clause, with repeated literals removed. -/
def clauseViolation {n : ℕ} (c : Clause n) : Poly n :=
  ∏ l ∈ c, (1 + literalValue l)

/- The directed implication edge p → r has falsification polynomial D(p,r). -/
def implicationDefect {n : ℕ} (p r : Poly n) : Poly n := p * (1 + r)

/- Two complementary endpoint literals have the constant-one defect sum in F₂. -/
theorem complementary_endpoint_identity {n : ℕ} (p : Poly n) :
    implicationDefect p (1 + p) + implicationDefect (1 + p) p = 1 := by
  simp [implicationDefect]
  ring_nf
  have h2 : (2 : Poly n) = 0 := by
    have h : (2 : F2) = 0 := by decide
    change MvPolynomial.C (2 : F2) = 0
    rw [h]
    simp
  have h4 : (4 : Poly n) = 0 := by
    have h : (4 : F2) = 0 := by decide
    change MvPolynomial.C (4 : F2) = 0
    rw [h]
    simp
  rw [h4, h2]
  simp

/-- Formal midpoint composition identity used at each balanced split. -/
theorem midpoint_identity {n : ℕ} (p q r : Poly n) :
    implicationDefect p r = (1 + r) * implicationDefect p q +
      p * implicationDefect q r := by
  simp [implicationDefect]
  ring_nf
  have h2 : (2 : Poly n) = 0 := by
    have h : (2 : F2) = 0 := by decide
    change MvPolynomial.C (2 : F2) = 0
    rw [h]
    simp
  rw [h2]
  simp

def placeholder (n m : ℕ) (j : Fin m) : CertPoly n m :=
  MvPolynomial.X (Sum.inr (Sum.inl j))

def booleanPlaceholder (n m : ℕ) (i : Fin n) : CertPoly n m :=
  MvPolynomial.X (Sum.inr (Sum.inr i))

def renameVariables {n m : ℕ} (p : Poly n) : CertPoly n m :=
  MvPolynomial.rename Sum.inl p

def linearIPSForm {n m : ℕ} (clauseCoeff : Fin m → Poly n)
    (booleanCoeff : Fin n → Poly n) : CertPoly n m :=
  (∑ j : Fin m, renameVariables (clauseCoeff j) * placeholder n m j) +
  (∑ i : Fin n, renameVariables (booleanCoeff i) * booleanPlaceholder n m i)

def zeroPlaceholders {n m : ℕ} (p : CertPoly n m) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | Sum.inl i => MvPolynomial.X i
      | Sum.inr _ => 0) p

def booleanAxiom {n : ℕ} (i : Fin n) : Poly n :=
  (MvPolynomial.X i)^2 + MvPolynomial.X i

def substituteAxioms {n m : ℕ} (clauses : Fin m → Poly n) (p : CertPoly n m) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | Sum.inl i => MvPolynomial.X i
      | Sum.inr (Sum.inl j) => clauses j
      | Sum.inr (Sum.inr i) => booleanAxiom i) p

def substituteClauses {n m : ℕ} (clauses : CNF n m) (p : CertPoly n m) : Poly n :=
  substituteAxioms (fun j => clauseViolation (clauses j)) p

def IsPlaceholderLinearIPSCertificate {n m : ℕ} (clauses : CNF n m)
    (degreeBound : ℕ) (cert : CertPoly n m) : Prop :=
  (∃ q : Fin m → Poly n, ∃ r : Fin n → Poly n,
    cert = linearIPSForm q r) ∧
  zeroPlaceholders cert = 0 ∧ substituteClauses clauses cert = 1 ∧
  cert.totalDegree ≤ degreeBound

def emptyClauseCertificate {n m : ℕ} (j : Fin m) : CertPoly n m :=
  placeholder n m j

theorem emptyClause_placeholder_identity {n m : ℕ} (f : CNF n m)
    (j : Fin m) (h : f j = ∅) :
    zeroPlaceholders (emptyClauseCertificate (n := n) j) = (0 : Poly n) ∧
      substituteClauses f (emptyClauseCertificate (n := n) j) = 1 := by
  constructor
  · simp [zeroPlaceholders, emptyClauseCertificate, placeholder]
  · simp [substituteClauses, substituteAxioms, emptyClauseCertificate,
      placeholder, clauseViolation, h]

/- A unit-clause edge runs from a literal to its complement. Its clause
violation is the source literal, and the leaf coefficient repeats that literal. -/
structure PathEdge (n m : ℕ) where
  source : Literal n
  target : Literal n
  clause : Fin m
  unit : Bool

def PathEdge.defect {n m : ℕ} (e : PathEdge n m) : Poly n :=
  implicationDefect (literalValue e.source) (literalValue e.target)

def PathEdge.realizes {n m : ℕ} (f : CNF n m) (e : PathEdge n m) : Prop :=
  if e.unit then
    e.target = (e.source.1, !e.source.2) ∧ clauseViolation (f e.clause) = literalValue e.source
  else
    clauseViolation (f e.clause) =
      implicationDefect (literalValue e.source) (literalValue e.target)

/-- Indexed paths make incidence and endpoints explicit, including repeated
literal unit edges. -/
structure ImplicationPath (n m ℓ : ℕ) where
  formula : CNF n m
  vertex : Fin (ℓ + 1) → Literal n
  edge : Fin ℓ → PathEdge n m
  incident : ∀ i, (edge i).source = vertex (Fin.castSucc i) ∧
    (edge i).target = vertex i.succ
  realizes : ∀ i, (edge i).realizes formula

/-- Prefix product and terminal factor in the path coefficient recurrence.
The unit multiplier is the source literal, turning unit violation p into
the edge defect p² for the edge p → (1+p). -/
def pathCoefficientAt {n m ℓ : ℕ} (p : ImplicationPath n m ℓ) (i : Fin ℓ) : Poly n :=
  (∏ j : Fin ℓ, if j.val < i.val then literalValue (p.vertex (Fin.castSucc j)) else 1) *
  (if i.val + 1 < ℓ then 1 + literalValue (p.vertex (Fin.last ℓ)) else 1) *
  (if (p.edge i).unit then literalValue (p.vertex (Fin.castSucc i)) else 1)

def pathCoefficients {n m ℓ : ℕ} (p : ImplicationPath n m ℓ) : Fin m → Poly n :=
  fun k => ∑ i : Fin ℓ,
    if (p.edge i).clause = k then pathCoefficientAt p i else 0

def pathCertificate {n m ℓ : ℕ} (p : ImplicationPath n m ℓ) : CertPoly n m :=
  linearIPSForm (pathCoefficients p) (fun _ => 0)

/-- Circuit gates have references only to earlier nodes, so this is an
arithmetic-circuit DAG rather than an expanded formula tree. -/
inductive DAGGate (n m k : ℕ) (i : Fin k) where
  | zero | one
  | variable (v : CertVar n m)
  | add (left right : Fin i.val)
  | mul (left right : Fin i.val)

def dagGateCost {n m k : ℕ} {i : Fin k} (g : DAGGate n m k i) : ℕ :=
  match g with
  | .add _ _ | .mul _ _ => 1
  | _ => 0

structure ArithmeticCircuit (n m : ℕ) where
  nodes : (k : ℕ) → (i : Fin k) → DAGGate n m k i
  values : ℕ → CertPoly n m
  correct : ∀ (k : ℕ) (i : Fin k), match nodes k i with
    | .zero => values i.val = 0
    | .one => values i.val = 1
    | .variable v => values i.val = MvPolynomial.X v
    | .add a b => values i.val = values a.val + values b.val
    | .mul a b => values i.val = values a.val * values b.val
  outputK : ℕ
  outputIndex : Fin outputK

def ArithmeticCircuit.output {n m : ℕ} (c : ArithmeticCircuit n m) : CertPoly n m :=
  c.values c.outputIndex.val

def ArithmeticCircuit.gateCount {n m : ℕ} (c : ArithmeticCircuit n m) : ℕ :=
  ∑ i : Fin c.outputK,
    dagGateCost (c.nodes c.outputK i)

/-- The source's asymptotic gate bound is stated as the existence of a
path-independent constant in this explicit topologically ordered DAG model. -/
def ceilLog2 (m : ℕ) : ℕ := if m ≤ 1 then 0 else 1 + Nat.log2 (m - 1)

def sourceDegreeBound (m : ℕ) : ℕ := 2 + ceilLog2 m

def sourceDegreeBoundWithoutUnits (m : ℕ) : ℕ := 1 + ceilLog2 m

def FixedAssignment {n : ℕ} (fixed : Finset (Fin n)) :=
  {i : Fin n // i ∈ fixed} → Bool
noncomputable instance fixedAssignmentFintype {n : ℕ} (fixed : Finset (Fin n)) :
    Fintype (FixedAssignment fixed) := by
  classical
  letI : Fintype {i : Fin n // i ∈ fixed} := inferInstance
  exact Pi.instFintype
def extendAssignment {n : ℕ} (fixed : Finset (Fin n))
    (a : FixedAssignment fixed) : Fin n → Bool :=
  fun i => if h : i ∈ fixed then a ⟨i, h⟩ else false

def restrictPoly {n : ℕ} (fixed : Finset (Fin n)) (a : Fin n → Bool)
    (p : Poly n) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun i => if i ∈ fixed then MvPolynomial.C (if a i then 1 else 0)
      else MvPolynomial.X i) p

def substituteRestrictedAxioms {n m : ℕ} (fixed : Finset (Fin n))
    (a : FixedAssignment fixed) (clauses : Fin m → Poly n)
    (cert : CertPoly n m) : Poly n :=
  MvPolynomial.eval₂ MvPolynomial.C
    (fun v => match v with
      | Sum.inl i => MvPolynomial.X i
      | Sum.inr (Sum.inl j) => clauses j
      | Sum.inr (Sum.inr i) =>
          restrictPoly fixed (extendAssignment fixed a) (booleanAxiom i)) cert

def UnfixedOnly {n : ℕ} (fixed : Finset (Fin n)) (p : Poly n) : Prop :=
  ∀ i ∈ fixed, ∀ e ∈ p.support, e i = 0

def IsBranchIPSCertificate {n m : ℕ} (f : CNF n m)
    (fixed : Finset (Fin n)) (a : FixedAssignment fixed)
    (degreeBound : ℕ) (cert : CertPoly n m) : Prop :=
  (∃ q : Fin m → Poly n, ∃ r : Fin n → Poly n,
    cert = linearIPSForm q r ∧
    (∀ j, UnfixedOnly fixed (q j)) ∧
    (∀ i, UnfixedOnly fixed (r i)) ∧
    (∀ i ∈ fixed, r i = 0)) ∧
  zeroPlaceholders cert = 0 ∧
  substituteRestrictedAxioms fixed a
    (fun j => restrictPoly fixed (extendAssignment fixed a) (clauseViolation (f j)))
    cert = 1 ∧ cert.totalDegree ≤ degreeBound

/-- The cost model shares arithmetic subcircuits; a node counts exactly once,
even if multiple later nodes reference it. -/
def BalancedPathsStatement : Prop :=
  ∃ C : ℕ, ∀ (n m ℓ₁ ℓ₂ : ℕ) (f : CNF n m)
      (left : ImplicationPath n m ℓ₁) (right : ImplicationPath n m ℓ₂),
    left.formula = f → right.formula = f →
    0 < ℓ₁ → 0 < ℓ₂ →
    (∃ p q : Literal n, p.1 = q.1 ∧ p.2 ≠ q.2 ∧
      left.vertex 0 = p ∧ left.vertex (Fin.last ℓ₁) = q ∧
      right.vertex 0 = q ∧ right.vertex (Fin.last ℓ₂) = p) →
    Function.Injective left.vertex →
    Function.Injective right.vertex →
    (∀ j, (f j).card ≤ 2) →
    ∃ c : ArithmeticCircuit n m,
      IsPlaceholderLinearIPSCertificate f (sourceDegreeBound (max ℓ₁ ℓ₂)) c.output ∧
      (((∀ i, (left.edge i).unit = false) ∧ (∀ i, (right.edge i).unit = false)) →
        c.output.totalDegree ≤ sourceDegreeBoundWithoutUnits (max ℓ₁ ℓ₂)) ∧
      c.gateCount ≤ C * (ℓ₁ + ℓ₂)

/-- Conditional branch synthesis: all restrictions to the selected b variables
have placeholder-linear certificates using only the remaining variables.
The lifting degree is b+d. For any deduplicated CNF, deleting fixed literals
via interval products adds a uniformly bounded number of DAG gates. -/
def BranchSynthesisStatement : Prop :=
  ∃ C : ℕ, ∀ (n m : ℕ) (f : CNF n m) (fixed : Finset (Fin n))
      (d : ℕ) (branchGates : FixedAssignment fixed → ℕ),
    (∀ a : FixedAssignment fixed, ∃ branch : CertPoly n m,
      IsBranchIPSCertificate f fixed a d branch ∧
      ∃ c : ArithmeticCircuit n m, c.output = branch ∧
        c.gateCount ≤ branchGates a) →
    ∃ cert : CertPoly n m, ∃ c : ArithmeticCircuit n m,
      c.output = cert ∧
      IsPlaceholderLinearIPSCertificate f (fixed.card + d) cert ∧
      c.gateCount ≤
        (∑ a : FixedAssignment fixed, branchGates a) +
          C * (2 ^ fixed.card) *
            (fixed.card + n + m * (2 * fixed.card + 1) * (1 + Nat.log2 (fixed.card + 1)))
def FullStatement : Prop := BalancedPathsStatement ∧ BranchSynthesisStatement





end BalancedImplicationsLinearMass


