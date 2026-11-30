-- Prove2me | Definitions.hex_55.hex_ae.Def_T69P06SharedXor
-- name    : T69P06SharedXor
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T12:08:02.997639+00:00
-- url     : https://prove2.me/theorems/55ae2256-8623-5db4-b3a4-423dd15243d3
-- title:
--   Shared acyclic XOR network with canonical local truth-table CNF
-- statement:
--   Models an ordered XOR DAG and its gate/output affine residuals. Clause indices are generated canonically by the residual owner and a falsifying assignment to that residual's exact support, zero-extended outside the support. Their indicator polynomials use X at forbidden value one and 1+X at forbidden value zero. The target asserts the existence of the IPS circuit and unique gate extension; it assumes no arbitrary clause encoding or residual-expansion identity.
-- source:
--   Research candidate event P06:359, source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.BigOperators

noncomputable section

namespace SharedXorDagDegreeOne

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

/-- A node reference in a network with `n` external inputs and `g` XOR gates. -/
abbrev NodeRef (n g : ℕ) := Fin (n + g)

/-- Each gate XORs two earlier wires. Repeated wires are allowed and cancel over F₂. -/
structure XorDag (n g : ℕ) where
  left : Fin g → NodeRef n g
  right : Fin g → NodeRef n g
  leftEarlier : ∀ i, left i < n + i.val
  rightEarlier : ∀ i, right i < n + i.val

/-- An affine constraint on the input and gate wires. -/
structure AffineConstraint (v : ℕ) where
  coeff : Fin v → F2
  constant : F2

def AffineConstraint.eval {v : ℕ} (q : AffineConstraint v) (x : Fin v → F2) : F2 :=
  (∑ i, q.coeff i * x i) + q.constant

/-- Gate equations followed by the requested affine output constraints. -/
def XorDag.equations {n g o : ℕ} (D : XorDag n g)
    (outputs : Fin o → AffineConstraint (n + g)) :
    Fin g ⊕ Fin o → AffineConstraint (n + g) := by
  intro j
  cases j with
  | inl i =>
      exact ⟨fun k => (if k = ⟨n + i.val, by omega⟩ then 1 else 0) +
        (if k = D.left i then 1 else 0) + (if k = D.right i then 1 else 0), 0⟩
  | inr i => exact outputs i

/-- Evaluate a referenced input or gate wire under a proposed gate assignment. -/
def XorDag.wireValue {n g : ℕ}
    (x : Fin n → F2) (y : Fin g → F2) (k : NodeRef n g) : F2 :=
  if h : k.val < n then x ⟨k.val, h⟩ else y ⟨k.val - n, by omega⟩

/-- A gate assignment obeys each two-input XOR gate in the DAG. -/
def XorDag.GateExtension {n g : ℕ} (D : XorDag n g)
    (x : Fin n → F2) (y : Fin g → F2) : Prop :=
  ∀ i, y i = XorDag.wireValue x y (D.left i) + XorDag.wireValue x y (D.right i)

def XorDag.HasUniqueGateExtension {n g : ℕ} (D : XorDag n g) : Prop :=
  ∀ x : Fin n → F2, ∃! y : Fin g → F2, D.GateExtension x y


/-- A clause is the unique zero-extended assignment to a residual's exact
support on which that residual is one. -/
structure ClauseIndex {v : ℕ} {ι : Type} [Fintype ι]
    (eqs : ι → AffineConstraint v) where
  owner : ι
  assignment : Fin v → F2
  violates : (eqs owner).eval assignment = 1
  zeroOutsideSupport : ∀ k, (eqs owner).coeff k = 0 → assignment k = 0

instance clauseIndexFinite {v : ℕ} {ι : Type} [Fintype ι]
    (eqs : ι → AffineConstraint v) : Finite (ClauseIndex eqs) :=
  Finite.of_injective (fun j : ClauseIndex eqs => (j.owner, j.assignment)) (by
    intro a b h
    cases a with
    | mk ownerA assignmentA violatesA zeroA =>
      cases b with
      | mk ownerB assignmentB violatesB zeroB =>
        simp_all)

noncomputable instance clauseIndexFintype {v : ℕ} {ι : Type} [Fintype ι]
    (eqs : ι → AffineConstraint v) : Fintype (ClauseIndex eqs) :=
  Fintype.ofFinite _

/-- The standard forbidden-assignment indicator: it evaluates to one exactly
when the wire assignment agrees with this clause's forbidden values. -/
def ClauseIndex.violationPolynomial {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} (j : ClauseIndex eqs) :
    MvPolynomial (Fin v) F2 :=
  ∏ k : Fin v,
    if (eqs j.owner).coeff k = 0 then 1
    else if j.assignment k = 1 then MvPolynomial.X k else 1 + MvPolynomial.X k

inductive Circuit (V : Type)
  | variable (v : V)
  | zero
  | one
  | add (left right : Circuit V)
  | mul (left right : Circuit V)

def Circuit.size {V : Type} : Circuit V → ℕ
  | .variable _ | .zero | .one => 1
  | .add l r | .mul l r => 1 + l.size + r.size

def Circuit.eval {V : Type} : Circuit V → MvPolynomial V F2
  | .variable v => MvPolynomial.X v
  | .zero => 0
  | .one => 1
  | .add l r => l.eval + r.eval
  | .mul l r => l.eval * r.eval

/-- Substitute each canonically generated clause placeholder by its
forbidden-assignment polynomial, leaving wire variables unchanged. -/
def clauseSubstitution {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v} :
    Fin v ⊕ ClauseIndex eqs → MvPolynomial (Fin v) F2
  | .inl k => MvPolynomial.X k
  | .inr j => j.violationPolynomial

def zeroPlaceholderSubstitution {v : ℕ} {ι : Type} [Fintype ι] :
    Fin v ⊕ ι → MvPolynomial (Fin v) F2
  | .inl k => MvPolynomial.X k
  | .inr _ => 0

def IsIPSRefutation {v : ℕ} {ι : Type} [Fintype ι]
    {eqs : ι → AffineConstraint v}
    (C : Circuit (Fin v ⊕ ClauseIndex eqs)) : Prop :=
  MvPolynomial.eval₂ MvPolynomial.C
      (zeroPlaceholderSubstitution (ι := ClauseIndex eqs)) C.eval = 0 ∧
    MvPolynomial.eval₂ MvPolynomial.C (clauseSubstitution (eqs := eqs)) C.eval = 1

/-- No assignment to all input and gate wires satisfies every gate and output
residual. -/
def Inconsistent {v : ℕ} {ι : Type} [Fintype ι]
    (eqs : ι → AffineConstraint v) : Prop :=
  ¬ ∃ x : Fin v → F2, ∀ i, (eqs i).eval x = 0


/-- An inconsistent affine output system on a shared XOR DAG has a linear-size,
degree-one IPS refutation for the canonical local truth-table CNF. Clauses are
generated from the falsifying assignments to every gate/output residual; the
existence of the encoding is not an additional hypothesis. -/
def FullClaim : Prop :=
  ∀ (n g o : ℕ) (D : XorDag n g)
    (outputs : Fin o → AffineConstraint (n + g)),
    let eqs := XorDag.equations D outputs
    D.HasUniqueGateExtension ∧
    (Inconsistent eqs →
      ∃ C : Circuit (Fin (n + g) ⊕ ClauseIndex eqs),
        IsIPSRefutation C ∧ C.eval.totalDegree ≤ 1 ∧
        C.size ≤ 2 * Fintype.card (ClauseIndex eqs) + 1)


end SharedXorDagDegreeOne


