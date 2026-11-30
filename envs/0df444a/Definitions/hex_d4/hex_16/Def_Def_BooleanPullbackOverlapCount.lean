-- Prove2me | Definitions.hex_d4.hex_16.Def_Def_BooleanPullbackOverlapCount
-- name    : Def_BooleanPullbackOverlapCount
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T13:56:42.329484+00:00
-- url     : https://prove2.me/theorems/d416ca9d-119d-5a70-9c6b-1618112fb815
-- title:
--   Boolean definition DAG, full Tseitin extension system, and formal shared-circuit IPS pullback
-- statement:
--   Defines the topological Boolean DAG and overlap accounting, actual formal gate polynomials and unfolded leaves, and a shared arithmetic-circuit DAG with semantic evaluation. The extension system contains original constraints including original Boolean axioms, all wire Boolean axioms, and standard gate-local Tseitin clauses. Formal local-placeholder corrections must satisfy zero and actual substitution compatibility. The returned shared circuit is exactly the substituted source, preserves the original placeholders and any original root assertion, satisfies both formal IPS identities and the advertised uniform size and degree bounds. No proof is supplied.
-- source:
--   Research candidate P06:377 and P06:372-376; event P06:v2:20261130T005945Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic

noncomputable section

namespace BooleanPullbackOverlapCount

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

/-- A wire is either an original Boolean input or one of the ordered definition gates. -/
abbrev Wire (n g : ℕ) := Fin (n + g)

inductive BoolOp
  | and
  | or
  | neg
  deriving DecidableEq, Repr

/-- Ordered fan-in-at-most-two Boolean definition DAG. Unary negation uses only `left`;
`right` is ignored there. Every gate reads only earlier wires, so sharing is allowed. -/
structure BoolDag (n g : ℕ) where
  op : Fin g → BoolOp
  left : Fin g → Wire n g
  right : Fin g → Wire n g
  leftEarlier : ∀ i, left i < n + i.val
  rightEarlier : ∀ i, op i ≠ BoolOp.neg → right i < n + i.val
  /-- Exact original-variable supports, supplied with their recursive gate equations. -/
  support : Wire n g → Finset (Fin n)
  inputSupport : ∀ i : Fin n, support ⟨i.val, by omega⟩ = {i}
  gateSupport : ∀ j : Fin g,
    support ⟨n + j.val, by omega⟩ =
      support (left j) ∪ (if op j = BoolOp.neg then ∅ else support (right j))

def BoolDag.overlapGate {n g : ℕ} (D : BoolDag n g) (j : Fin g) : Bool :=
  decide (D.op j ≠ BoolOp.neg ∧
    (D.support (D.left j) ∩ D.support (D.right j)).Nonempty)

/-- Number of overlapping binary gates on the longest definition path to each wire.
The equations are part of the witness, making the path condition explicit and checkable. -/
structure OverlapAccounting {n g : ℕ} (D : BoolDag n g) where
  depth : Wire n g → ℕ
  inputDepth : ∀ i : Fin n, depth ⟨i.val, by omega⟩ = 0
  gateDepth : ∀ j : Fin g,
    depth ⟨n + j.val, by omega⟩ =
      (if D.overlapGate j then 1 else 0) +
        max (depth (D.left j))
          (if D.op j = BoolOp.neg then 0 else depth (D.right j))

def OverlapAccounting.Respects {n g : ℕ} {D : BoolDag n g}
    (A : OverlapAccounting D) (k : ℕ) : Prop :=
  ∀ w, A.depth w ≤ k

/- A fuel-bounded evaluator follows only earlier gate references, keeping the DAG
   representation shared in its input while defining its formal polynomial semantics. -/
def wirePolynomialFuel {n g : ℕ} (D : BoolDag n g) :
    ℕ → Wire n g → Poly n
  | 0, w => if h : w.val < n then MvPolynomial.X ⟨w.val, h⟩ else 0
  | fuel + 1, w =>
      if h : w.val < n then MvPolynomial.X ⟨w.val, h⟩ else
        let j : Fin g := ⟨w.val - n, by omega⟩
        let p := wirePolynomialFuel D fuel (D.left j)
        let q := wirePolynomialFuel D fuel (D.right j)
        match D.op j with
        | BoolOp.and => p * q
        | BoolOp.or => p + q + p * q
        | BoolOp.neg => 1 + p

def wirePolynomial {n g : ℕ} (D : BoolDag n g) (w : Wire n g) : Poly n :=
  wirePolynomialFuel D (n + g) w

def unfoldedLeafCountFuel {n g : ℕ} (D : BoolDag n g) :
    ℕ → Wire n g → Fin n → ℕ
  | 0, w, x => if w.val = x.val then 1 else 0
  | fuel + 1, w, x =>
      if h : w.val < n then (if w.val = x.val then 1 else 0) else
        let j : Fin g := ⟨w.val - n, by omega⟩
        unfoldedLeafCountFuel D fuel (D.left j) x +
          if D.op j = BoolOp.neg then 0
          else unfoldedLeafCountFuel D fuel (D.right j) x

def unfoldedLeafCount {n g : ℕ} (D : BoolDag n g) (w : Wire n g) (x : Fin n) : ℕ :=
  unfoldedLeafCountFuel D (n + g) w x

/-- Standard tree unfolding bound implied by at most `k` overlapping gates on every
root-to-input path: at most `2^k` occurrences of any fixed original input. -/
def PerVariableExpansionBound {n g : ℕ} (D : BoolDag n g)
    (A : OverlapAccounting D) (k : ℕ) : Prop :=
  ∀ w x, A.Respects k → unfoldedLeafCount D w x ≤ 2 ^ k


/-- A binary arithmetic gate references earlier nodes; this permits real DAG sharing. -/
inductive CircuitNode (V : Type) (s : ℕ)
  | input (v : V)
  | zero
  | one
  | add (left right : Fin s)
  | mul (left right : Fin s)

structure CircuitDag (V : Type) where
  gateCount : ℕ
  node : Fin gateCount → CircuitNode V gateCount
  leftEarlier : ∀ i l r, node i = .add l r → l < i
  rightEarlier : ∀ i l r, node i = .add l r → r < i
  mulLeftEarlier : ∀ i l r, node i = .mul l r → l < i
  mulRightEarlier : ∀ i l r, node i = .mul l r → r < i
  value : Fin gateCount → MvPolynomial V F2
  valueSpec : ∀ i, value i =
    match node i with
    | .input v => MvPolynomial.X v
    | .zero => 0
    | .one => 1
    | .add l r => value l + value r
    | .mul l r => value l * value r
  output : Fin gateCount

def CircuitDag.size {V : Type} (C : CircuitDag V) : ℕ := C.gateCount
def CircuitDag.eval {V : Type} (C : CircuitDag V) : MvPolynomial V F2 := C.value C.output

/-- One placeholder for every original constraint, every extension-variable Boolean
axiom, and every clause of each gate's standard Tseitin encoding. Negation's third
clause slot is the zero polynomial (a tautology), so all binary clauses are indexed
uniformly without conflating their placeholders. -/
abbrev ClauseSlot := Fin 3
abbrev ConstraintIndex (n g r : ℕ) :=
  Fin r ⊕ (Fin (n + g) ⊕ (Fin g × ClauseSlot))
abbrev ExtVar (n g r : ℕ) := Fin (n + g) ⊕ ConstraintIndex n g r
abbrev BaseVar (n r : ℕ) := Fin n ⊕ Fin r
abbrev ExtPoly (n g r : ℕ) := MvPolynomial (ExtVar n g r) F2
abbrev BasePoly (n r : ℕ) := MvPolynomial (BaseVar n r) F2

def wireX {n g : ℕ} (w : Wire n g) : MvPolynomial (Wire n g) F2 :=
  MvPolynomial.X w

/-- Falsifying-assignment polynomials for all three standard Tseitin clauses
of each AND/OR gate and the two non-tautological clauses of each NOT gate. -/
def BoolDag.localClause {n g : ℕ} (D : BoolDag n g) (j : Fin g)
    (slot : ClauseSlot) : MvPolynomial (Wire n g) F2 := by
  let a := wireX (D.left j)
  let b := wireX (D.right j)
  let y : Wire n g := ⟨n + j.val, by omega⟩
  let z := wireX y
  exact match D.op j with
    | BoolOp.and =>
        if slot.val = 0 then z * (1 + a)
        else if slot.val = 1 then z * (1 + b)
        else (1 + z) * a * b
    | BoolOp.or =>
        if slot.val = 0 then (1 + z) * a
        else if slot.val = 1 then (1 + z) * b
        else z * (1 + a) * (1 + b)
    | BoolOp.neg =>
        if slot.val = 0 then z * a
        else if slot.val = 1 then (1 + z) * (1 + a)
        else 0

def BoolDag.constraintPolynomial {n g r : ℕ} (D : BoolDag n g)
    (old : Fin r → Poly n) : ConstraintIndex n g r → MvPolynomial (Wire n g) F2
  | Sum.inl i =>
      MvPolynomial.rename (fun x : Fin n => (⟨x.val, by omega⟩ : Fin (n + g))) (old i)
  | Sum.inr (Sum.inl w) => wireX w * wireX w + wireX w
  | Sum.inr (Sum.inr (j, slot)) => D.localClause j slot

/-- Zero placeholders and the actual generated old, Boolean, and Tseitin constraints
for the extended IPS system. -/
def zeroPlaceholderSubstitution {n g r : ℕ} :
    ExtVar n g r → MvPolynomial (Wire n g) F2
  | Sum.inl w => wireX w
  | Sum.inr _ => 0

def actualPlaceholderSubstitution {n g r : ℕ} (D : BoolDag n g)
    (old : Fin r → Poly n) :
    ExtVar n g r → MvPolynomial (Wire n g) F2
  | Sum.inl w => wireX w
  | Sum.inr i => D.constraintPolynomial old i

def extendWireSubstitution {n g : ℕ} (D : BoolDag n g) :
    Wire n g → Poly n :=
  fun w => wirePolynomial D w

/-- Extended IPS variables consist of all old and definition wires plus distinct
placeholders for old constraints, every extended-variable Boolean axiom, and every
gate-local Tseitin clause. -/
structure ExtendedIPS {n g : ℕ} (D : BoolDag n g) (r : ℕ) where
  certificate : CircuitDag (ExtVar n g r)
  originalConstraints : Fin r → Poly n
  originalBooleanIncluded : ∀ i : Fin n, ∃ j : Fin r,
    originalConstraints j = MvPolynomial.X i * MvPolynomial.X i + MvPolynomial.X i
  zeroIdentity :
    MvPolynomial.eval₂ (MvPolynomial.C) zeroPlaceholderSubstitution
      certificate.eval = 0
  refutationIdentity :
    MvPolynomial.eval₂ (MvPolynomial.C)
      (actualPlaceholderSubstitution D originalConstraints) certificate.eval = 1
  /-- Any additional root assertion is required to be an old constraint. -/
  rootAssertion : Option (Fin r)

def zeroBaseAssignment {n r : ℕ} : BaseVar n r → Poly n
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr _ => 0

def actualBaseAssignment {n r : ℕ} (old : Fin r → Poly n) : BaseVar n r → Poly n
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr j => old j

/-- A local correction chooses representatives for all Boolean and Tseitin
placeholders. Its two compatibility equations are precisely the required formal
pullback laws, not Boolean-point equivalences. -/
structure PullbackSubstitution {n g : ℕ} (D : BoolDag n g) (r : ℕ)
    (old : Fin r → Poly n) where
  constraintImage : ConstraintIndex n g r → BasePoly n r
  originalConstraintImage : ∀ j,
    constraintImage (Sum.inl j) = MvPolynomial.X (Sum.inr j)
  zeroCompatible : ∀ c,
    MvPolynomial.eval₂ (MvPolynomial.C) (zeroBaseAssignment)
      (constraintImage c) = 0
  actualCompatible : ∀ c,
    MvPolynomial.eval₂ (MvPolynomial.C) (actualBaseAssignment old)
      (constraintImage c) =
        MvPolynomial.eval₂ (MvPolynomial.C) (extendWireSubstitution D)
          (D.constraintPolynomial old c)
  rootAssertion : Option (Fin r)

def pullbackVariableImage {n g r : ℕ} {D : BoolDag n g} {old : Fin r → Poly n}
    (σ : PullbackSubstitution D r old) : ExtVar n g r → BasePoly n r
  | Sum.inl w => MvPolynomial.rename Sum.inl (wirePolynomial D w)
  | Sum.inr c => σ.constraintImage c

/-- A resulting shared certificate explicitly equals composition of the input
certificate with the pullback substitution. -/
structure PullbackResult {n g r S Ddeg k K : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (σ : PullbackSubstitution D r I.originalConstraints) where
  certificate : CircuitDag (BaseVar n r)
  sizeBound : certificate.size ≤ K * (S + g + 1)
  degreeBound : certificate.eval.totalDegree ≤ 2 * n * 2 ^ k * Ddeg
  composition : certificate.eval =
    MvPolynomial.eval₂ (MvPolynomial.C) (pullbackVariableImage σ) I.certificate.eval
  originalConstraintsPreserved : ∀ j,
    pullbackVariableImage σ (Sum.inr (Sum.inl j)) =
      MvPolynomial.X (Sum.inr j)
  rootAssertionPreserved : σ.rootAssertion = I.rootAssertion
  zeroIdentity : MvPolynomial.eval₂ (MvPolynomial.C) zeroBaseAssignment
      certificate.eval = 0
  refutationIdentity : MvPolynomial.eval₂ (MvPolynomial.C)
      (actualBaseAssignment I.originalConstraints) certificate.eval = 1

/-- Bounded-overlap pullback claim. The source is an actual shared S-gate arithmetic DAG
with semantic degree D and the canonical full extension system: all Boolean axioms and all
standard local clauses are generated by `constraintPolynomial`. A compatible correction
for every local placeholder is constructed, the pulled certificate is compositionally
equal to the source certificate, all old placeholders and any old root assertion remain,
and both formal IPS identities hold. -/
def FullClaim : Prop :=
  ∃ K : ℕ, ∀ (n g r k S Ddeg : ℕ) (D : BoolDag n g) (A : OverlapAccounting D),
    0 < n →
    A.Respects k →
    PerVariableExpansionBound D A k ∧
    ∀ (I : ExtendedIPS D r)
      (hSize : I.certificate.size ≤ S)
      (hDegree : I.certificate.eval.totalDegree ≤ Ddeg),
      ∃ σ : PullbackSubstitution D r I.originalConstraints,
        ∃ R : PullbackResult (S := S) (Ddeg := Ddeg) (k := k) (K := K) σ,
          R.certificate.size ≤ K * (S + g + 1)

end BooleanPullbackOverlapCount


