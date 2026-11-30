-- Prove2me | Definitions.hex_ab.hex_36.Def_Def_BooleanDefinitionIPSPullbackLeafBound
-- name    : Def_BooleanDefinitionIPSPullbackLeafBound
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:01:52.883214+00:00
-- url     : https://prove2.me/theorems/ab368831-128e-5924-9ccb-a79c7529cd8e
-- title:
--   Boolean definition DAG and exact IPS pullback with formula-unfolding leaf count
-- statement:
--   Defines real Boolean and arithmetic shared DAGs, Boolean gate polynomials, original and extended constraints, standard Tseitin clauses, literal-wise substitution compatibility, formal composition, the two IPS identities, leaf counting with sharing duplicated only for the degree measure, and uniform size and degree bounds. The source theorem is left Open.
-- source:
--   P06:374, P06:373, P06:372; event P06:v2:20261130T001945Z:01, fixed source commit 9aedc3e9ecd183d23c7b6b5fc1ba18b9a4ba30b4.

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic

noncomputable section

namespace BooleanDefinitionIPSPullbackLeafBound

abbrev F2 := ZMod 2
abbrev Poly (n : ℕ) := MvPolynomial (Fin n) F2

/-- A wire is either an original Boolean input or one of the ordered definition gates. -/
abbrev Wire (n g : ℕ) := Fin (n + g)

inductive BoolOp
  | and
  | or
  | neg
  | constZero
  | constOne
  deriving DecidableEq, Repr

/-- Ordered fan-in-at-most-two Boolean DAG with constant and original-input leaves. -/
structure BoolDag (n g : ℕ) where
  op : Fin g → BoolOp
  left : Fin g → Wire n g
  right : Fin g → Wire n g
  leftEarlier : ∀ i, op i ≠ BoolOp.constZero → op i ≠ BoolOp.constOne →
    left i < n + i.val
  rightEarlier : ∀ i, (op i = BoolOp.and ∨ op i = BoolOp.or) →
    right i < n + i.val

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
        | BoolOp.constZero => 0
        | BoolOp.constOne => 1

def wirePolynomial {n g : ℕ} (D : BoolDag n g) (w : Wire n g) : Poly n :=
  wirePolynomialFuel D (n + g) w

/-- Count formula-unfolding leaves, counting a referenced shared wire once per use. -/
def unfoldedLeafCountFuel {n g : ℕ} (D : BoolDag n g) :
    ℕ → Wire n g → ℕ
  | 0, w => if w.val < n then 1 else 0
  | fuel + 1, w =>
      if h : w.val < n then 1 else
        let j : Fin g := ⟨w.val - n, by omega⟩
        match D.op j with
        | BoolOp.constZero | BoolOp.constOne => 1
        | BoolOp.neg => unfoldedLeafCountFuel D fuel (D.left j)
        | BoolOp.and | BoolOp.or =>
            unfoldedLeafCountFuel D fuel (D.left j) +
              unfoldedLeafCountFuel D fuel (D.right j)

def unfoldedLeafCount {n g : ℕ} (D : BoolDag n g) (w : Wire n g) : ℕ :=
  unfoldedLeafCountFuel D (n + g) w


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
    | BoolOp.constZero => if slot.val = 0 then z else 0
    | BoolOp.constOne => if slot.val = 0 then 1 + z else 0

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
structure PullbackResult {n g r S Ddeg L K : ℕ} {D : BoolDag n g}
    {I : ExtendedIPS D r} (σ : PullbackSubstitution D r I.originalConstraints) where
  certificate : CircuitDag (BaseVar n r)
  sizeBound : certificate.size ≤ K * (S + g + 1)
  degreeBound : certificate.eval.totalDegree ≤ 2 * L * Ddeg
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

/-- Candidate leaf-count pullback for an actual shared source IPS certificate. -/
def FullClaim : Prop :=
  ∃ K : ℕ, ∀ (n g r L S Ddeg : ℕ) (D : BoolDag n g),
    1 ≤ L →
    (∀ w, unfoldedLeafCount D w ≤ L) →
    ∀ (I : ExtendedIPS D r),
      I.certificate.size ≤ S →
      I.certificate.eval.totalDegree ≤ Ddeg →
      ∃ σ : PullbackSubstitution D r I.originalConstraints,
        ∃ R : PullbackResult (S := S) (Ddeg := Ddeg) (L := L) (K := K) σ,
          R.certificate.size ≤ K * (S + g + 1)

end BooleanDefinitionIPSPullbackLeafBound


