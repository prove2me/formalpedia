-- Prove2me | Definitions.hex_06.hex_10.Def_P06_AllOrdersGroupedSelectorNativeCompleteDefinition
-- name    : P06_AllOrdersGroupedSelectorNativeCompleteDefinition
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T12:49:01.512017+00:00
-- url     : https://prove2.me/theorems/06106517-9ee5-5d09-983d-eddd9de72c49
-- title:
--   Grouped selector native certificate and linear DAG
-- statement:
--   A self-contained formal proposition combining the all-orders grouped linear-source degree obstruction for the explicit 2n-clause example with its actual independent-slot source polynomial, zero/native substitutions, ordinary degree, sequential addition DAG witness, and packetized binary-index length bound.
-- source:
--   P06 grouped selector obstruction and its explicit adjacent-implication contradiction, extended by a native source certificate and a sequential addition DAG.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Digits.Defs

noncomputable section

namespace SelectorOrder


def positions {m : Nat} (core : Fin m → Prop) [DecidablePred core] : Finset (Fin m) :=
  Finset.univ.filter core

def firstFailureAt {m : Nat} {A : Type} (pass : A → Fin m → Prop)
    (p : Fin m) (x : A) : Prop :=
  (∀ q, q < p → pass x q) ∧ ¬ pass x p

def coreSelectorAt {m : Nat} {A : Type} (core : Fin m → Prop)
    (pass : A → Fin m → Prop) (p : Fin m) (x : A) : Prop :=
  core p ∧ ¬ pass x p ∧ ∀ q, core q → q < p → pass x q

end SelectorOrder








namespace SelectorPartial

abbrev F₂ := ZMod 2


def forwardViolation (a b : F₂) : F₂ := a * (1 - b)


def reverseViolation (a b : F₂) : F₂ := b * (1 - a)

def forwardDeletionWitness (i j : Nat) : Prop := j ≤ i

def forwardCoreSelector (n i : Nat) (x : Nat → Prop) : Prop :=
  x 0 ∧ ¬ x (n - 1) ∧
    (∀ j, j + 1 < n → j ≠ i → x j → x (j + 1)) ∧
    x i ∧ ¬ x (i + 1)

def leftUnitCoreSelector (n : Nat) (x : Nat → Prop) : Prop :=
  ¬ x 0 ∧ ¬ x (n - 1) ∧
    (∀ j, j + 1 < n → x j → x (j + 1))

def rightUnitCoreSelector (n : Nat) (x : Nat → Prop) : Prop :=
  x 0 ∧ x (n - 1) ∧
    (∀ j, j + 1 < n → x j → x (j + 1))

def falseWitness (_j : Nat) : Prop := False
def trueWitness (_j : Nat) : Prop := True
def boolAsF₂ (b : Bool) : F₂ := if b then 1 else 0


def pointFactor (w x : Bool) : F₂ :=
  if w then boolAsF₂ x else 1 + boolAsF₂ x


def singletonProductEval {n : Nat} (w x : Fin n → Bool) : F₂ :=
  ∏ i : Fin n, pointFactor (w i) (x i)

end SelectorPartial

noncomputable section

namespace SelectorClauseOrder


abbrev Clause (n : Nat) :=
  Unit ⊕ (Unit ⊕ (Fin (n - 1) ⊕ Fin (n - 1)))

def leftUnit {n : Nat} : Clause n := Sum.inl ()
def rightUnit {n : Nat} : Clause n := Sum.inr (Sum.inl ())
def forward {n : Nat} (i : Fin (n - 1)) : Clause n :=
  Sum.inr (Sum.inr (Sum.inl i))
def reverse {n : Nat} (i : Fin (n - 1)) : Clause n :=
  Sum.inr (Sum.inr (Sum.inr i))

noncomputable def clauseEquivFin (n : Nat) (hn : 2 ≤ n) :
    Fin (2 * n) ≃ Clause n :=
  (Fintype.equivFinOfCardEq (by
    simp [Clause, Fintype.card_sum, Fintype.card_fin]
    omega)).symm



def orderedClause {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : Clause n :=
  clauseEquivFin n hn (π p)

end SelectorClauseOrder

end

noncomputable section

namespace SelectorClauseOrder

open SelectorPartial


def passClause {n : Nat} (x : Nat → Prop) : Clause n → Prop
  | Sum.inl _ => x 0
  | Sum.inr (Sum.inl _) => ¬ x (n - 1)
  | Sum.inr (Sum.inr (Sum.inl i)) => x i.val → x (i.val + 1)
  | Sum.inr (Sum.inr (Sum.inr i)) => x (i.val + 1) → x i.val

def isCore {n : Nat} : Clause n → Prop
  | Sum.inl _ => True
  | Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inr (Sum.inr _)) => False

def deletionPoint {n : Nat} : Clause n → Nat → Prop
  | Sum.inl _ => fun _ => False
  | Sum.inr (Sum.inl _) => fun _ => True
  | Sum.inr (Sum.inr (Sum.inl i)) => fun j => j ≤ i.val
  | Sum.inr (Sum.inr (Sum.inr _)) => fun _ => False
def deletionBit {n : Nat} : Clause n → Nat → Bool
  | Sum.inl _ => fun _ => false
  | Sum.inr (Sum.inl _) => fun _ => true
  | Sum.inr (Sum.inr (Sum.inl i)) => fun j => decide (j ≤ i.val)
  | Sum.inr (Sum.inr (Sum.inr _)) => fun _ => false

def agreesOn {n : Nat} (x : Nat → Prop) (d : Clause n) : Prop :=
  ∀ j, j < n → (x j ↔ deletionPoint d j)
def coreCondition {n : Nat} (d : Clause n) (x : Nat → Prop) : Prop :=
  ¬ passClause x d ∧ ∀ c, isCore c → c ≠ d → passClause x c
def corePosition {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : Prop :=
  isCore (orderedClause hn π p)

def passAt {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (x : Nat → Prop) (p : Fin (2 * n)) : Prop :=
  passClause x (orderedClause hn π p)

end SelectorClauseOrder

end

noncomputable section

namespace SelectorPolynomial

abbrev F₂ := ZMod 2
abbrev Poly := MvPolynomial Nat F₂


def forwardViolation (a b : Poly) : Poly := a * (1 - b)


def reverseViolation (a b : Poly) : Poly := b * (1 - a)

def pointPolynomial (n : Nat) (w : Nat → Bool) : Poly :=
  ∏ i ∈ Finset.range n, if w i then MvPolynomial.X i else 1 + MvPolynomial.X i
end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

def boolAsF₂ (b : Bool) : F₂ := if b then 1 else 0

def pointFactor (w x : Bool) : F₂ :=
  if w then boolAsF₂ x else 1 + boolAsF₂ x

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial


def fullExponent (n : Nat) : Nat →₀ Nat :=
  ∑ i ∈ Finset.range n, Finsupp.single i 1

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial



def independentOf (p : Poly) (i : Nat) : Prop :=
  ∀ e : Nat →₀ Nat, e ∈ p.support → e i = 0

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

end SelectorPolynomial

end

noncomputable section

namespace SelectorClauseOrder




end SelectorClauseOrder

end

noncomputable section

namespace SelectorClauseOrder

end SelectorClauseOrder

end

noncomputable section

namespace SelectorPolynomial

def boolAsF₂Sum (b : Bool) : ZMod 2 := if b then 1 else 0

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial

end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial




end SelectorPolynomial

end

noncomputable section

namespace SelectorPolynomial


end SelectorPolynomial

end

noncomputable section

namespace P06SelectorObstruction

abbrev Clause (n : Nat) := SelectorClauseOrder.Clause n

def corePosition {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : Prop :=
  SelectorClauseOrder.corePosition hn π p

def firstFailure {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) (x : Nat → Bool) : Prop :=
  SelectorOrder.firstFailureAt (SelectorClauseOrder.passAt hn π) p
    (fun j => x j = true)

def witnessBit {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : Nat → Bool :=
  SelectorClauseOrder.deletionBit (SelectorClauseOrder.orderedClause hn π p)

def selectorPolynomial {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (p : Fin (2 * n)) : SelectorPolynomial.Poly :=
  SelectorPolynomial.pointPolynomial n (witnessBit hn π p)

def nativeCombination (n : Nat) : SelectorPolynomial.Poly :=
  (∑ i ∈ Finset.range (n - 1),
    (SelectorPolynomial.forwardViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)) +
     SelectorPolynomial.reverseViolation (MvPolynomial.X i) (MvPolynomial.X (i + 1)))) +
    (1 - MvPolynomial.X 0) + MvPolynomial.X (n - 1)

end P06SelectorObstruction

namespace P06GroupedSelector

abbrev XPoly (n : Nat) := MvPolynomial (Fin n) SelectorPolynomial.F₂
abbrev SourceVars (n : Nat) (U : Type) := Fin n ⊕ U
abbrev SourcePoly (n : Nat) (U : Type) :=
  MvPolynomial (SourceVars n U) SelectorPolynomial.F₂

def groupedLinearSource {n m k : Nat}
    (W : Fin m → XPoly n) (R : Fin k → XPoly n) :
    SourcePoly n (Fin m ⊕ Fin k) :=
  (∑ j : Fin m,
      (MvPolynomial.X (Sum.inr (Sum.inl j)) : SourcePoly n (Fin m ⊕ Fin k)) *
        MvPolynomial.rename Sum.inl (W j)) +
    ∑ i : Fin k,
      (MvPolynomial.X (Sum.inr (Sum.inr i)) : SourcePoly n (Fin m ⊕ Fin k)) *
        MvPolynomial.rename Sum.inl (R i)

def sourceTermExponent {n m k : Nat} (j : Fin m) (e : Fin n →₀ Nat) :
    SourceVars n (Fin m ⊕ Fin k) →₀ Nat :=
  Finsupp.single (Sum.inr (Sum.inl j)) 1 + e.mapDomain Sum.inl

/-- All orders of the explicit 2n-clause example yield a degree-n
first-failure selector. In the stated grouped template X is disjoint from
the independent Y and Z source variables, and every W and R is X-only.
This asserts an n+1 ordinary-degree obstruction only for this grouped
linear-source template, not for arbitrary IPS, weighted selectors, or circuits
merely computing the same refutation. The violation-polynomial sum below is
an ordinary polynomial identity; no zero/native substitution or circuit-size
claim is made. -/
def P06_AllOrdersGroupedSelectorSourceObstruction {n : Nat} (hn : 2 ≤ n) : Prop :=
  ∀ π : Equiv.Perm (Fin (2 * n)),
    ∃ p : Fin (2 * n),
      SelectorClauseOrder.corePosition hn π p ∧
      (∀ q, SelectorClauseOrder.corePosition hn π q → q ≤ p) ∧
      (∀ x, SelectorOrder.firstFailureAt (SelectorClauseOrder.passAt hn π) p x ↔
        ∀ j, j < n →
          (x j ↔ SelectorClauseOrder.deletionBit
            (SelectorClauseOrder.orderedClause hn π p) j = true)) ∧
      (∀ W : XPoly n,
        (∀ x : Fin n → Bool,
          MvPolynomial.eval (fun i => SelectorPolynomial.boolAsF₂Sum (x i)) W =
            if x = (fun j : Fin n => SelectorClauseOrder.deletionBit
              (SelectorClauseOrder.orderedClause hn π p) j.val) then 1 else 0) →
        n ≤ MvPolynomial.totalDegree W) ∧
      (∀ m k (W : Fin m → XPoly n) (R : Fin k → XPoly n) (j : Fin m),
        (∀ x : Fin n → Bool,
          MvPolynomial.eval (fun i => SelectorPolynomial.boolAsF₂Sum (x i)) (W j) =
            if x = (fun l : Fin n => SelectorClauseOrder.deletionBit
              (SelectorClauseOrder.orderedClause hn π p) l.val) then 1 else 0) →
        n + 1 ≤ MvPolynomial.totalDegree (groupedLinearSource W R)) ∧
      ((∑ i ∈ Finset.range (n - 1),
        (SelectorPolynomial.forwardViolation (MvPolynomial.X i)
            (MvPolynomial.X (i + 1)) +
         SelectorPolynomial.reverseViolation (MvPolynomial.X i)
            (MvPolynomial.X (i + 1)))) +
        (1 - MvPolynomial.X 0) + MvPolynomial.X (n - 1) = 1)

end P06GroupedSelector

end
noncomputable section

namespace SelectorNativeLinearIPS

abbrev Poly := SelectorPolynomial.Poly
abbrev SourcePoly (n : Nat) := MvPolynomial (Fin (2 * n)) SelectorPolynomial.F₂

def sourceSum (n : Nat) : SourcePoly n :=
  ∑ j : Fin (2 * n), MvPolynomial.X j

def zeroSourceMap {n : Nat} (_j : Fin (2 * n)) : Poly := 0

def clauseViolation {n : Nat} : SelectorClauseOrder.Clause n → Poly
  | Sum.inl _ => 1 - MvPolynomial.X 0
  | Sum.inr (Sum.inl _) => MvPolynomial.X (n - 1)
  | Sum.inr (Sum.inr (Sum.inl i)) =>
      SelectorPolynomial.forwardViolation (MvPolynomial.X i.val)
        (MvPolynomial.X (i.val + 1))
  | Sum.inr (Sum.inr (Sum.inr i)) =>
      SelectorPolynomial.reverseViolation (MvPolynomial.X i.val)
        (MvPolynomial.X (i.val + 1))

def nativeSourceMap {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) (j : Fin (2 * n)) : Poly :=
  clauseViolation (SelectorClauseOrder.orderedClause hn π j)

def zeroCertificate {n : Nat} : Poly :=
  MvPolynomial.aeval zeroSourceMap (sourceSum n)

def nativeCertificate {n : Nat} (hn : 2 ≤ n)
    (π : Equiv.Perm (Fin (2 * n))) : Poly :=
  MvPolynomial.aeval (nativeSourceMap hn π) (sourceSum n)

structure AddGate where
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def addInputList {m : Nat} (hm : 1 ≤ m) : List (Fin m) :=
  List.ofFn (fun i : Fin (m - 1) => Fin.cast (Nat.sub_add_cancel hm) (Fin.succ i))

def addFold {m : Nat} (hm : 1 ≤ m) : MvPolynomial (Fin m) SelectorPolynomial.F₂ :=
  (addInputList hm).foldl
    (fun acc i => acc + MvPolynomial.X i)
    (MvPolynomial.X ⟨0, hm⟩)

def addGateId (m : Nat) (t : Fin (m - 1)) : Nat := m + t.val

def addGateAt (m : Nat) (t : Fin (m - 1)) : AddGate :=
  ⟨if t.val = 0 then 0 else m + t.val - 1, t.val + 1⟩

def addGateList (m : Nat) : List AddGate :=
  List.ofFn (addGateAt m)

def inputGateIds (m : Nat) : List Nat :=
  List.ofFn (fun i : Fin m => i.val)

def dagNodeCount (m : Nat) : Nat := m + (m - 1)

def dagPrefix (m k : Nat) (hm : 0 < m) : MvPolynomial (Fin m) SelectorPolynomial.F₂ :=
  ∑ i ∈ Finset.range k,
    (MvPolynomial.X ⟨i % m, Nat.mod_lt i hm⟩ : MvPolynomial (Fin m) SelectorPolynomial.F₂)

def dagAddValue (m : Nat) (hm : 0 < m) (t : Fin (m - 1)) :
    MvPolynomial (Fin m) SelectorPolynomial.F₂ :=
  dagPrefix m (t.val + 2) hm

def DagRef (m : Nat) := Sum (Fin m) (Fin (m - 1))

def dagRefId (m : Nat) : DagRef m → Nat
  | Sum.inl i => i.val
  | Sum.inr t => m + t.val

def dagNodeValue (m : Nat) (hm : 0 < m) : DagRef m → MvPolynomial (Fin m) SelectorPolynomial.F₂
  | Sum.inl i => MvPolynomial.X i
  | Sum.inr t => dagAddValue m hm t

def dagLeftRef (m : Nat) (t : Fin (m - 1)) : DagRef m :=
  if ht : t.val = 0 then Sum.inl ⟨0, by omega⟩
  else Sum.inr ⟨t.val - 1, by omega⟩

def dagRightRef (m : Nat) (t : Fin (m - 1)) : DagRef m :=
  Sum.inl ⟨t.val + 1, by omega⟩

def dagFinalValue {n : Nat} (hn : 2 ≤ n) : SourcePoly n :=
  dagAddValue (2 * n) (by omega) ⟨2 * n - 2, by omega⟩

def encodeInputGate {m : Nat} (i : Fin m) : List Char :=
  'I' :: Nat.toDigits 2 i.val

def encodeAddGate (m : Nat) (t : Fin (m - 1)) : List Char :=
  let g := addGateAt m t
  'A' :: Nat.toDigits 2 g.left ++ ';' :: Nat.toDigits 2 g.right

def dagEncoding (m : Nat) : List (List Char) :=
  List.ofFn (encodeInputGate (m := m)) ++ List.ofFn (encodeAddGate m)

def dagEncodingBitLength (m : Nat) : Nat :=
  (∑ i : Fin m, (encodeInputGate i).length) +
    (∑ t : Fin (m - 1), (encodeAddGate m t).length)

structure P06_AllOrdersGroupedSelectorNativeCompleteDefinition
    (n : Nat) (hn : 2 ≤ n) (π : Equiv.Perm (Fin (2 * n))) : Prop where
  groupedLower :
    P06GroupedSelector.P06_AllOrdersGroupedSelectorSourceObstruction hn
  zeroSlotsEvaluateToZero : zeroCertificate (n := n) = 0
  nativeSlotsEvaluateToOne : nativeCertificate hn π = 1
  sourceOrdinaryDegree : MvPolynomial.totalDegree (sourceSum n) = 1
  sequentialFoldEqualsSource :
    addFold (by omega : 1 ≤ 2 * n) = sourceSum n
  inputGateNumber : (inputGateIds (2 * n)).length = 2 * n
  additionGateNumber : (addGateList (2 * n)).length = 2 * n - 1
  totalGateNumber : dagNodeCount (2 * n) = 4 * n - 1
  inputGateIdentifiersInjective :
    Function.Injective (fun i : Fin (2 * n) => i.val)
  additionGateIdentifiersInjective :
    Function.Injective (addGateId (2 * n) : Fin (2 * n - 1) → Nat)
  inputAndAdditionIdentifiersDisjoint :
    ∀ i : Fin (2 * n), ∀ t : Fin (2 * n - 1),
      i.val ≠ addGateId (2 * n) t
  allAdditionReferencesAreEarlier :
    ∀ t : Fin (2 * n - 1),
      (addGateAt (2 * n) t).left < addGateId (2 * n) t ∧
        (addGateAt (2 * n) t).right < addGateId (2 * n) t
  additionSemanticsFollowsReferences :
    ∀ t : Fin (2 * n - 1),
      dagAddValue (2 * n) (by omega) t =
        dagNodeValue (2 * n) (by omega) (dagLeftRef (2 * n) t) +
          dagNodeValue (2 * n) (by omega) (dagRightRef (2 * n) t)
  finalDagNodeEqualsSource :
    dagFinalValue hn = sourceSum n
  encodingPacketCount : (dagEncoding (2 * n)).length = dagNodeCount (2 * n)
  encodingLengthIsPacketSum :
    ((dagEncoding (2 * n)).map List.length).sum = dagEncodingBitLength (2 * n)
  encodingBinaryCharacterCountBound :
    dagEncodingBitLength (2 * n) ≤ (4 * n - 1) * (4 + 2 * Nat.log2 (4 * n))

end SelectorNativeLinearIPS

end


