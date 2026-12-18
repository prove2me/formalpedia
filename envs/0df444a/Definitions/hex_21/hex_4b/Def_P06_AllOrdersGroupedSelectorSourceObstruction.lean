-- Prove2me | Definitions.hex_21.hex_4b.Def_P06_AllOrdersGroupedSelectorSourceObstruction
-- name    : P06_AllOrdersGroupedSelectorSourceObstruction
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T11:57:31.571956+00:00
-- url     : https://prove2.me/theorems/214b26f0-9214-517d-8bc0-c9645aeb5977
-- title:
--   All-orders grouped selector source obstruction
-- statement:
--   Defines a grouped linear-source polynomial template and states the all-orders first-failure selector degree obstruction together with the explicit ordinary polynomial violation-sum identity.
-- source:
--   P06 grouped selector obstruction candidate. Uses the explicit contradictory 2-CNF consisting of units x₁ and ¬xₙ and both implication directions on each adjacent pair.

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


