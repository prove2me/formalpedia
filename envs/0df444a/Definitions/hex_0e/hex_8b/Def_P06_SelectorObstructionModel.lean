-- Prove2me | Definitions.hex_0e.hex_8b.Def_P06_SelectorObstructionModel
-- name    : P06_SelectorObstructionModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T10:28:51.930454+00:00
-- url     : https://prove2.me/theorems/0e8b54ae-ccc0-5eaf-8d02-839b6e428d97
-- title:
--   Ordered unit-chain 2-CNF and selector polynomials
-- statement:
--   The labelled contradictory 2-CNF with endpoint units and both directed implications on every adjacent edge; its arbitrary clause permutations, first-failure selector, point polynomial, native violation sum, and singleton-representation degree statement.
-- source:
--   P06 research record local://execute-selector.json; Lean proves the stated infinite families for all n ≥ 2 and all clause permutations.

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

end


