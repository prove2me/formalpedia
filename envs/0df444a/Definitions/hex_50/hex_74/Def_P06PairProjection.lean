-- Prove2me | Definitions.hex_50.hex_74.Def_P06PairProjection
-- name    : P06PairProjection
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T05:33:50.092493+00:00
-- url     : https://prove2.me/theorems/5074e44a-3eb3-5d00-a4bc-0666624e6f54
-- title:
--   Visible pair projection of a downward OR tree and its source-linear IPS language
-- statement:
--   An OR tree has selectors at its indexed leaves and a downward implication at every internal node. Each true leaf forces its visible pair to be 11. A residual CNF is an arbitrary family of signed clauses over visible variables only. For the augmented contradiction the slot language also includes the pair-forbidding clauses and the root assertion. Arithmetic expressions measure both total source degree and the number of binary arithmetic operations.
-- source:
--   Selector tree projection and factored certificate, 12 December 2026. The CNF separation and source expression bounds are stated for the same tree.

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Ring.Defs

namespace P06PairProjection

/-- The visible-variable relation obtained by existentially eliminating the selectors
from the pair-selector subsystem. -/
def pairProjection (k : ℕ) (a b : Fin k → Bool) : Prop :=
  ∃ i, a i = true ∧ b i = true

/-- A signed literal is represented by its pair index and polarity (`true` is positive). -/
abbrev Literal (k : ℕ) := (Fin k × Bool) × Bool
abbrev Clause (k : ℕ) := List (Literal k)

/-- Evaluation of a literal on a pair of visible assignments. -/
def literalValue {k : ℕ} (a b : Fin k → Bool) (l : Literal k) : Bool :=
  let bit := if l.1.2 then a l.1.1 else b l.1.1
  if l.2 then bit else !bit

/-- A clause is satisfied when one of its signed literals evaluates to true. -/
def clauseValue {k : ℕ} (a b : Fin k → Bool) (c : Clause k) : Prop :=
  ∃ l ∈ c, literalValue a b l = true

/-- A CNF is the conjunction of an indexed finite family of clauses. -/
def cnfValue {k n : ℕ} (clauses : Fin n → Clause k)
    (a b : Fin k → Bool) : Prop :=
  ∀ j, clauseValue a b (clauses j)

/-- An OR tree, with selectors at leaves and implication clauses at internal nodes. -/
inductive ORTree (α : Type) where
  | leaf : α → ORTree α
  | node : ORTree α → ORTree α → ORTree α
  deriving Repr

namespace ORTree

def height {α : Type} : ORTree α → ℕ
  | .leaf _ => 0
  | .node l r => max l.height r.height + 1

def leafCount {α : Type} : ORTree α → ℕ
  | .leaf _ => 1
  | .node l r => l.leafCount + r.leafCount

end ORTree

variable {k : Nat} {R : Type}
abbrev Tree (k : Nat) := ORTree (Fin k)

def leaves : Tree k → List (Fin k)
  | .leaf i => [i]
  | .node l r => leaves l ++ leaves r

def downward (a b : Fin k → Bool) (x : Tree k → Bool) : Tree k → Prop
  | .leaf i => x (.leaf i) = true → a i = true ∧ b i = true
  | .node l r => downward a b x l ∧ downward a b x r ∧
      (x (.node l r) = true → x l = true ∨ x r = true)

def projects (t : Tree k) (a b : Fin k → Bool) :=
  ∃ x, x t = true ∧ downward a b x t

def VisibleBound (t : Tree k) := ∀ m (F : Fin m → Clause k),
  (∀ a b, cnfValue F a b ↔ projects t a b) → 2^k ≤ m

inductive Slot (k : Nat) where
  | a (i : Fin k)
  | b (i : Fin k)
  | forbid (i : Fin k)
  | down (l r : Tree k)
  | root (t : Tree k)

def slots : Tree k → List (Slot k)
  | .leaf i => [.a i,.b i,.forbid i]
  | .node l r => .down l r :: (slots l ++ slots r)

structure Env (k : Nat) (R : Type) where
  a : Fin k → R
  b : Fin k → R
  x : Tree k → R

def violation [CommRing R] (e : Env k R) : Slot k → R
  | .a i => e.x (.leaf i)*(1+e.a i)
  | .b i => e.x (.leaf i)*(1+e.b i)
  | .forbid i => e.a i*e.b i
  | .down l r => e.x (.node l r)*(1+e.x l)*(1+e.x r)
  | .root t => 1+e.x t

inductive Expr (k : Nat) where
  | one
  | a (i : Fin k)
  | x (t : Tree k)
  | y (s : Slot k)
  | add (l r : Expr k)
  | mul (l r : Expr k)

def ev [CommRing R] (e : Env k R) (σ : Slot k → R) : Expr k → R
  | .one => 1
  | .a i => e.a i
  | .x t => e.x t
  | .y s => σ s
  | .add l r => ev e σ l + ev e σ r
  | .mul l r => ev e σ l * ev e σ r

def uses : Expr k → List (Slot k)
  | .y s => [s]
  | .add l r | .mul l r => uses l ++ uses r
  | _ => []

def gates : Expr k → Nat
  | .add l r | .mul l r => gates l + gates r + 1
  | _ => 0

def degree (onlySlots : Bool) : Expr k → Nat
  | .one => 0
  | .y _ => 1
  | .add l r => max (degree onlySlots l) (degree onlySlots r)
  | .mul l r => degree onlySlots l + degree onlySlots r
  | _ => if onlySlots then 0 else 1

def Short (t : Tree k) := ∃ p : Expr k, uses p = slots t ++ [.root t] ∧
  degree true p ≤ 1 ∧ degree false p ≤ 2*t.height+2 ∧ gates p ≤ 10*t.leafCount ∧
  ∀ (R : Type) [CommRing R], (2:R) = 0 → ∀ e : Env k R,
    ev e (fun _ => 0) p = 0 ∧ ev e (violation e) p = 1

end P06PairProjection


