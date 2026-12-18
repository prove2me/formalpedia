-- Prove2me | Definitions.hex_f6.hex_d9.Def_P06_FiniteCNFGridModel
-- name    : P06_FiniteCNFGridModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T09:52:59.30149+00:00
-- url     : https://prove2.me/theorems/f6d9b69c-c7ce-5802-9167-efe19d7a2f6a
-- title:
--   Finite sequential CNF query grid
-- statement:
--   Represent a CNF clause checker by finite clause and within-clause coordinates, with two terminal nodes, globally assignment-consistent query transitions, and an explicit run relation.
-- source:
--   P06 research archive, query-DAG conflict annotation; finite CNF-checker component; no originality claim.

import Mathlib.Data.List.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

namespace QueryDAG.FiniteGridChecker

abbrev Literal := Nat × Bool
abbrev CNF := List (List Literal)
abbrev Assignment := Nat → Bool

def literalSatisfied (a : Assignment) (lit : Literal) : Bool :=
  a lit.1 == lit.2

def clauseSatisfied (a : Assignment) : List Literal → Bool
  | [] => false
  | lit :: rest => literalSatisfied a lit || clauseSatisfied a rest

def cnfSatisfied (a : Assignment) : CNF → Bool
  | [] => true
  | clause :: rest => clauseSatisfied a clause && cnfSatisfied a rest

def maxWidth : CNF → Nat
  | [] => 0
  | clause :: rest => max clause.length (maxWidth rest)

inductive Node (clauseCount width : Nat) where
  | grid (i : Fin (clauseCount + 1)) (j : Fin (width + 1))
  | poison
  | ordinary
  deriving DecidableEq, Repr

def nodeEquiv (clauseCount width : Nat) :
    Node clauseCount width ≃ (Fin (clauseCount + 1) × Fin (width + 1)) ⊕ Bool where
  toFun
    | .grid i j => Sum.inl (i, j)
    | .poison => Sum.inr true
    | .ordinary => Sum.inr false
  invFun
    | .inl (i, j) => .grid i j
    | .inr true => .poison
    | .inr false => .ordinary
  left_inv := by intro n; cases n <;> rfl
  right_inv := by
    intro x
    cases x with
    | inl pair => cases pair; rfl
    | inr b => cases b <;> rfl

instance (clauseCount width : Nat) : Fintype (Node clauseCount width) :=
  Fintype.ofEquiv _ (nodeEquiv clauseCount width).symm

abbrev GridNode (cnf : CNF) (width : Nat) := Node cnf.length width


def residualAt (cnf : CNF) (i j : Nat) : CNF :=
  match cnf.drop i with
  | [] => []
  | clause :: rest => clause.drop j :: rest

def queryLiteral (cnf : CNF) {width : Nat} (s : GridNode cnf width) : Option Literal :=
  match s with
  | .grid i j =>
      match residualAt cnf i.val j.val with
      | (lit :: _) :: _ => some lit
      | _ => none
  | .poison => none
  | .ordinary => none

def endpoint (cnf : CNF) {width : Nat} (s : GridNode cnf width) : Option Bool :=
  match s with
  | .grid i _ =>
      if i.val = cnf.length then some true
      else if (queryLiteral cnf s).isNone then some false else none
  | .poison => some true
  | .ordinary => some false

def nextOnTrue (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (_j : Fin (width + 1))
    (hi : i.val < cnf.length) :
    Fin (cnf.length + 1) × Fin (width + 1) :=
  (⟨i.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hi)⟩,
    ⟨0, Nat.zero_lt_succ _⟩)

def nextOnFalse (cnf : CNF) (width : Nat)
    (i : Fin (cnf.length + 1)) (j : Fin (width + 1))
    (hj : j.val < width) : Fin (cnf.length + 1) × Fin (width + 1) :=
  (i, ⟨j.val + 1, Nat.lt_succ_of_le (Nat.succ_le_of_lt hj)⟩)

def rank (cnf : CNF) (width : Nat) (s : GridNode cnf width) : Nat :=
  match s with
  | .grid i j => (cnf.length - i.val) * (width + 1) + (width - j.val)
  | .poison => 0
  | .ordinary => 0

def nextState (a : Nat → Bool) (cnf : CNF)
    (s : GridNode cnf (maxWidth cnf)) : Option (GridNode cnf (maxWidth cnf)) :=
  match s with
  | .grid i j =>
      if hi : i.val < cnf.length then
        if hj : j.val < maxWidth cnf then
          match queryLiteral cnf (.grid i j) with
          | none => none
          | some lit =>
              if h : a lit.1 == lit.2 then
                some (.grid (nextOnTrue cnf (maxWidth cnf) i j hi).1
                  (nextOnTrue cnf (maxWidth cnf) i j hi).2)
              else
                some (.grid (nextOnFalse cnf (maxWidth cnf) i j hj).1
                  (nextOnFalse cnf (maxWidth cnf) i j hj).2)
        else none
      else none
  | .poison => none
  | .ordinary => none

def terminalNode (cnf : CNF) (s : GridNode cnf (maxWidth cnf)) :
    Node cnf.length (maxWidth cnf) :=
  match s with
  | .grid i _ => if i.val = cnf.length then .poison else .ordinary
  | .poison => .poison
  | .ordinary => .ordinary

def residualNode (cnf : CNF) (s : GridNode cnf (maxWidth cnf)) : CNF :=
  match s with
  | .grid i j => residualAt cnf i.val j.val
  | .poison => []
  | .ordinary => [[]]

inductive GridRun (a : Nat → Bool) (cnf : CNF) :
    GridNode cnf (maxWidth cnf) → List (Nat × Bool) →
    Node cnf.length (maxWidth cnf) → Prop
  | stop (s : GridNode cnf (maxWidth cnf))
      (h : nextState a cnf s = none) :
      GridRun a cnf s [] (terminalNode cnf s)
  | step (s s' : GridNode cnf (maxWidth cnf)) (lit : Literal)
      (trace : List (Nat × Bool)) (dest : Node cnf.length (maxWidth cnf))
      (hq : queryLiteral cnf s = some lit)
      (hn : nextState a cnf s = some s')
      (hr : GridRun a cnf s' trace dest) :
      GridRun a cnf s ((lit.1, a lit.1) :: trace) dest


end QueryDAG.FiniteGridChecker


