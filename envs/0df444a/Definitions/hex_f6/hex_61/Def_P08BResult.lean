-- Prove2me | Definitions.hex_f6.hex_61.Def_P08BResult
-- name    : P08BResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-16T00:09:34.510551+00:00
-- url     : https://prove2.me/theorems/f6619e74-4152-5c68-90d1-6114aa2414ab
-- title:
--   Guarded adaptive unate-leaf reflection for Tseitin circuits — model
-- statement:
--   The summary of a gate is constant false, constant true, or the surviving signed occurrences. Propagation discards dead branches. A refutation is an explicit sequence of clause database extensions by weakening or resolution. The adaptive tree may test different variables on different paths.
-- source:
--   P08, 20261206T132630Z.

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option Elab.async false
namespace Guarded
open Finset
abbrev Input (n : ℕ) := Fin n → Bool
abbrev Path (n : ℕ) := Fin n → Option Bool
abbrev Bits (n : ℕ) := Finset (Fin n × Bool)
abbrev Atom (n s : ℕ) := Fin n ⊕ Fin s
abbrev Clause (n s : ℕ) := Finset (Atom n s × Bool)
abbrev DB (n s : ℕ) := Set (Clause n s)
variable {n s : ℕ}
inductive Gate (n s : ℕ)
  | lit (i : Fin n) (b : Bool)
  | con (b : Bool)
  | both (a b : Fin s)
  | either (a b : Fin s)
structure Dag (n s : ℕ) where
  root : Fin s
  op : Fin s → Gate n s
  top : ∀ j, match op j with
    | .both l r | .either l r => l<j ∧ r<j
    | _ => True

def eval (D : Dag n s) (x : Input n) : ℕ → Fin s → Bool
  | 0,_ => false
  | t+1,j => match D.op j with
    | .lit i b => decide (x i=b)
    | .con b => b
    | .both a b => eval D x t a && eval D x t b
    | .either a b => eval D x t a || eval D x t b

inductive Info (n : ℕ)
  | low | high | live (support : Bits n)
  deriving DecidableEq

def joinAnd : Info n → Info n → Info n
  | .low,_ | _,.low => .low
  | .high,v | v,.high => v
  | .live S,.live T => .live (S ∪ T)
def joinOr : Info n → Info n → Info n
  | .high,_ | _,.high => .high
  | .low,v | v,.low => v
  | .live S,.live T => .live (S ∪ T)
def demands : Info n → Bits n
  | .live S => S
  | _ => ∅

def propagate (D : Dag n s) (p : Path n) : ℕ → Fin s → Info n
  | 0,_ => .low
  | t+1,j => match D.op j with
    | .lit i b => match p i with
      | none => .live {(i,b)}
      | some z => if z=b then .high else .low
    | .con b => if b then .high else .low
    | .both a b => joinAnd (propagate D p t a) (propagate D p t b)
    | .either a b => joinOr (propagate D p t a) (propagate D p t b)

def result (D : Dag n s) (p : Path n) := propagate D p s D.root

def unate (u : Info n) := ∀ i, (i,true) ∈ demands u → (i,false) ∉ demands u

def maximize (p : Path n) (u : Info n) : Input n := fun i =>
  (p i).getD (decide ((i,true) ∈ demands u))

inductive Tree (n : ℕ)
  | leaf
  | test (i : Fin n) (l r : Tree n)

def size : Tree n → ℕ
  | .leaf => 1
  | .test _ l r => size l + size r + 1

def Valid (D : Dag n s) : Tree n → Path n → Prop
  | .leaf,p => unate (result D p)
  | .test i l r,p => p i = none ∧ Valid D l (Function.update p i (some false)) ∧
      Valid D r (Function.update p i (some true))

def candidates (D : Dag n s) : Tree n → Path n → List (Input n)
  | .leaf,p => [maximize p (result D p)]
  | .test i l r,p => candidates D l (Function.update p i (some false)) ++
      candidates D r (Function.update p i (some true))

def gl (j : Fin s) (b : Bool) : Atom n s × Bool := (.inr j,b)
def il (i : Fin n) (b : Bool) : Atom n s × Bool := (.inl i,b)

def clauses (j : Fin s) : Gate n s → List (Clause n s)
  | .lit i b => [{gl j false,il i b},{gl j true,il i (!b)}]
  | .con b => [{gl j b}]
  | .both a b => [{gl j false,gl a true},{gl j false,gl b true},{gl j true,gl a false,gl b false}]
  | .either a b => [{gl j false,gl a true,gl b true},{gl j true,gl a false},{gl j true,gl b false}]

def cnf (D : Dag n s) : DB n s := fun C => C = {gl D.root true} ∨ ∃ j, C ∈ clauses j (D.op j)

inductive Step (A : DB n s) : Clause n s → Prop
  | weaken {C D} : C ∈ A → C ⊆ D → Step A D
  | resolve (v : Atom n s) {C D : Clause n s} : insert (v,true) C ∈ A →
      insert (v,false) D ∈ A → Step A (C ∪ D)

/-- Number of appended proof lines, allowing reuse of earlier clauses. -/
inductive Proof (A : DB n s) : ℕ → DB n s → Prop
  | start : Proof A 0 A
  | add {k B C} : Proof A k B → Step B C → Proof A (k+1) (insert C B)

def Result := ∀ n s (D : Dag n s) (T : Tree n), Valid D T (fun _ => none) →
  (∃ x ∈ candidates D T (fun _ => none), eval D x s D.root = true) ∨
  (∃ k ≤ size T * (2*s+1), ∃ A, Proof (cnf D) k A ∧ (∅ : Clause n s) ∈ A)
end Guarded


