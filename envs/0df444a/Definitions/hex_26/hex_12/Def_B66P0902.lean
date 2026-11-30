-- Prove2me | Definitions.hex_26.hex_12.Def_B66P0902
-- name    : B66P0902
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:34:49.097583+00:00
-- url     : https://prove2.me/theorems/261232a4-2701-589f-8b27-6ce881f339d1
-- title:
--   Exactly-one incidence decomposition tables
-- statement:
--   Finite frames, Boolean variable and partial-count states, history buckets, and the full recursive table computation for normalized incidence decompositions.
-- source:
--   Formalized research result, inventory entry P09-02.

import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

noncomputable section

open scoped BigOperators

namespace ExactOneTD

structure Frame (V C : Type) where
  vars : Finset V
  active : Finset V
  pending : Finset C
  closed : Finset C
  edges : Finset (V × C)

abbrev State (V C : Type) := Finset V × Finset C

variable {V C : Type} [DecidableEq V] [DecidableEq C]

def usable (F : Frame V C) : Prop :=
  F.active ⊆ F.vars ∧ Disjoint F.pending F.closed ∧
    ∀ e ∈ F.edges, e.1 ∈ F.vars ∧ (e.2 ∈ F.pending ∨ e.2 ∈ F.closed)

def introduceVar (F : Frame V C) (v : V) : Frame V C :=
  {F with vars := insert v F.vars, active := insert v F.active}

def forgetVar (F : Frame V C) (v : V) : Frame V C :=
  {F with active := F.active.erase v}

def introduceCon (F : Frame V C) (c : C) : Frame V C :=
  {F with pending := insert c F.pending}

def forgetCon (F : Frame V C) (c : C) : Frame V C :=
  {F with pending := F.pending.erase c, closed := insert c F.closed}

def introduceEdge (F : Frame V C) (v : V) (c : C) : Frame V C :=
  {F with edges := insert (v,c) F.edges}

def join (L R : Frame V C) : Frame V C :=
  {L with vars := L.vars ∪ R.vars, closed := L.closed ∪ R.closed, edges := L.edges ∪ R.edges}

def joinable (L R : Frame V C) : Prop :=
  L.active = R.active ∧ L.pending = R.pending ∧ L.vars ∩ R.vars = L.active ∧
    Disjoint L.closed R.closed ∧ Disjoint L.edges R.edges

def used (F : Frame V C) (X : Finset V) (c : C) : ℕ :=
  ∑ e ∈ F.edges, if e.2 = c ∧ e.1 ∈ X then 1 else 0

def audit (F : Frame V C) (X : Finset V) : Prop :=
  (∀ c ∈ F.closed, used F X c = 1) ∧ (∀ c ∈ F.pending, used F X c ≤ 1)

def state (F : Frame V C) (X : Finset V) : State V C :=
  (F.active ∩ X, F.pending.filter (fun c => used F X c = 1))

def states (F : Frame V C) : Finset (State V C) :=
  F.active.powerset ×ˢ F.pending.powerset

def histories (F : Frame V C) : Finset (Finset V) :=
  open Classical in F.vars.powerset.filter (audit F)

def bucket (F : Frame V C) (s : State V C) : Finset (Finset V) :=
  (histories F).filter (fun X => state F X = s)

def table (F : Frame V C) (s : State V C) : ℕ := (bucket F s).card

def empty : Frame V C := ⟨∅,∅,∅,∅,∅⟩

def addBit (v : V) (b : Bool) (X : Finset V) : Finset V := if b then insert v X else X

def edgeState (v : V) (c : C) (s : State V C) : Option (State V C) :=
  if v ∈ s.1 then
    if c ∈ s.2 then none else some (s.1,insert c s.2)
  else some s

def forgetConState (c : C) (s : State V C) : Option (State V C) :=
  if c ∈ s.2 then some (s.1,s.2.erase c) else none

def joinState (s t : State V C) : Option (State V C) :=
  if s.1 = t.1 ∧ Disjoint s.2 t.2 then some (s.1,s.2 ∪ t.2) else none

def pushValues (F : Frame V C) (read : State V C → ℕ)
    (trans : State V C → Option (State V C)) (out : State V C) : ℕ :=
  ∑ s ∈ states F, if trans s = some out then read s else 0

def push (F : Frame V C) := pushValues F (table F)

def spawnValues (F : Frame V C) (read : State V C → ℕ) (v : V) (out : State V C) : ℕ :=
  ∑ b : Bool, pushValues F read (fun s => some (addBit v b s.1,s.2)) out

def spawn (F : Frame V C) := spawnValues F (table F)

def mergeValues (L R : Frame V C) (left right : State V C → ℕ) (out : State V C) : ℕ :=
  ∑ s ∈ states L, ∑ t ∈ states R,
    if joinState s t = some out then left s * right t else 0

def merge (L R : Frame V C) := mergeValues L R (table L) (table R)

def fullModels (D : Finset V) (G : Finset C) (E : Finset (V × C)) : Finset (Finset V) :=
  histories (⟨D,∅,∅,G,E⟩ : Frame V C)

/-- A normalized incidence decomposition, with each edge introduced once.
The side conditions express the tree-decomposition separation at a join. -/
inductive Nice : Frame V C → Type
  | leaf : Nice empty
  | newVar {F : Frame V C} (child : Nice F) (v : V) (well : usable F) (fresh : v∉F.vars) :
      Nice (introduceVar F v)
  | dropVar {F : Frame V C} (child : Nice F) (v : V) : Nice (forgetVar F v)
  | newCon {F : Frame V C} (child : Nice F) (c : C) (well : usable F)
      (fresh : c∉F.pending) (unseen : c∉F.closed) : Nice (introduceCon F c)
  | dropCon {F : Frame V C} (child : Nice F) (c : C) (active : c∈F.pending) : Nice (forgetCon F c)
  | newEdge {F : Frame V C} (child : Nice F) (v : V) (c : C) (well : usable F)
      (hv : v∈F.active) (hc : c∈F.pending) (fresh : (v,c)∉F.edges) : Nice (introduceEdge F v c)
  | combine {L R : Frame V C} (left : Nice L) (right : Nice R) (wl : usable L) (wr : usable R)
      (apart : joinable L R) : Nice (join L R)

def compute : {F : Frame V C} → Nice F → State V C → ℕ
  | _, .leaf, s => if s=(∅,∅) then 1 else 0
  | _, .newVar (F:=F) T v _ _, s => spawnValues F (compute T) v s
  | _, .dropVar (F:=F) T v, s => pushValues F (compute T) (fun t => some (t.1.erase v,t.2)) s
  | _, .newCon (F:=F) T _ _ _ _, s => pushValues F (compute T) some s
  | _, .dropCon (F:=F) T c _, s => pushValues F (compute T) (forgetConState c) s
  | _, .newEdge (F:=F) T v c _ _ _ _, s => pushValues F (compute T) (edgeState v c) s
  | _, .combine (L:=L) (R:=R) T U _ _ _, s => mergeValues L R (compute T) (compute U) s

end ExactOneTD


