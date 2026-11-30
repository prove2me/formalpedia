-- Prove2me | Definitions.hex_1f.hex_c9.Def_B66P0619
-- name    : B66P0619
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:25:39.166627+00:00
-- url     : https://prove2.me/theorems/1fc9d6a9-7003-5699-aec8-0d1da943146f
-- title:
--   Finite weighted parity forests
-- statement:
--   Rooted incidence forest grammar, integer prices with infeasibility, two-state min-plus recurrence, and the associated adjacency-list operation count.
-- source:
--   Formalized research result, inventory entry P06-19.

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.BigOperators

noncomputable section

open scoped BigOperators

namespace ParityForest

variable {U : Type}

def excess [Fintype U] (G : SimpleGraph U) [Fintype G.edgeSet] : ℕ :=
  G.edgeFinset.card + Nat.card G.ConnectedComponent - Fintype.card U

def coversVariables (G : SimpleGraph U) (side : Set U) : Prop :=
  ∀ e ∈ G.edgeSet, ∃ v ∈ side, v∈e

/- A rooted incidence forest is built by attaching a variable root to
   a constraint root or conversely. Each attachment is an incidence edge. -/
inductive Tree (V C : Type) : Bool → Type
  | var (v : V) : Tree V C false
  | con (c : C) : Tree V C true
  | attachCon (t : Tree V C false) (child : Tree V C true) : Tree V C false
  | attachVar (t : Tree V C true) (child : Tree V C false) : Tree V C true

abbrev Price := Option ℤ
abbrev Msg := Price × Price
abbrev Forest (V C : Type) := List (Tree V C false ⊕ Tree V C true)

def plus (x y : Price) : Price :=
  match x,y with
  | some a,some b => some (a+b)
  | _,_ => none

def choose (x y : Price) : Price :=
  match x,y with
  | some a,some b => some (min a b)
  | none,z => z
  | z,none => z

def atBit (m : Msg) (b : Bool) : Price := if b then m.2 else m.1
def both (f : Bool → Price) : Msg := (f false,f true)

variable {V C : Type}

def messages (price : V → Bool → Price) (target : C → Bool) :
    {k : Bool} → Tree V C k → Msg
  | _, .var v => both (price v)
  | _, .con c => both fun b => if b=target c then some 0 else none
  | _, .attachCon t child =>
    let p := messages price target t
    let q := messages price target child
    both fun b => plus (atBit p b) (atBit q b)
  | _, .attachVar t child =>
    let p := messages price target t
    let q := messages price target child
    both fun b => choose (plus (atBit p b) q.1) (plus (atBit p (!b)) q.2)

def valueTree (price : V → Bool → Price) (target : C → Bool) :
    Tree V C false ⊕ Tree V C true → Price
  | .inl t => let m := messages price target t; choose m.1 m.2
  | .inr t => (messages price target t).1

def valueForest (price : V → Bool → Price) (target : C → Bool) : Forest V C → Price
  | [] => some 0
  | t::ts => plus (valueTree price target t) (valueForest price target ts)

def optimal (S : Set ℤ) (r : Price) : Prop :=
  match r with
  | none => S=∅
  | some x => IsLeast S x

def costsSum (S T : Set ℤ) : Set ℤ := {z | ∃ a∈S,∃ b∈T,z=a+b}

/-- Independent assignments inside subtrees, conditioned on the parent
    bit (constraint roots) or the root's own bit (variable roots). -/
def costs (price : V → Bool → Price) (target : C → Bool) :
    {k : Bool} → Tree V C k → Bool → Set ℤ
  | _, .var v, b => {x | price v b=some x}
  | _, .con c, b => {x | b=target c ∧ x=0}
  | _, .attachCon t s,b => costsSum (costs price target t b) (costs price target s b)
  | _, .attachVar t s,b =>
    costsSum (costs price target t b) (costs price target s false) ∪
      costsSum (costs price target t (!b)) (costs price target s true)

def costsOf (price : V → Bool → Price) (target : C → Bool) :
    Tree V C false ⊕ Tree V C true → Set ℤ
  | .inl t => costs price target t false ∪ costs price target t true
  | .inr t => costs price target t false

def forestCosts (price : V → Bool → Price) (target : C → Bool) : Forest V C → Set ℤ
  | [] => {0}
  | t::ts => costsSum (costsOf price target t) (forestCosts price target ts)

def nodes : {k : Bool} → Tree V C k → ℕ
  | _,.var _ | _,.con _ => 1
  | _,.attachCon t s => nodes t+nodes s+1
  | _,.attachVar t s => nodes t+nodes s+1

/-- Read/write of one message entry, addition, or minimum costs one unit
    in the abstract message-update count. Topology and weights are given. -/
def updates : {k : Bool} → Tree V C k → ℕ
  | _,.var _ | _,.con _ => 2
  | _,.attachCon t s => updates t+updates s+6
  | _,.attachVar t s => updates t+updates s+12

def rootVar : Tree V C false → V
  | .var v => v
  | .attachCon t _ => rootVar t

section Bits

variable [DecidableEq V]

def treeVars : {k : Bool} → Tree V C k → Finset V
  | _, .var v => {v}
  | _, .con _ => ∅
  | _, .attachCon t s => treeVars t ∪ treeVars s
  | _, .attachVar t s => treeVars t ∪ treeVars s

def treeSeparate : {k : Bool} → Tree V C k → Prop
  | _, .var _ | _, .con _ => True
  | _, .attachCon t s => treeSeparate t ∧ treeSeparate s ∧ Disjoint (treeVars t) (treeVars s)
  | _, .attachVar t s => treeSeparate t ∧ treeSeparate s ∧ Disjoint (treeVars t) (treeVars s)

def treeSat (p : V→Bool→Price) (g : C→Bool) (x : V→Bool) :
    {k : Bool} → Tree V C k → Bool → Prop
  | _, .var v,b => x v=b ∧ ∃ n,p v b=some n
  | _, .con c,b => b=g c
  | _, .attachCon t s,b => treeSat p g x t b ∧ treeSat p g x s b
  | _, .attachVar t s,b =>
    treeSat p g x t (Bool.xor b (x (rootVar s))) ∧ treeSat p g x s (x (rootVar s))

def bitCost (p : V→Bool→Price) (x : V→Bool) : {k : Bool} → Tree V C k → ℤ
  | _, .var v => (p v (x v)).getD 0
  | _, .con _ => 0
  | _, .attachCon t s => bitCost p x t+bitCost p x s
  | _, .attachVar t s => bitCost p x t+bitCost p x s

def owned : Tree V C false ⊕ Tree V C true → Finset V
  | .inl t => treeVars t
  | .inr t => treeVars t

def forestVars : Forest V C → Finset V
  | [] => ∅
  | t::ts => owned t ∪ forestVars ts

def separated : Forest V C → Prop
  | [] => True
  | .inl t :: ts => treeSeparate t ∧ separated ts ∧ Disjoint (treeVars t) (forestVars ts)
  | .inr t :: ts => treeSeparate t ∧ separated ts ∧ Disjoint (treeVars t) (forestVars ts)

def componentSat (p : V→Bool→Price) (g : C→Bool) (x : V→Bool) :
    Tree V C false ⊕ Tree V C true → Prop
  | .inl t => treeSat p g x t (x (rootVar t))
  | .inr t => treeSat p g x t false

def componentCost (p : V→Bool→Price) (x : V→Bool) :
    Tree V C false ⊕ Tree V C true → ℤ
  | .inl t => bitCost p x t
  | .inr t => bitCost p x t

def forestSat (p : V→Bool→Price) (g : C→Bool) (x : V→Bool) : Forest V C → Prop
  | [] => True
  | t::ts => componentSat p g x t ∧ forestSat p g x ts

def assignmentCost (p : V→Bool→Price) (x : V→Bool) : Forest V C → ℤ
  | [] => 0
  | t::ts => componentCost p x t + assignmentCost p x ts

def restrictPrice (p : V→Bool→Price) (S B : Finset V) (v : V) (b : Bool) : Price :=
  if v∈S ∧ b≠decide (v∈B) then none else p v b

def flipTarget [DecidableEq C] (g : C→Bool) (E : Finset (V×C)) (x : V→Bool) (c : C) : Bool :=
  Bool.xor (g c) (decide ((∑ e∈E,if e.2=c ∧ x e.1=true then (1:ℕ) else 0)%2=1))

def branchCost [DecidableEq C] (F : Forest V C) (p : V→Bool→Price) (g : C→Bool)
    (E : Finset (V×C)) (S B : Finset V) : Set ℤ :=
  forestCosts (restrictPrice p S B) (flipTarget g E fun v => decide (v∈B)) F

def solve [DecidableEq C] (F : Forest V C) (p : V→Bool→Price) (g : C→Bool)
    (E : Finset (V×C)) (S : Finset V) : Price :=
  S.powerset.toList.foldr (fun B r =>
    choose (valueForest (restrictPrice p S B) (flipTarget g E fun v => decide (v∈B)) F) r) none

def allowedCosts [DecidableEq C] (F : Forest V C) (p : V→Bool→Price) (g : C→Bool)
    (E : Finset (V×C)) : Set ℤ :=
  {n | ∃ x : V→Bool, forestSat p (flipTarget g E x) x F ∧ assignmentCost p x F=n}

def componentSize : Tree V C false ⊕ Tree V C true → ℕ
  | .inl t => nodes t
  | .inr t => nodes t

def componentWork : Tree V C false ⊕ Tree V C true → ℕ
  | .inl t => updates t+2
  | .inr t => updates t+2

def incidenceSize (F : Forest V C) (E : Finset (V×C)) : ℕ :=
  (F.map componentSize).sum + E.card

/-- Abstract adjacency-list cost: per branch, count message operations,
    component accumulation, one pass over marked bits and extra edges,
    and one minimum update. The empty input needs one initialization. -/
def enumerationWork (F : Forest V C) (E : Finset (V×C)) (S : Finset V) : ℕ :=
  (S.powerset.card) * (1 + (F.map componentWork).sum + S.card + 4*E.card)

end Bits

end ParityForest


