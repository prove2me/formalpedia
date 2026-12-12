-- Prove2me | Definitions.hex_ba.hex_5c.Def_P06EdgeParity
-- name    : P06EdgeParity
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-12T19:24:13.324245+00:00
-- url     : https://prove2.me/theorems/ba5ca541-a6e5-5cbe-9bb7-2d50bfbce361
-- title:
--   Marked incidence kernel differences and parity covers
-- statement:
--   Columns have stable natural-number IDs in both graphs. The distinguished column is separately included once. For each vertex coordinate of G, label every remaining H edge by that coordinate of its G boundary. One step in the two-layer cover is an undirected traversal with that parity change.
-- source:
--   P06 marked-edge reverse incidence-kernel problem, 12 December 2026, parity-cover distance reduction.

import Mathlib.Data.Nat.Find
namespace P06EdgeParity

/-- An oriented traversal record for an edge of a finite multigraph.  Distinct
records may have identical endpoints and label, so parallel edges remain
separate; a loop is represented by equal endpoints. -/
structure Step (V : Type) where
  id : Nat
  src : V
  dst : V
  label : Bool
  deriving DecidableEq

def depart {V : Type} (e : Step V) (reverse : Bool) : V :=
  if reverse then e.dst else e.src

def arrive {V : Type} (e : Step V) (reverse : Bool) : V :=
  if reverse then e.src else e.dst

/-- Walks are edge occurrences, not sets of edges. Thus repeated traversals
remain visible and their labels accumulate modulo two. -/
inductive Walk {V : Type} (steps : List (Step V)) : V → V → Bool → Nat → Prop
  | nil (v : V) : Walk steps v v false 0
  | cons {u v w : V} {p : Bool} {n : Nat} (s : Step V) (reverse : Bool)
      (hm : s ∈ steps) (hs : depart s reverse = u) (ht : arrive s reverse = v)
      (tail : Walk steps v w p n) :
      Walk steps u w (Bool.xor s.label p) (n + 1)

/-- The parity double cover: a state remembers the accumulated edge-label
parity, and every edge traversal flips its layer exactly when its label is 1. -/
inductive LiftedWalk {V : Type} (steps : List (Step V)) :
    V → Bool → V → Bool → Nat → Prop
  | nil (v : V) (p : Bool) : LiftedWalk steps v p v p 0
  | cons {u v w : V} {p q : Bool} {n : Nat} (s : Step V) (reverse : Bool)
      (hm : s ∈ steps) (hs : depart s reverse = u) (ht : arrive s reverse = v)
      (tail : LiftedWalk steps v (Bool.xor p s.label) w q n) :
      LiftedWalk steps u p w q (n + 1)

/-- A mod-two edge chain is a finite support with each edge ID represented
at most once. -/
structure Chain (V : Type) [DecidableEq V] where
  edges : List (Step V)
  nodup : edges.Nodup

def incidence {V : Type} [DecidableEq V] (e : Step V) (v : V) : Bool :=
  Bool.xor (decide (e.src = v)) (decide (e.dst = v))

/-- Boundary parity; a loop contributes twice and hence contributes zero. -/
def boundaryAt {V : Type} [DecidableEq V] (c : Chain V) (v : V) : Bool :=
  c.edges.foldr (fun e acc => Bool.xor (incidence e v) acc) false

def chainLabel {V : Type} [DecidableEq V] (c : Chain V) : Bool :=
  c.edges.foldr (fun e acc => Bool.xor e.label acc) false

def chainSize {V : Type} [DecidableEq V] (c : Chain V) : Nat :=
  c.edges.length



/-- Each edge ID denotes a column in both incidence matrices. The marked
    edge is absent from `rest`; its H endpoints are its new endpoints. -/
structure Instance (V W : Type) where
  rest : List ℕ
  mark : ℕ
  fresh : mark ∉ rest
  H : ℕ → V × V
  G : ℕ → W × W

def column {V : Type} [DecidableEq V] (A : ℕ → V × V) (x : V) (e : ℕ) :=
  Bool.xor (decide (x=(A e).1)) (decide (x=(A e).2))

def boundary {V : Type} [DecidableEq V] (A : ℕ → V × V) (x : V) (s : List ℕ) :=
  s.foldr (fun e a => Bool.xor (column A x e) a) false

namespace Instance
variable {V W : Type} [DecidableEq V] [DecidableEq W] (I : Instance V W)

def tag (x : W) (e : ℕ) : Step V :=
  ⟨e,(I.H e).1,(I.H e).2,column I.G x e⟩

def steps (x : W) := I.rest.map (I.tag x)

def delta (x : W) := !(column I.G x I.mark)

/-- A vector containing the marked coordinate, indexed by the support
    outside that coordinate. No loops or parallel columns are removed. -/
def KernelBy (n : ℕ) : Prop :=
  ∃ s : List ℕ, s.Nodup ∧ (∀ e ∈ s, e ∈ I.rest) ∧ 1+s.length ≤ n ∧
    (∀ v, boundary I.H v (I.mark::s) = false) ∧
    ∃ x, boundary I.G x (I.mark::s) = true

/-- Reachable by budget n in a double cover: either a path in the
    requested layer or a path and an odd closed walk based anywhere. -/
def SearchBy (n : ℕ) : Prop :=
  let u := (I.H I.mark).1
  let v := (I.H I.mark).2
  ∃ x : W, (∃ q, 1+q ≤ n ∧ LiftedWalk (I.steps x) u false v (I.delta x) q) ∨
    (∃ d c z b, 1+d+c ≤ n ∧ LiftedWalk (I.steps x) u false v b d ∧
      LiftedWalk (I.steps x) z false z true c)

noncomputable def minimum (p : ℕ → Prop) : Option ℕ := by
  classical
  exact if h : ∃ n,p n then some (Nat.find h) else none

def Exact := (∀ n, I.KernelBy n ↔ I.SearchBy n) ∧ minimum I.KernelBy = minimum I.SearchBy
end Instance
end P06EdgeParity


