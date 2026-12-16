-- Prove2me | Definitions.hex_50.hex_0e.Def_P09AResult
-- name    : P09AResult
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-15T23:51:30.790266+00:00
-- url     : https://prove2.me/theorems/500eb13e-c2ae-5d92-8597-877e56247fd5
-- title:
--   Linear width lower bounds for coordinate-preserving existential encodings of vertex cover — model
-- statement:
--   The graph is specified by its bounded neighborhoods. The encoding may introduce arbitrarily many other variables and clauses, and each original bit is retained by an injection. A decomposition is described by the first step in the unique path between tree nodes. The edge coverage alternatives are for the primal and incidence graphs respectively.
-- source:
--   P09, 20261206T121815Z.

module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
@[expose] public section
set_option Elab.async false

namespace ProjectedWidth
open Finset Classical
variable {V W C T : Type}

/-- Symmetric, loopless graph with maximum degree D and vertex expansion 1/K,
measured on the inside of a cut. For a bounded-degree edge expander the loss
from counting incident vertices instead of edges is at most its degree. -/
structure Graph (V : Type) [Fintype V] (D K : ℕ) where
  N : V → Finset V
  sym : ∀ {x y}, x∈N y → y∈N x
  loop : ∀ x, x∉N x
  degree : ∀ x, (N x).card≤D
  expansion : ∀ s : Finset V, min s.card (Fintype.card V-s.card) ≤
      K * (s.filter fun x => ∃ y∈N x, y∉s).card

/-- Tree in first-step coordinates. At r the branch towards u is indexed by
its first neighbor dir r u. The sides of an edge are complementary. -/
structure Tree (T : Type) where
  dir : T → T → T
  center : ∀ r t, dir r t=r ↔ t=r
  edge : ∀ r t, t≠r → ∀ u, dir r u=dir r t ↔ dir (dir r t) u ≠ r

/-- Inputs retain their own variables. A clause is a disjunction of literals;
`lit c w b` means setting w to b satisfies one of the literals of c. -/
structure Encoding (V W C : Type) where
  input : V ↪ W
  lit : C → W → Bool → Prop

def sat (E : Encoding V W C) (y : W → Bool) := ∀ c, ∃ w, E.lit c w (y w)
variable {D K : ℕ} [Fintype V]
def covers (G : Graph V D K) (x : V → Bool) := ∀ i j, j∈G.N i → x i=true ∨ x j=true

def exactProjection (G : Graph V D K) (E : Encoding V W C) :=
  ∀ x, covers G x ↔ ∃ y, sat E y ∧ (∀ i, y (E.input i)=x i)

/-- Tree decomposition with connected variable bags and home nodes. For
primal width use empty clause bags; for incidence width include clause nodes.
In first-step coordinates, connectivity says that all paths between two
occurrences also carry that vertex. -/
structure Decomposition (E : Encoding V W C) (T : Type) (w : ℕ) where
  tree : Tree T
  vars : T → Finset W
  clauses : T → Finset C
  home : W → T
  placed : ∀ z, z∈vars (home z)
  connected : ∀ z t u r, z∈vars t → z∈vars u → tree.dir r t ≠ tree.dir r u → z∈vars r
  connectedC : ∀ c t u r, c∈clauses t → c∈clauses u → tree.dir r t ≠ tree.dir r u → c∈clauses r
  width : ∀ r, (vars r).card + (clauses r).card ≤ w+1
  edges : (∀ c i j b d, E.lit c i b → E.lit c j d → ∃ t, i∈vars t ∧ j∈vars t) ∨
    (∀ c i b, E.lit c i b → ∃ t, i∈vars t ∧ c∈clauses t)

def Lower := ∀ (V W C T : Type) [Fintype V] [Fintype T] [Nonempty T]
  (D K w : ℕ) (G : Graph V D K) (E : Encoding V W C), exactProjection G E →
  Decomposition E T w → Fintype.card V ≤ (2+8*K*(D+1)^2)*(w+1)
end ProjectedWidth


