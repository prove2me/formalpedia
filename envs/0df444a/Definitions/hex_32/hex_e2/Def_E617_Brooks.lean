-- Prove2me | Definitions.hex_32.hex_e2.Def_E617_Brooks
-- name    : E617_Brooks
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:37:26.220177+00:00
-- url     : https://prove2.me/theorems/32e22df6-9040-5842-a229-92b839d86c65
-- title:
--   Degeneracy and cut components (for Brooks's theorem)
-- statement:
--   Degeneracy orderings, degenerate and subgraph-degenerate graphs, and cut components, for Lovász's proof of Brooks's theorem. Adapted from google-deepmind/formal-papers (Apache License 2.0).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/f5de228f540f9732ea709ee0339a9dd662182cce/Problem617/Erdos617/Brooks.lean

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

open scoped Finset

namespace SimpleGraph

section EarlierNeighbors

variable {V W : Type*}

/-- The finset of indices `j < i` whose vertex `ord j` is adjacent in `G` to `ord i`. -/
def earlierNeighborFinset {n : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ord : Fin n ≃ V) (i : Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun j ↦ j < i ∧ G.Adj (ord j) (ord i)

/-- Membership characterization of `SimpleGraph.earlierNeighborFinset`. -/
@[simp, grind =]
theorem mem_earlierNeighborFinset {n : ℕ} {G : SimpleGraph V} [DecidableRel G.Adj]
    {ord : Fin n ≃ V} {i j : Fin n} :
    j ∈ G.earlierNeighborFinset ord i ↔ j < i ∧ G.Adj (ord j) (ord i) := by
  simp [earlierNeighborFinset]

/-- A vertex ordering `ord : Fin n ≃ V` is a *`d`-degeneracy ordering* of `G` if every vertex
`ord i` has at most `d` neighbors `ord j` with `j < i`. -/
def IsDegeneracyOrdering (G : SimpleGraph V) (d : ℕ) {n : ℕ} (ord : Fin n ≃ V) : Prop :=
  ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d

/-- Logical characterization of `SimpleGraph.IsDegeneracyOrdering`. -/
@[simp, grind =]
theorem isDegeneracyOrdering_iff {G : SimpleGraph V} {d n : ℕ} {ord : Fin n ≃ V} :
    G.IsDegeneracyOrdering d ord ↔
      ∀ i : Fin n, ({j : Fin n | j < i ∧ G.Adj (ord j) (ord i)} : Set (Fin n)).ncard ≤ d :=
  Iff.rfl

/-- A simple graph `G` is *`d`-degenerate* if there exists a `d`-degeneracy ordering
`ord : Fin (Nat.card V) ≃ V` of its vertices. -/
def IsDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∃ ord : Fin (Nat.card V) ≃ V, G.IsDegeneracyOrdering d ord

end EarlierNeighbors

section SubgraphDegeneracy

variable {V W : Type*}

/-- A simple graph `G` on an arbitrary vertex type `V` is *`d`-subgraph-degenerate* if every
nonempty finite subset `S ⊆ V` contains a vertex with at most `d` neighbors in `S`. -/
def IsSubgraphDegenerate (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d

/-- Logical characterization of `SimpleGraph.IsSubgraphDegenerate`. -/
@[simp, grind =]
theorem isSubgraphDegenerate_iff {G : SimpleGraph V} {d : ℕ} :
    G.IsSubgraphDegenerate d ↔
      ∀ S : Set V, S.Finite → S.Nonempty → ∃ v ∈ S, {w ∈ S | G.Adj v w}.ncard ≤ d := Iff.rfl

end SubgraphDegeneracy

section Greedy

variable {V : Type*}

end Greedy

section Helpers

variable {V : Type*}

end Helpers

section NonRegular

variable {V : Type*}

end NonRegular

section Brooks

variable {V : Type*}

/-- Predicate on a vertex list `L` asserting that every entry `v ≠ r` has a neighbor appearing
strictly later in `L`. -/
def HasLaterNeighbor (G : SimpleGraph V) (r : V) : List V → Prop
  | [] => True
  | v :: tail => (v = r ∨ ∃ w ∈ tail, G.Adj v w) ∧ HasLaterNeighbor G r tail

/-- A proper connected component `S` of `H \ {c}` separated from the rest of `H` by the cut-vertex
`c`. -/
structure IsCutComp {W : Type*} (H : SimpleGraph W) (c : W) (S : Finset W) : Prop where
  nonempty : S.Nonempty
  notMem : c ∉ S
  exists_outside : ∃ w : W, w ≠ c ∧ w ∉ S
  connected : (H.induce (S : Set W)).Connected
  boundary : ∀ a ∈ S, ∀ b : W, H.Adj a b → b = c ∨ b ∈ S

end Brooks

section IndepBound

variable {V : Type*}

end IndepBound

end SimpleGraph


