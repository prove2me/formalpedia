-- Prove2me | Definitions.hex_62.hex_ca.Def_ErdosHajnal_Prime
-- name    : ErdosHajnal_Prime
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-04T17:21:27.738225+00:00
-- url     : https://prove2.me/theorems/62ca3a92-c5f0-5677-8df9-e12c25746933
-- title:
--   Modules, prime graphs and homogeneous partitions
-- statement:
--   The structural vocabulary of the substitution reduction for the Erdős–Hajnal conjecture.
--
--   Let $G$ be a finite simple graph with vertex set $V(G)$.
--
--   1. A set $M\subseteq V(G)$ is a **module** if every vertex outside $M$ is either adjacent to every vertex of $M$ or to none of them.
--   2. $G$ is **prime** if every module of $G$ is empty, all of $V(G)$, or a singleton.
--   3. A **homogeneous partition** of $G$ indexed by a type $\iota$ is a family $(B_i)_{i\in\iota}$ of nonempty pairwise disjoint finite sets covering $V(G)$, such that for all distinct $i,j$ the adjacency between $B_i$ and $B_j$ is either complete or empty. Its **quotient** is the graph on $\iota$ in which $i$ and $j$ are adjacent exactly when all edges between $B_i$ and $B_j$ are present.
--
--   A graph $G$ with a homogeneous partition $(B_i)$ is obtained from its quotient by substituting the induced subgraphs $G[B_i]$ for the vertices. These are the notions used by the Alon–Pach–Solymosi substitution theorem and by the reduction of the Erdős–Hajnal conjecture to prime graphs.
--
--   **Formalization Note** The Lean file defines `ErdosHajnal.IsModule`, `ErdosHajnal.IsPrimeGraph`, the structure `ErdosHajnal.HomPartition`, and the quotient graph `ErdosHajnal.HomPartition.quotient`. A module is a `Finset`; the blocks of a homogeneous partition are `Finset`s, and `block i` is adjacent to `block j` in the quotient when every pair across the two blocks is adjacent.
-- source:
--   N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155–170, Theorem 1.1 and the definition of prime graphs; M. Chudnovsky, The Erdős–Hajnal conjecture—a survey, J. Graph Theory 75 (2014), 178–190, Section 2.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic

/-!
Modules, prime graphs and homogeneous partitions, the structural notions used by
the substitution reduction of the Erdős–Hajnal conjecture.

A *module* of a graph is a set `M` of vertices such that every vertex outside `M`
is either complete or anticomplete to `M`. A graph is *prime* when all its modules
are empty, the whole vertex set, or a single vertex. A *homogeneous partition*
splits the vertex set into nonempty blocks that are pairwise complete or pairwise
anticomplete to each other; its quotient graph records which pairs of blocks are
joined completely.
-/

open SimpleGraph

namespace ErdosHajnal

/-- A finite set `M` of vertices of `G` is a module when every vertex outside `M`
is either adjacent to every vertex of `M` or to none of them. -/
def IsModule {V : Type*} (G : SimpleGraph V) (M : Finset V) : Prop :=
  ∀ x : V, x ∉ M → (∀ y ∈ M, G.Adj x y) ∨ (∀ y ∈ M, ¬ G.Adj x y)

/-- A graph is prime when every module is empty, the whole vertex set, or a
single vertex. -/
def IsPrimeGraph {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ M : Finset V, IsModule G M → M = ∅ ∨ M = Finset.univ ∨ M.card = 1

/-- A homogeneous partition of the vertex set of `G` into nonempty blocks: the
blocks are pairwise disjoint, cover every vertex, and the adjacency between any
two distinct blocks is either complete or empty. -/
structure HomPartition {V : Type*} (G : SimpleGraph V) (ι : Type*) where
  /-- The blocks of the partition. -/
  block : ι → Finset V
  /-- Every block is nonempty. -/
  nonempty : ∀ i, (block i).Nonempty
  /-- Distinct blocks are disjoint. -/
  pairwiseDisjoint : Pairwise fun i j => Disjoint (block i) (block j)
  /-- The blocks cover every vertex. -/
  cover : ∀ v : V, ∃ i, v ∈ block i
  /-- Between distinct blocks the adjacency is complete or empty. -/
  homogeneous : ∀ i j, i ≠ j →
    (∀ x ∈ block i, ∀ y ∈ block j, G.Adj x y) ∨
    (∀ x ∈ block i, ∀ y ∈ block j, ¬ G.Adj x y)

namespace HomPartition

/-- The quotient graph of a homogeneous partition: its vertices are the blocks,
and two distinct blocks are adjacent when all edges between them are present. -/
def quotient {V : Type*} {G : SimpleGraph V} {ι : Type*}
    (P : HomPartition G ι) : SimpleGraph ι :=
  SimpleGraph.fromRel fun i j => ∀ x ∈ P.block i, ∀ y ∈ P.block j, G.Adj x y

end HomPartition

end ErdosHajnal


