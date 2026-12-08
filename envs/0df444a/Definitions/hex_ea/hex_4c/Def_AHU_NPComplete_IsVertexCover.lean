-- Prove2me | Definitions.hex_ea.hex_4c.Def_AHU_NPComplete_IsVertexCover
-- name    : AHU_NPComplete_IsVertexCover
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:55:08.564481+00:00
-- url     : https://prove2.me/theorems/ea4c083c-2c20-5f34-af14-47e44be365d6
-- title:
--   Vertex covers, Hamilton circuits, cycles, feedback vertex and edge sets, directed Hamilton circuits (§10.4)
-- statement:
--   For an undirected graph $G=(V,E)$: a **vertex cover** is a subset $S\subseteq V$ such that each edge of $G$ is incident upon some vertex in $S$; a **Hamilton circuit** is a cycle of $G$ containing every vertex of $V$; $G$ is $k$-colorable if the colors $1,\dots,k$ can be assigned to the vertices with no two adjacent vertices of the same color (Mathlib's `SimpleGraph.Colorable G k`). For a directed graph $G=(V,E)$: a **feedback vertex set** is a subset $S\subseteq V$ such that every cycle of $G$ contains a vertex in $S$; a **feedback edge set** is a subset $F\subseteq E$ such that every cycle of $G$ contains an edge in $F$; a **directed Hamilton circuit** is a cycle containing every vertex of $V$. A cycle is a simple path of length at least $1$ that begins and ends at the same vertex; in an undirected graph a cycle has length at least $3$.
--
--   **Formalization Note** Undirected cycles are Mathlib's `SimpleGraph.Walk.IsCycle` and Hamilton circuits its `IsHamiltonianCycle`. A directed cycle $v_1,\dots,v_m,v_1$ ($m\ge1$) is an injective map $c:\mathrm{Fin}\,m\to V$ with an edge from $c\,i$ to $c\,(i+1 \bmod m)$; a self-loop is a cycle of length $1$.
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Section 10.4, p. 378 (cycles: Section 2.3, p. 50)

import Mathlib

/-!
The graph notions of §10.4 — Aho, Hopcroft & Ullman, *The Design and Analysis of Computer
Algorithms* (1974), p. 378, with the graph terminology of §2.3, p. 50.

Undirected graphs `G = (V, E)` (p. 378):
1. a *vertex cover* of `G` is a subset `S ⊆ V` such that each edge of `G` is incident upon some
   vertex in `S`;
2. a *Hamilton circuit* is a cycle of `G` containing every vertex of `V`;
3. `G` is *k-colorable* if the integers `1, …, k` can be assigned to the vertices so that no two
   adjacent vertices get the same color — this is Mathlib's `SimpleGraph.Colorable G k`
   (a coloring by `Fin k`), used directly.

Directed graphs `G = (V, E)` (p. 378):
1. a *feedback vertex set* is a subset `S ⊆ V` such that every cycle of `G` contains a vertex
   in `S`;
2. a *feedback edge set* is a subset `F ⊆ E` such that every cycle of `G` contains an edge in `F`;
3. a *directed Hamilton circuit* is a cycle containing every vertex of `V`.

A cycle (p. 50) is a simple path of length at least 1 which begins and ends at the same vertex
(all edges and all vertices distinct except the first and last); in an undirected graph a cycle
has length at least 3.  For undirected graphs this is Mathlib's `SimpleGraph.Walk.IsCycle`
(a closed trail, not nil, whose support without its first vertex has no repetition; such walks
have length at least 3).  For directed graphs a cycle `v₁, …, vₘ, v₁` (`m ≥ 1`) is given by the
injective map `c : Fin m → V`, `c i = v_{i+1}`, with an edge from each `c i` to `c (i + 1 mod m)`;
distinct vertices make the edges distinct.  A self-loop `(v, v)` is a cycle of length 1.
-/

namespace AHU.NPComplete

variable {V : Type*}

/-- p. 378: `S` is a vertex cover of the undirected graph `G`: each edge of `G` is incident upon
some vertex in `S`. -/
def IsVertexCover (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u v, G.Adj u v → u ∈ S ∨ v ∈ S

/-- p. 378: the undirected graph `G` has a Hamilton circuit, a cycle containing every vertex
(Mathlib's Hamiltonian cycle: a cycle whose tail visits every vertex exactly once). -/
def HasHamiltonCircuit [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ (a : V) (p : G.Walk a a), p.IsHamiltonianCycle

/-- p. 50: `c : Fin m → V` lists the vertices `c 0, …, c (m-1)` of a cycle of the directed
graph `G`: `m ≥ 1`, the vertices are distinct, and there is an edge from each `c i` to the next
vertex `c (i + 1 mod m)`. -/
def IsDirCycle (G : Digraph V) {m : ℕ} (c : Fin m → V) : Prop :=
  0 < m ∧ Function.Injective c ∧ ∀ i : Fin m, G.Adj (c i) (c (finRotate m i))

/-- p. 378: `S` is a feedback vertex set of the directed graph `G`: every cycle of `G` contains
a vertex in `S`. -/
def IsFeedbackVertexSet (G : Digraph V) (S : Set V) : Prop :=
  ∀ (m : ℕ) (c : Fin m → V), IsDirCycle G c → ∃ i, c i ∈ S

/-- p. 378: `F` is a feedback edge set of the directed graph `G`: `F ⊆ E`, and every cycle of
`G` contains an edge in `F` (an edge is the ordered pair `(tail, head)`). -/
def IsFeedbackEdgeSet (G : Digraph V) (F : Set (V × V)) : Prop :=
  (∀ e ∈ F, G.Adj e.1 e.2) ∧
    ∀ (m : ℕ) (c : Fin m → V), IsDirCycle G c → ∃ i, (c i, c (finRotate m i)) ∈ F

/-- p. 378: the directed graph `G` has a directed Hamilton circuit, a cycle containing every
vertex of `V`. -/
def HasDirHamiltonCircuit (G : Digraph V) : Prop :=
  ∃ (m : ℕ) (c : Fin m → V), IsDirCycle G c ∧ Function.Surjective c

end AHU.NPComplete


