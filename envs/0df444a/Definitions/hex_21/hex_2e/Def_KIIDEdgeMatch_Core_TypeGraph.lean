-- Prove2me | Definitions.hex_21.hex_2e.Def_KIIDEdgeMatch_Core_TypeGraph
-- name    : KIIDEdgeMatch_Core_TypeGraph
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:41:12.753458+00:00
-- url     : https://prove2.me/theorems/212e68ab-78c3-5bfc-acfc-2ae362b16711
-- title:
--   Type-graphs (multigraphs), matchings, $\nu(G)$, maximum and perfect matchings
-- statement:
--   A **type-graph** $G(V,E)$ of online matching with known i.i.d. (KIID) edge arrivals has a finite vertex set $V$ and a finite, **nonempty** set $E$ of edge types; each edge type $e$ has two distinct endpoints. After the paper's reduction to unit arrival rates ($m_e = 1$) the type-graph is a **multigraph**: several edge types may join the same two vertices and are still different types (footnote 3). The graph need not be bipartite. $m = |E|$ is the number of edge types, and also the number of online edges. $E(u)$ is the set of edge types incident to $u$ (parallel types counted separately).
--
--   A **matching** is a set of edge types that are pairwise vertex-disjoint (so it contains at most one of several parallel types). $\nu(G) = n$ is the maximum size of a matching, a **maximum matching** $M^*$ is a matching of maximum cardinality, and $G$ **admits a perfect matching** if some matching covers every vertex.
--
--   **Formalization Note** The underlying graph and its matchings are the published `EdmondsMatching65.Polyhedron.Graph` and `EdmondsMatching65.Polyhedron.IsMatching` (a finite loopless graph with parallel edges allowed, endpoints an unordered pair `Sym2 V`); this module adds only that $E$ is nonempty. A maximum matching is `EdmondsMatching65.Polyhedron.IsMaximumMatching` with unit weights $c \equiv 1$, i.e. maximum cardinality. Mathlib's `SimpleGraph` matchings are not used: they would identify parallel types.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, §2, p. 7 (PDF 8), footnote 3

import Mathlib
import Definitions.hex_58.hex_a7.Def_EdmondsMatching65_Polyhedron_Graph

namespace KIIDEdgeMatch

open Classical

noncomputable section

/-- A **type-graph** of online matching with KIID edge arrivals (Feng, Li, Wu, *Online Matching
with KIID Edge Arrivals*, arXiv:2606.16537v1, §2, p. 7, PDF 8): a loopless graph in the sense of the
published `EdmondsMatching65.Polyhedron.Graph` (vertices `V`, edge types `E`, `ends e : Sym2 V` with
two distinct endpoints) whose set of edge types is nonempty. Finiteness is supplied by
`[Fintype V] [Fintype E]` at every use.

After the paper's w.l.o.g. reduction to unit arrival rates `m_e = 1` the type-graph is a
**multigraph**: two edge types may have the same endpoints (footnote 3, p. 7) and are still
different types. The graph need not be bipartite. -/
structure TypeGraph (V E : Type*) extends EdmondsMatching65.Polyhedron.Graph V E where
  /-- The set of edge types is nonempty. -/
  nonempty : Nonempty E

namespace TypeGraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- `m = |E|`, the number of edge types, which is also the number of online edges (p. 7). -/
def m (_G : TypeGraph V E) : ℕ := Fintype.card E

/-- `E(u)`, the set of edge types incident to `u` (p. 7); parallel types are counted separately. -/
def incident (u : V) : Finset E := Finset.univ.filter fun e => u ∈ G.ends e

/-- The vertices covered by a set `S` of edge types. -/
def verts (S : Finset E) : Set V := {v | ∃ e ∈ S, v ∈ G.ends e}

/-- `ν(G) = n`, the maximum size of a matching of the type-graph (p. 7); a matching is a set of
pairwise vertex-disjoint edge types (`EdmondsMatching65.Polyhedron.IsMatching`), so it contains at
most one of several parallel types. -/
def nu : ℕ :=
  ((Finset.univ : Finset (Finset E)).filter
    (EdmondsMatching65.Polyhedron.IsMatching G.toGraph)).sup Finset.card

/-- `M*` is a **maximum matching** of `G` (p. 7): a matching of maximum cardinality, i.e. a maximum
matching of `EdmondsMatching65.Polyhedron` for the unit weights `c ≡ 1`. -/
def IsMaxMatching (M : Finset E) : Prop :=
  EdmondsMatching65.Polyhedron.IsMaximumMatching G.toGraph (fun _ => 1) M

/-- `G` **admits a perfect matching** (p. 7): some matching covers every vertex (then
`|V| = 2n`). -/
def HasPerfectMatching : Prop :=
  ∃ M : Finset E, EdmondsMatching65.Polyhedron.IsMatching G.toGraph M ∧ ∀ v : V, v ∈ G.verts M

end TypeGraph

end

end KIIDEdgeMatch


