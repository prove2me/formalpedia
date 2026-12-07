-- Prove2me | Definitions.hex_98.hex_e2.Def_WalkingCat_TannerThickness
-- name    : WalkingCat_TannerThickness
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T10:08:19.064493+00:00
-- url     : https://prove2.me/theorems/98e204c2-7681-5cfb-9d29-8daf66b59c55
-- title:
--   Bipartite Tanner graphs, biplanarity and bipartite thickness
-- statement:
--   Let $G$ be a finite simple graph.
--
--   1. $G$ is a **bipartite Tanner graph** on $D\sqcup C$ (data vertices $D$, check vertices $C$) if every edge joins a vertex of $D$ to a vertex of $C$.
--   2. $G$ is **biplanar** if its edge set can be partitioned into two planar graphs on the same vertex set: there are planar graphs $G_1,G_2$ on $V(G)$ with $E(G)=E(G_1)\sqcup E(G_2)$.
--   3. The **bipartite thickness** of a bipartite graph $G$ is the least $k\in\mathbb N$ such that $E(G)$ can be partitioned among $k$ planar graphs $H_1,\dots,H_k$ on $V(G)$ (every edge of $G$ lies in exactly one $H_i$, and every edge of every $H_i$ is an edge of $G$).
--
--   Sub-graphs of a bipartite graph are bipartite, so "planar bipartite graphs" in the paper's definition are exactly the planar graphs here. A graph is biplanar exactly when its bipartite thickness is at most $2$. These notions express the constraint of superconducting syndrome-extraction layouts, whose Tanner graphs must be split into two planar layers.
--
--   **Formalization Note** Planarity is the published combinatorial notion `LeanPool.K5MinorFreeChoosability.IsPlanar`: a rotation system with zero Euler defect, which for finite graphs is equivalent to an embedding in the sphere. The bipartite thickness is an infimum of natural numbers; for a finite graph the set is nonempty (one single-edge planar graph per edge).
-- source:
--   arXiv:2604.19481v1, App. F, p. 108 (definition of biplanar and bipartite thickness)

import Mathlib
import Definitions.hex_76.hex_99.Def_LeanPool_K5MinorFreeChoosability_Planar_Embedding

/-!
Bipartite Tanner graphs, biplanarity and bipartite thickness, following Tripier et al.,
arXiv:2604.19481v1, App. F, p. 108. Planarity is the published combinatorial notion
`LeanPool.K5MinorFreeChoosability.IsPlanar` (a rotation system of zero Euler defect).
-/

namespace WalkingCat

open LeanPool.K5MinorFreeChoosability

/-- `G` is a bipartite Tanner graph on `D ⊔ C` (data vertices `D`, check vertices `C`): every
edge joins a vertex of `D` to a vertex of `C`. -/
def IsTannerGraph {D C : Type*} (G : SimpleGraph (D ⊕ C)) : Prop :=
  (∀ d d' : D, ¬ G.Adj (Sum.inl d) (Sum.inl d')) ∧ (∀ c c' : C, ¬ G.Adj (Sum.inr c) (Sum.inr c'))

/-- `G` is **biplanar**: its edge set is the disjoint union of the edge sets of two planar
graphs `G₁`, `G₂` on the same vertex set (arXiv:2604.19481v1, p. 108). -/
def IsBiplanar {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ G₁ G₂ : SimpleGraph V, G₁.edgeSet ∪ G₂.edgeSet = G.edgeSet ∧
    Disjoint G₁.edgeSet G₂.edgeSet ∧ IsPlanar G₁ ∧ IsPlanar G₂

/-- The edge set of `G` is partitioned among `k` planar graphs `H 0, …, H (k-1)` on the vertex
set of `G`: every edge of `G` is an edge of some `H i`, every edge of each `H i` is an edge of
`G`, distinct `H i` share no edge, and each `H i` is planar. -/
def HasPlanarPartition {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ H : Fin k → SimpleGraph V, (∀ e, e ∈ G.edgeSet ↔ ∃ i, e ∈ (H i).edgeSet) ∧
    (∀ i j, i ≠ j → Disjoint (H i).edgeSet (H j).edgeSet) ∧ ∀ i, IsPlanar (H i)

/-- The **bipartite thickness** of a bipartite graph `G`: the least number of planar (hence
bipartite) graphs on the vertex set of `G` among which the edges of `G` can be partitioned. -/
noncomputable def bipartiteThickness {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | HasPlanarPartition G k}

end WalkingCat


