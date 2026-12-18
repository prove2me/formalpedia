-- Prove2me | Definitions.hex_ce.hex_b0.Def_PropRankAgg_FlowNetwork
-- name    : PropRankAgg_FlowNetwork
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:36.813484+00:00
-- url     : https://prove2.me/theorems/ceb04d53-891e-514d-9d6a-94e1db129e00
-- title:
--   Flow networks with real or unbounded capacities, flows, values and maximum flows (footnote 4)
-- statement:
--   A **flow network** $G = (V, E, c)$ is a capacitated directed graph with source $s$ and sink $t$. A **flow** is $f : E \to \mathbb R_{\ge 0}$ with $f(e) \le c(e)$ for all $e$ and conservation $\sum_{(u,v) \in E} f(u,v) = \sum_{(v,w) \in E} f(v,w)$ at every $v \ne s, t$. Its **value** is the net outflow of $s$; a **maximum flow** is a flow of maximum value.
--
--   **Formalization Note** The vertex set is a finite type; capacities live in `WithTop ℝ` ($\top$ = unbounded) and may be $0$; flows are functions on $V \times V$ vanishing off $E$. Published network definitions were not reused: `FlowsNetworks.MaxFlow.Network` has finite capacities only, and `LinearOptimization.IsFeasibleMaxFlow` indexes vertices and arcs by `Fin n`, `Fin m`, which would need a noncomputable enumeration of all $m!$ rankings, and has no maximum-flow predicate.
-- source:
--   Patrick Lederer, Proportional Representation in Rank Aggregation, arXiv:2508.16177v2, footnote 4, p. 15 (PDF 16)

import Mathlib

namespace PropRankAgg

/-- A **flow network** `G = (V, E, c)` (arXiv:2508.16177v2, footnote 4, p. 15, PDF 16): a capacitated
directed graph on a finite vertex set `V` with two designated vertices, the source `s` and the sink
`t`; every edge `e ∈ E` has a capacity `c(e)`, which may be unbounded.

**Formalization Note** The edge set is the relation `edge`; the capacity is `cap : V → V → WithTop ℝ`,
with `⊤` for an unbounded capacity and its values off `E` never used. Capacities are not required to
be positive (zero capacities are allowed, as in the networks of the Flow-adjusting Borda rule); they
are not required to be nonnegative either, which only means that a network with a negative capacity
has no flows. -/
structure FlowNetwork (V : Type) where
  /-- the source `s` -/
  source : V
  /-- the sink `t` -/
  sink : V
  /-- the edge relation: `edge u v` iff `(u, v) ∈ E` -/
  edge : V → V → Prop
  /-- the capacity `c(u, v)` of an edge (`⊤` = unbounded) -/
  cap : V → V → WithTop ℝ

namespace FlowNetwork

variable {V : Type} [Fintype V]

/-- A **flow** in `G` (arXiv:2508.16177v2, footnote 4): a function `f : E → ℝ≥0` with
(i) `f(e) ≤ c(e)` for all `e ∈ E` and (ii) `∑_{(u,v) ∈ E} f(u, v) = ∑_{(v,w) ∈ E} f(v, w)` for all
`v ∈ V \ {s, t}`.

**Formalization Note** `f` is a function on all pairs `V × V` that vanishes off `E`, so it is a
function on `E`; the conservation sums may therefore run over all of `V`. -/
def IsFlow (G : FlowNetwork V) (f : V → V → ℝ) : Prop :=
  (∀ u v, 0 ≤ f u v) ∧ (∀ u v, ¬ G.edge u v → f u v = 0) ∧
    (∀ u v, G.edge u v → ((f u v : ℝ) : WithTop ℝ) ≤ G.cap u v) ∧
    ∀ v, v ≠ G.source → v ≠ G.sink → ∑ u, f u v = ∑ w, f v w

/-- The **value** of a flow (arXiv:2508.16177v2, footnote 4): the net outflow of the source,
`∑_{(s,v) ∈ E} f(s, v) - ∑_{(v,s) ∈ E} f(v, s)`. -/
def value (G : FlowNetwork V) (f : V → V → ℝ) : ℝ :=
  ∑ v, f G.source v - ∑ v, f v G.source

/-- A **maximum flow** (arXiv:2508.16177v2, footnote 4): a flow of maximum value among all flows. -/
def IsMaxFlow (G : FlowNetwork V) (f : V → V → ℝ) : Prop :=
  G.IsFlow f ∧ ∀ g, G.IsFlow g → G.value g ≤ G.value f

end FlowNetwork

end PropRankAgg


