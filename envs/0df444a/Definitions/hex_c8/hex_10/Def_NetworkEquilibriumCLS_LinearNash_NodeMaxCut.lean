-- Prove2me | Definitions.hex_c8.hex_10.Def_NetworkEquilibriumCLS_LinearNash_NodeMaxCut
-- name    : NetworkEquilibriumCLS_LinearNash_NodeMaxCut
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T02:36:17.186872+00:00
-- url     : https://prove2.me/theorems/c8102652-cb0b-5f82-b211-16e55730e294
-- title:
--   Local-Node-Max-Cut (vertex-weighted local max cut)
-- statement:
--   **Local-Node-Max-Cut** (Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos and Skoulakis).
--
--   A vertex-weighted graph has vertices $0,\dots,n-1$, each vertex $v$ carrying a positive integer weight $w_v$. In Node-Max-Cut, each edge $\{u,v\}$ has weight
--   $$w_{uv}=w_u\,w_v .$$
--   A cut is a map $b:\{0,\dots,n-1\}\to\{0,1\}$, and its value is the total weight of the edges whose endpoints lie on different sides. The cut is **locally optimal** if no single-vertex flip increases its value.
--
--   The search problem takes the binary code of such a graph and asks for a locally optimal cut, written as the bit string $b_0b_1\cdots b_{n-1}$.
--
--   This is the problem that FKLMPS reduce Circuit-Flip to. Since it is a special case of Local-Max-Cut, it transfers PLS-hardness to weighted Local-Max-Cut.
--
--   **Formalization Note** The graph is given by its vertex count, the list of vertex weights, and an $n\times n$ matrix of $0/1$ adjacency entries; only the entries $(i,j)$ with $i<j$ are read. The local-optimality condition is `LocalMaxCut` applied to the edge weights $\mathrm{adj}_{ij}\,w_iw_j$. FKLMPS exclude the two trivial cuts $\emptyset,V$; this formalization does not, which only matters for graphs without edges.
-- source:
--   Fotakis, Kandiros, Lianeas, Mouzakis, Patsilinakos, Skoulakis, Node-Max-Cut and the Complexity of Equilibrium in Linear Weighted Congestion Games, arXiv:1911.08704v2, §2 'Max-Cut and Node-Max-Cut' (PDF p.5) and Theorem 4 (p.10)

import Mathlib
import Definitions.hex_84.hex_8a.Def_NetworkEquilibriumCLS_LinearNash_LocalMaxCut

namespace NetworkEquilibriumCLS.LinearNash

/-- A vertex-weighted graph on vertices `0, …, n-1`: vertex weights `wt` and adjacency entries
`adj i j ∈ {0, 1}`; only the entries with `i < j` are used. -/
structure NodeGraph where
  n : ℕ
  wt : Fin n → ℕ
  adj : Fin n → Fin n → ℕ

/-- The weight of the pair `{i, j}`: the product of the endpoint weights if it is an edge. -/
def NodeGraph.edgeW (G : NodeGraph) (i j : Fin G.n) : ℕ := G.adj i j * (G.wt i * G.wt j)

/-- Positive vertex weights and 0/1 adjacency entries. -/
def NodeGraph.Valid (G : NodeGraph) : Prop := (∀ i, 0 < G.wt i) ∧ ∀ i j, G.adj i j ≤ 1

def encNodeGraph (G : NodeGraph) : List Bool :=
  encNat G.n ++ encList encNat (List.ofFn G.wt) ++
    encList (encList encNat) (List.ofFn fun i => List.ofFn (G.adj i))

/-- **Local-Node-Max-Cut**: find a cut that no single-vertex flip improves, where an edge
`{u, v}` weighs `w_u w_v`. -/
def nodeMaxCutSearch : SearchProblem where
  valid x := ∃ G : NodeGraph, G.Valid ∧ encNodeGraph G = x
  answer x y := ∃ G : NodeGraph, G.Valid ∧ encNodeGraph G = x ∧
    ∃ b : Fin G.n → Bool, y = List.ofFn b ∧ LocalMaxCut G.edgeW b

end NetworkEquilibriumCLS.LinearNash


