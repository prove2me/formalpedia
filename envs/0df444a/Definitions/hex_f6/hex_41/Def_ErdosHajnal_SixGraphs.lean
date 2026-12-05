-- Prove2me | Definitions.hex_f6.hex_41.Def_ErdosHajnal_SixGraphs
-- name    : ErdosHajnal_SixGraphs
-- status  : Definition
-- author  : @nirsi_math
-- created : 2026-12-05T01:48:22.443434+00:00
-- url     : https://prove2.me/theorems/f641f412-1dfe-5c40-904a-ff0a42894ba5
-- title:
--   The six prime leaf-free graphs on six vertices
-- statement:
--   **The six prime graphs on six vertices with no vertex of degree one in the graph or its complement.**
--
--   A graph is *prime* when every module is empty, the whole vertex set, or a singleton. On six vertices primeness excludes isolated and universal vertices, so the hypothesis that neither the graph nor its complement has a vertex of degree one leaves only the degrees two and three. Exactly six graphs satisfy these conditions up to isomorphism, and they form three complementary pairs:
--
--   1. the $6$-cycle and the triangular prism;
--   2. the $6$-cycle with a chord joining two opposite vertices, and its $8$-edge complement;
--   3. the $5$-cycle with a vertex adjacent to two adjacent vertices of the cycle, and its $8$-edge complement.
--
--   The definition `sixEdgeSet` records the edge set of each labelled graph on `Fin 6`, and `sixGraph` is the corresponding `SimpleGraph (Fin 6)`. The indices are grouped in the complementary pairs `(0, 5)`, `(1, 3)`, `(2, 4)`: `0` is the $6$-cycle, `5` the triangular prism, `1` and `2` the two $7$-edge graphs, and `3` and `4` their $8$-edge complements.
--
--   **Formalization Note** `sixEdgeSet : Fin 6 → Finset (Sym2 (Fin 6))` lists the edges, and `sixGraph i` is `SimpleGraph.fromEdgeSet (sixEdgeSet i)`. The six graphs are the objects appearing in the finite classification step of the six-vertex leaf-free case of the prime Erdős–Hajnal problem.
-- source:
--   The classification is an elementary enumeration of the $2^{15}$ labelled graphs on six vertices; it is the finite six-vertex case of the substitution reduction of N. Alon, J. Pach, J. Solymosi, Ramsey-type theorems with forbidden subgraphs, Combinatorica 21 (2001), 155-170, and the leaf reduction of T. Nguyen, A. Scott, P. Seymour, Induced subgraph density. IV. New graphs with the Erdos-Hajnal property, Transactions of the AMS (2026), arXiv:2307.06455, Theorem 1.7.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Sym.Sym2

/-!
# The six prime graphs on six vertices with no leaf in the graph or its complement

A graph is *prime* when all its modules are empty, the whole vertex set, or a
single vertex.  On six vertices, primeness excludes vertices of degree zero and
degree five, so the hypothesis that neither the graph nor its complement has a
vertex of degree one leaves only degrees two and three.  Exactly six graphs
satisfy these conditions up to isomorphism, forming three complementary pairs:

* the 6-cycle and the triangular prism;
* two 7-edge graphs, each paired with its 8-edge complement.

This file records the six labelled graphs on `Fin 6` used by the finite
classification of the six-vertex leaf-free case of the prime Erdős–Hajnal
problem.
-/

open SimpleGraph

namespace ErdosHajnal

/-- The edge set of the `i`-th prime graph on six vertices with no vertex of
degree one in the graph or in its complement.  The indices are grouped in
complementary pairs `(0, 5)`, `(1, 3)`, `(2, 4)`. -/
def sixEdgeSet : Fin 6 → Finset (Sym2 (Fin 6))
  | 0 => {s(0, 4), s(0, 5), s(1, 3), s(1, 5), s(2, 3), s(2, 4)}
  | 1 => {s(0, 3), s(0, 4), s(0, 5), s(1, 3), s(1, 5), s(2, 3), s(2, 4)}
  | 2 => {s(0, 1), s(0, 4), s(0, 5), s(1, 3), s(1, 5), s(2, 3), s(2, 4)}
  | 3 => {s(0, 1), s(0, 3), s(0, 5), s(1, 2), s(1, 5), s(2, 3), s(2, 4), s(3, 4)}
  | 4 => {s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 3), s(1, 5), s(2, 3), s(2, 4)}
  | 5 => {s(0, 3), s(0, 4), s(0, 5), s(1, 2), s(1, 4), s(1, 5), s(2, 3), s(2, 5), s(3, 4)}

/-- The `i`-th prime graph on six vertices with no vertex of degree one in the
graph or in its complement.  The indices are grouped in complementary pairs
`(0, 5)`, `(1, 3)`, `(2, 4)`: `0` is the 6-cycle and `5` the triangular prism,
`1` and `2` are the two 7-edge graphs, and `3` and `4` are their 8-edge
complements. -/
def sixGraph (i : Fin 6) : SimpleGraph (Fin 6) :=
  SimpleGraph.fromEdgeSet (sixEdgeSet i : Set (Sym2 (Fin 6)))

instance sixGraphDecidableRel (i : Fin 6) : DecidableRel (sixGraph i).Adj := by
  unfold sixGraph
  infer_instance

@[simp] lemma sixGraph_adj (i : Fin 6) (v w : Fin 6) :
    (sixGraph i).Adj v w ↔ s(v, w) ∈ (sixEdgeSet i : Set (Sym2 (Fin 6))) ∧ v ≠ w := by
  simp [sixGraph, SimpleGraph.fromEdgeSet_adj]

end ErdosHajnal


