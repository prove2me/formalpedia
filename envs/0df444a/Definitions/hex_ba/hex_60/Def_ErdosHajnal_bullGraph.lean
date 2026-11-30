-- Prove2me | Definitions.hex_ba.hex_60.Def_ErdosHajnal_bullGraph
-- name    : ErdosHajnal_bullGraph
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T20:21:46.462043+00:00
-- url     : https://prove2.me/theorems/ba602bb5-12d1-4239-abf9-cf4ae8165105
-- title:
--   The bull graph
-- statement:
--   The **bull** is the simple graph on the vertex set $\{0,1,2,3,4\}$ whose edges are exactly $\{0,1\}$, $\{1,2\}$, $\{2,3\}$, $\{1,4\}$, and $\{2,4\}$. The vertices $0,1,2,3$ then form a path, and vertex $4$ is adjacent precisely to the two middle vertices $1$ and $2$ of that path. Equivalently, $\{1,2,4\}$ is a triangle and $0$ and $3$ are pendant vertices at $1$ and $2$. This is the bull of Chudnovsky and Safra: a triangle with two pendant edges attached at two distinct vertices of the triangle.
-- source:
--   M. Chudnovsky and S. Safra, The Erdős–Hajnal conjecture for bull-free graphs, J. Combin. Theory Ser. B 98 (2008), 1301–1310, https://doi.org/10.1016/j.jctb.2008.02.005, abstract: the bull is a triangle with two pendant edges. Erdős Problem 61, https://www.erdosproblems.com/61: a $P_4$ with a new vertex adjacent to the two middle vertices.

import Mathlib.Combinatorics.SimpleGraph.Basic

open SimpleGraph

namespace ErdosHajnal

/-- The bull graph on five vertices.

Label the vertices `0,1,2,3,4`. The edges are `0—1`, `1—2`, `2—3`, `1—4`, and `2—4`.
Thus `0—1—2—3` is a path on four vertices, and vertex `4` is adjacent exactly to the
two middle vertices `1` and `2` of that path. Equivalently, `{1,2,4}` is a triangle
and `0`, `3` are pendant vertices at `1` and `2` respectively.
-/
def bullGraph : SimpleGraph (Fin 5) :=
  fromEdgeSet
    {s((0 : Fin 5), 1), s((1 : Fin 5), 2), s((2 : Fin 5), 3), s((1 : Fin 5), 4),
      s((2 : Fin 5), 4)}

end ErdosHajnal


