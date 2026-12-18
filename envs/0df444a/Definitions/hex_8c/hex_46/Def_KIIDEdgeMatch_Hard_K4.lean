-- Prove2me | Definitions.hex_8c.hex_46.Def_KIIDEdgeMatch_Hard_K4
-- name    : KIIDEdgeMatch_Hard_K4
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:42:12.457486+00:00
-- url     : https://prove2.me/theorems/8c464e91-9561-5dfe-9b53-fe193461c33f
-- title:
--   The hard instance of Theorem 4.1: the complete graph $K_4$
-- statement:
--   The type-graph of Theorem 4.1 is the complete graph on 4 vertices: 6 edge types, one for each pair of vertices, no parallel types. So $m = 6$ and each type arrives with probability $1/6$ in each round.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, §4, p. 19 (PDF 20)

import Mathlib
import Definitions.hex_21.hex_2e.Def_KIIDEdgeMatch_Core_TypeGraph

namespace KIIDEdgeMatch

/-- The edge types of the complete graph `K₄`: the six two-element subsets of `Fin 4`. -/
abbrev K4Edge : Type := {e : Sym2 (Fin 4) // ¬ e.IsDiag}

/-- The **hard instance** of Theorem 4.1 (arXiv:2606.16537v1, §4, p. 19, PDF 20): the type-graph is
the complete graph on 4 vertices, with 6 edge types (one per pair of vertices, no parallel types),
so `m = 6` and each type arrives with probability `1/6` in each round. -/
def K4 : TypeGraph (Fin 4) K4Edge where
  ends e := e.1
  loopless e := e.2
  nonempty := ⟨⟨s(0, 1), by decide⟩⟩

end KIIDEdgeMatch


