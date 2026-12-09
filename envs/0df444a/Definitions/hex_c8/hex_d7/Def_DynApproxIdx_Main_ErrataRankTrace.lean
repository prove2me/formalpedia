-- Prove2me | Definitions.hex_c8.hex_d7.Def_DynApproxIdx_Main_ErrataRankTrace
-- name    : DynApproxIdx_Main_ErrataRankTrace
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:28:46.388001+00:00
-- url     : https://prove2.me/theorems/c8d70097-48d0-563f-bd6f-906a621ae8b6
-- title:
--   Comparison-by-comparison trace of routed errata groups
-- statement:
--   The verified weighted routing program's returned subtree handles are partitioned by comparison. Each comparison emits at most two groups of weight at most the corresponding visited subtree. Successive visited subtree masses halve, and the mass at comparison i times two to the i is at most the original mass. The flattened emitted packets are a permutation of all handles returned on both sides.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, weighted-group recurrences.

import Definitions.hex_9d.hex_41.Def_DynApproxIdx_Main_ErrataGroupRouting
namespace DynApproxIdx.Main.ErrataRankTrace
open WeightedGroups GroupRouting

/-- Each comparison may emit at most two group handles. Keep both in the same list to
charge the recursive searches on either side of the query at this level. -/
def emitted (q : ℕ) : Tree → List (List Piece)
  | .empty => []
  | .node a t b =>
    if q < t.1 then [.one t,.sub b] :: emitted q a
    else if t.1 < q then [.sub a,.one t] :: emitted q b
    else [[.sub a,.sub b]]

def visited (q : ℕ) : Tree → List ℕ
  | .empty => []
  | .node a t b => mass (contents (.node a t b)) ::
    (if q < t.1 then visited q a else if t.1 < q then visited q b else [])
end DynApproxIdx.Main.ErrataRankTrace


