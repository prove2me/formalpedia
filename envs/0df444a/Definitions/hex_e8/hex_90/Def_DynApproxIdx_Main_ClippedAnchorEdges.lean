-- Prove2me | Definitions.hex_e8.hex_90.Def_DynApproxIdx_Main_ClippedAnchorEdges
-- name    : DynApproxIdx_Main_ClippedAnchorEdges
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:23:21.595585+00:00
-- url     : https://prove2.me/theorems/e89017fe-53a7-57f3-af70-24ead3e7d5a0
-- title:
--   Boundary anchors of clipped text fragments
-- statement:
--   The bounded edge rows and edge children of a fragment parse, enumerated by their original-letter endpoints.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Restriction stability of the physical anchors under the shared recompression passes.

import Definitions.hex_6d.hex_6d.Def_DynApproxIdx_Main_LocalAnchorCatalog

namespace DynApproxIdx.Main.ClippedAnchor
open AnchorCatalog

def endpoint (s : List ParseSymbol) (i : ℕ) := (fragmentSpelling (s.take (i+1))).length

/-- Only examine the two edge bands in the fragment's own run table. The
first and last bands of rows and children are generated without overlap. -/
def centers (s : List ParseSymbol) (depth alpha reach : ℕ) : List ℕ :=
  let rows:=parseRuns s
  (offsets rows.length (depth+reach)).flatMap (fun q =>
    let row:=rows.getD q (ParseSymbol.letter 0,0)
    let off:=(expand (rows.take q)).length
    (offsets row.2 alpha).map (fun j => endpoint s (off+j)))

end DynApproxIdx.Main.ClippedAnchor


