-- Prove2me | Definitions.hex_b1.hex_d9.Def_DynApproxIdx_Main_IndexedStartReporting
-- name    : DynApproxIdx_Main_IndexedStartReporting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:30:29.895464+00:00
-- url     : https://prove2.me/theorems/b1d96267-f829-5575-be8c-a3502cbae34d
-- title:
--   Indexed interval testing and complete reporting for hard patterns
-- statement:
--   The executable interval test uses packed run rows, shared parse endpoints, the sorted seed array, and indexed edit or Hamming comparisons.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Sections 5, 7 and 9. Indexed fragment restriction and bounded anchor retrieval.

import Definitions.hex_ed.hex_94.Def_DynApproxIdx_Main_SubstringAnchorIndex
import Definitions.hex_53.hex_1d.Def_DynApproxIdx_Main_ReportingIntervals

namespace DynApproxIdx.Main.IndexedStartReporting
open IndexedFragmentKeys NamedFragmentLCE SubstringAnchorIndex IndexedAnchorRows ReportingIntervals

/-- Run one interval query using the prepared global seed array, numeric
pattern split offsets, full-word named LCE indexes, and the shared parse rows. -/
def interval (κ : QKind) (A B : NamedIndex) (m n : ℕ) (keys : Array ℕ) (cuts : List ℕ)
    (tree : RowSeq) (rows : List IndexedFragmentKeys.Row) (runRow : IndexedFragmentKeys.Row)
    (passes : List FragmentPass) (width : ParseSymbol→ℕ) (alpha reach k lo hi : ℕ) : Bool :=
  let e:=min n (hi+(m-k))
  let anchors:=edgeQuery tree rows runRow passes width lo e alpha reach
  checkEdges κ A B m n keys cuts anchors.1 k lo hi

end DynApproxIdx.Main.IndexedStartReporting


