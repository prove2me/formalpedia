-- Prove2me | Definitions.hex_de.hex_4d.Def_DynApproxIdx_Main_NativePublishedWindowSeparation
-- name    : DynApproxIdx_Main_NativePublishedWindowSeparation
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:24:18.272742+00:00
-- url     : https://prove2.me/theorems/de4dca4a-ac9a-5395-b554-fd29132134af
-- title:
--   The published old source precedes its row allocation start
-- statement:
--   The old publication record places its source before its emitted rows. Combined with active-window disjointness and one-fragment edge contexts, this yields exactly the old-limit/new-source or new-limit/old-output-start separation required to run the new side safely.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativePublishedWindowSeparation
open NativeExecutePatchPair NativeRunBoundaries DualPatchFringes

/-- Active-window disjointness yields the source-order disjunction required by the pair's
old-to-new readiness contract, once old publication has placed its source before its output. -/
def Spec : Prop :=
  ∀ (e : Edges) (x y : WindowData) (start : ℕ),
    3 ≤ x.middle → 3 ≤ y.middle → e.lower.toList.length ≤ 1 → e.upper.toList.length ≤ 1 →
    (∀ z, active x.middle x.ids.length z → ¬ active y.middle y.ids.length z) →
    x.source = x.middle - 3 * e.lower.toList.length →
    x.limit = x.middle + 3 * x.ids.length + 3 * e.upper.toList.length →
    y.source = y.middle - 3 * e.lower.toList.length →
    y.limit = y.middle + 3 * y.ids.length + 3 * e.upper.toList.length →
    x.source ≤ start → x.limit ≤ y.source ∨ y.limit ≤ start

end DynApproxIdx.Main.NativePublishedWindowSeparation


