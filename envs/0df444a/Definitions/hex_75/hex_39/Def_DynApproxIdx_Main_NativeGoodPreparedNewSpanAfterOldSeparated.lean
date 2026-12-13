-- Prove2me | Definitions.hex_75.hex_39.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOldSeparated
-- name    : DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOldSeparated
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:38:45.645162+00:00
-- url     : https://prove2.me/theorems/7539a861-5850-5c6e-aaed-8417fe88a6a0
-- title:
--   New patch span survives old publication with bank limits
-- statement:
--   A prepared new-window source span survives publication of the old side when the fallback source lies above parser scratch and updated parse data, and the actual bank boundary is separated from the old publication interval. The bank limit may extend beyond the end of the serialized source span.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from the prepared-window frame and fallback-source floor lemmas for the dynamic approximate text index.

import Definitions.hex_d5.hex_bf.Def_DynApproxIdx_Main_NativeGoodPreparedNewSourceFloorShifted
import Definitions.hex_2a.hex_56.Def_DynApproxIdx_Main_NativePreparedNewWindowSeparatedSpan

namespace DynApproxIdx.Main.NativeGoodPreparedNewSpanAfterOldSeparated
open NativeExecutePatchPair NativePatchWindowLoad DualPatchFringes
open NativeNumericFormation NativeRunBoundaries SignatureArena DynBrooks

/-- Transport the prepared new-window span through old publication using the actual bank
boundary separation. The bank limit may extend beyond the end of the serialized source span. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top words start parseU fallbackU : ℕ)
    (e : Edges) (x y : WindowData) (w : ℕ → ℕ) (side : ℕ → Bool)
    (before after : Config bits),
    WindowFrame .old top words start x.limit before after →
    DualPatchFringes.span (SignatureArena.observe before).mem (NativePatchWindowLoad.startField .new)
      y.middle w side e.lower e.upper y.ids →
    (x.limit ≤ y.source ∨ y.middle + 3*y.ids.length + 3*e.upper.toList.length ≤ start) →
    y.source = y.middle - 3*e.lower.toList.length →
    parseU + 1 ≤ fallbackU → 2 ≤ parseU → e.lower.toList.length ≤ 1 →
    top + words ≤ parseU → NativeEnterRejectedMode.middle fallbackU ≤ y.middle →
    157 < top → 157 < start →
    DualPatchFringes.span (SignatureArena.observe after).mem (NativePatchWindowLoad.startField .new)
      y.middle w side e.lower e.upper y.ids

end DynApproxIdx.Main.NativeGoodPreparedNewSpanAfterOldSeparated


