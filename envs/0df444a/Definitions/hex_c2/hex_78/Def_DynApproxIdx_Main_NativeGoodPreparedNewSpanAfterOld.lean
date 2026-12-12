-- Prove2me | Definitions.hex_c2.hex_78.Def_DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOld
-- name    : DynApproxIdx_Main_NativeGoodPreparedNewSpanAfterOld
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:30:13.364381+00:00
-- url     : https://prove2.me/theorems/c2780924-4061-598f-8f23-8bf473180820
-- title:
--   The good prepared new window remains readable after old-side publication
-- statement:
--   A good prepared edit places its replacement window beyond the parser's reserved scratch and updated table. Disjoint active windows order the old and new source bands; the old publication record places its output after its source. Combining these facts with the execution frame preserves the complete new-window span through old-side publication.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 9 and Appendices A–B

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair
import Definitions.hex_d5.hex_c7.Def_DynApproxIdx_Main_NativeEnterRejectedMode

namespace DynApproxIdx.Main.NativeGoodPreparedNewSpanAfterOld
open NativeExecutePatchPair NativePatchWindowLoad DualPatchFringes
open NativeNumericFormation NativeRunBoundaries SignatureArena DynBrooks

/-- The new source span survives publication of the old side when the fallback-backed prepared
window is separated from parser writes and the two prepared windows are disjoint. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top words start root parseU fallbackU : ℕ)
    (e : Edges) (x y : WindowData) (w : ℕ → ℕ) (side : ℕ → Bool)
    (t : OrderedNameTable.Table) (L L' : List ParseSymbol) (g : RangeTree.RAM.NatState)
    (before after : Config bits),
    Published σ B top words start root e x .old w side t L L' g after →
    WindowFrame .old top words start x.limit before after →
    DualPatchFringes.span (SignatureArena.observe before).mem (NativePatchWindowLoad.startField .new)
      y.middle w side e.lower e.upper y.ids →
    (∀ z, DualPatchFringes.active x.middle x.ids.length z →
      ¬ DualPatchFringes.active y.middle y.ids.length z) →
    x.source = x.middle - 3 * e.lower.toList.length →
    x.limit = x.middle + 3 * x.ids.length + 3 * e.upper.toList.length →
    y.source = y.middle - 3 * e.lower.toList.length →
    y.limit = y.middle + 3 * y.ids.length + 3 * e.upper.toList.length →
    3 ≤ x.middle → 3 ≤ y.middle → parseU + 1 ≤ fallbackU → 2 ≤ parseU → e.lower.toList.length ≤ 1 →
    e.upper.toList.length ≤ 1 → top + words ≤ parseU →
    NativeEnterRejectedMode.middle fallbackU ≤ y.middle → 157 < top → 157 < start →
    DualPatchFringes.span (SignatureArena.observe after).mem (NativePatchWindowLoad.startField .new)
      y.middle w side e.lower e.upper y.ids

end DynApproxIdx.Main.NativeGoodPreparedNewSpanAfterOld


