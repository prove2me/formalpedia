-- Prove2me | Definitions.hex_59.hex_11.Def_DynApproxIdx_Main_NativeGoodFallbackImageLive
-- name    : DynApproxIdx_Main_NativeGoodFallbackImageLive
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T02:33:18.50479+00:00
-- url     : https://prove2.me/theorems/5911f243-e326-5ba9-a371-39f85ea113ec
-- title:
--   Convert the stable fallback image to good-mode live state
-- statement:
--   After a nonempty edit history, the stable fallback-image relation yields a raw fallback live state. Raising the sticky fallback flag while preserving the other heap cells then gives the good-mode live invariant.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_64.hex_5f.Def_DynApproxIdx_Main_NativeGoodFallbackImage
import Definitions.hex_a2.hex_4e.Def_DynApproxIdx_Main_NativeGoodLiveFromFallbackImage

namespace DynApproxIdx.Main.NativeGoodFallbackImageLive
open DynBrooks NativeFallbackImage NativeGoodFallbackImage NativeGoodLiveFromFallbackImage
open FixedScaleController (observe)
open NativeGoodEditIngress (GoodLive)

/-- After a nonempty edit history, the stable good-mode image supplies the fallback raw text
image needed by the good-edit ingress. -/
def Spec (sc M X E N C : ℕ) : Prop :=
  ∀ {w : ℕ} (es : List Op) (ts : List ℕ) (coins : ℕ) (c : DynBrooks.Config w),
    es ≠ [] → image sc M X E N C es ts coins c.mem →
    ∃ (U inv B top : ℕ) (t : OrderedNameTable.Table) (L : List ParseSymbol)
      (old : OrderedNameTable.Table),
      GoodLive (RangeTree.RAM.cap sc) U inv B top t L old ts (observe c)

end DynApproxIdx.Main.NativeGoodFallbackImageLive


