-- Prove2me | Definitions.hex_1e.hex_4b.Def_DynApproxIdx_Main_NativePublishedOldCount
-- name    : DynApproxIdx_Main_NativePublishedOldCount
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:49:11.431163+00:00
-- url     : https://prove2.me/theorems/1e4b60c4-3f65-5e7e-aa14-35dcc5c2f8b3
-- title:
--   Dictionary count after publishing the old patch side
-- statement:
--   When the old patch side is ready and publishes, the updated signature table contains at most the original table count plus the old side's physical patch size.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_parse_pack_count_growth and the row-count bound in the old-side publication contract.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativePublishedOldCount
open NativeExecutePatchPair NumericParsePass

/-- Publishing the old side grows the dictionary count by no more than its physical row count. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root : ℕ) (e : Edges) (x : WindowData)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (c : DynBrooks.Config bits),
    Ready σ B top root .old e x w side t L c →
    ∀ (words start root' : ℕ) (L' : List ParseSymbol)
      (g : RangeTree.RAM.NatState) (d : DynBrooks.Config bits),
      Published σ B top words start root' e x .old w side t L L' g d →
      OrderedNameTable.count (pack t (x.rows e side)).2 ≤
        OrderedNameTable.count t + x.size e

end DynApproxIdx.Main.NativePublishedOldCount


