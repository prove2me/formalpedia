-- Prove2me | Definitions.hex_33.hex_87.Def_DynApproxIdx_Main_NativePublishedOldCharge
-- name    : DynApproxIdx_Main_NativePublishedOldCharge
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:53:34.282785+00:00
-- url     : https://prove2.me/theorems/33879de4-f3c9-5933-980f-8742ea544aa7
-- title:
--   New-side name charge after old-side publication
-- statement:
--   After publishing the old side, the name-table charge for the new side is bounded by the same charge computed from the original dictionary count plus both patch sizes.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived from native_published_old_count and monotonicity of the numeric batch charge.

import Definitions.hex_1e.hex_4b.Def_DynApproxIdx_Main_NativePublishedOldCount

namespace DynApproxIdx.Main.NativePublishedOldCharge
open NativeExecutePatchPair NativeNumericBatch NumericParsePass

/-- Bound the next-side name charge by charging against both prepared patch sizes. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root : ℕ) (e : Edges) (x y : WindowData)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (c : DynBrooks.Config bits),
    Ready σ B top root .old e x w side t L c →
    ∀ (words start root' : ℕ) (L' : List ParseSymbol)
      (g : RangeTree.RAM.NatState) (d : DynBrooks.Config bits),
      Published σ B top words start root' e x .old w side t L L' g d →
      wordCharge (OrderedNameTable.count (pack t (x.rows e side)).2 + y.size e) * y.size e ≤
        wordCharge (OrderedNameTable.count t + x.size e + y.size e) * y.size e

end DynApproxIdx.Main.NativePublishedOldCharge


