-- Prove2me | Definitions.hex_3a.hex_d5.Def_DynApproxIdx_Main_NativeReadyWindowSize
-- name    : DynApproxIdx_Main_NativeReadyWindowSize
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-12T22:59:19.240261+00:00
-- url     : https://prove2.me/theorems/3ad57906-5fc3-5ea6-8a53-952f73118e43
-- title:
--   Spelled size of a ready patch window
-- statement:
--   If a patch window is ready, its interior token count is bounded by the length of the spelled text plus the lengths of its two optional boundary fragments.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Follows from the ready window's spelling relation and the definition of the narrow patch window.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeReadyWindowSize
open NativeExecutePatchPair NativeRunBoundaries

/-- A ready patch window has one optional boundary token on each side of its spelled text. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root : ℕ) (which : NativePatchWindowLoad.Window) (e : Edges)
    (x : WindowData) (w : ℕ → ℕ) (side : ℕ → Bool)
    (t : OrderedNameTable.Table) (L : List ParseSymbol) (c : DynBrooks.Config bits),
    Ready σ B top root which e x w side t L c →
    x.size e ≤ x.text.length + e.lower.toList.length + e.upper.toList.length

end DynApproxIdx.Main.NativeReadyWindowSize


