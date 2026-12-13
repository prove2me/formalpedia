-- Prove2me | Definitions.hex_68.hex_2f.Def_DynApproxIdx_Main_NativeReadyWindowGeometryForcesEmpty
-- name    : DynApproxIdx_Main_NativeReadyWindowGeometryForcesEmpty
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T01:27:45.528252+00:00
-- url     : https://prove2.me/theorems/682f01d2-0fbe-588f-bff0-a8d57a1397b4
-- title:
--   Ready window geometry forces an empty narrowed payload
-- statement:
--   If a new patch window satisfies the load-ready contract, and its source and limit are the prepared values obtained by subtracting three words per lower boundary token and adding three words per payload and upper boundary token, then the narrowed payload must have length zero. The load-ready contract reserves nine words per narrowed symbol between the source and limit, while these prepared endpoints leave only three words per symbol.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Derived directly from NativePatchWindowLoad.Input.capacity and the prepared source and limit equations used by the new-window span bridge.

import Definitions.hex_0a.hex_fb.Def_DynApproxIdx_Main_NativeExecutePatchPair

namespace DynApproxIdx.Main.NativeReadyWindowGeometryForcesEmpty
open NativeExecutePatchPair NativeRunBoundaries

/-- Under the prepared-window source and limit equations, the current load-capacity contract
allows no narrowed payload symbols. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root : ℕ) (e : Edges) (x : WindowData)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : OrderedNameTable.Table)
    (L : List ParseSymbol) (c : DynBrooks.Config bits),
    Ready σ B top root .new e x w side t L c →
    x.source = x.middle - 3*e.lower.toList.length →
    x.limit = x.middle + 3*x.ids.length + 3*e.upper.toList.length →
    (narrow e.lower e.upper x.ids).length = 0

end DynApproxIdx.Main.NativeReadyWindowGeometryForcesEmpty


