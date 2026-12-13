-- Prove2me | Definitions.hex_8a.hex_32.Def_DynApproxIdx_Main_NativeOriginReadyAfterOldOfReadyAfterOld
-- name    : DynApproxIdx_Main_NativeOriginReadyAfterOldOfReadyAfterOld
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T05:25:50.959526+00:00
-- url     : https://prove2.me/theorems/8a322cd4-9ee1-506c-b4d1-b5b7bd4e37f0
-- title:
--   Ordinary readiness supplies the origin-aware post-publication callback
-- statement:
--   If the new patch window is ready after every old-window publication and memory frame, the stronger callback that additionally supplies an old-dictionary provenance fact follows immediately. The provenance fact is unused in the conclusion, which is exactly the same readiness, capacity, and separation guarantee.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. The origin-aware paired patch execution interface for the dynamic approximate text index.

import Definitions.hex_0e.hex_5a.Def_DynApproxIdx_Main_NativeExecutePatchPairOrigin

namespace DynApproxIdx.Main.NativeOriginReadyAfterOldOfReadyAfterOld
open DynBrooks OrderedNameTable NativeExecutePatchPair NativeExecutePatchPairOrigin

/-- The origin-aware readiness callback asks for the ordinary old-publication conclusion,
plus a provenance premise. Ordinary `ReadyAfterOld` already gives that conclusion for every
old publication and frame, so it also discharges the strengthened callback. -/
def Spec : Prop :=
  ∀ {bits : ℕ} (σ B top root : ℕ) (e : Edges) (x y : WindowData)
    (w : ℕ → ℕ) (side : ℕ → Bool) (t : Table) (L : List ParseSymbol)
    (before : Config bits),
    NativeExecutePatchPair.ReadyAfterOld σ B top e x y w side t L before →
    NativeExecutePatchPairOrigin.ReadyAfterOld σ B top root e x y w side t L before

end DynApproxIdx.Main.NativeOriginReadyAfterOldOfReadyAfterOld


