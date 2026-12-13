-- Prove2me | Definitions.hex_60.hex_24.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteAt
-- name    : DynApproxIdx_Main_NativeBoundedFallbackLongRouteAt
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:35:56.90314+00:00
-- url     : https://prove2.me/theorems/60245bea-46ea-5f28-aeba-d01cb48e859a
-- title:
--   Transfer the long-route code location into an assembled program
-- statement:
--   If an assembled program contains the full bounded fallback query-input code at its entry, then it contains the streaming long-route code at the corresponding absolute program counter.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; physical fallback query dispatch.

import Definitions.hex_0d.hex_04.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteCode

namespace DynApproxIdx.Main.NativeBoundedFallbackLongRouteAt
open DynBrooks RangeTree.RAM
open NativeBoundedFallbackQueryInput
open NativeBoundedFallbackLongRouteCode (longOffset longPc)

def Spec : Prop :=
  ∀ (frame pc : ℕ) (R : Program),
    At R pc ((NativeBoundedFallbackQueryInput.program frame).emit.code pc) →
      At R (longPc frame pc)
        (NativeBoundedFallbackQueryInput.longRoute.emit.code (longPc frame pc))
end DynApproxIdx.Main.NativeBoundedFallbackLongRouteAt


