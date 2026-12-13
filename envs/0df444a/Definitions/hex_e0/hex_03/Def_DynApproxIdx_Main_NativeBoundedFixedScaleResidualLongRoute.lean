-- Prove2me | Definitions.hex_e0.hex_03.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualLongRoute
-- name    : DynApproxIdx_Main_NativeBoundedFixedScaleResidualLongRoute
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:39:22.859663+00:00
-- url     : https://prove2.me/theorems/e003698d-8467-5ef1-abc2-bd301ffc9391
-- title:
--   Locate the long streaming branch inside the residual handler
-- statement:
--   The installed bounded residual handler's fallback code contains the streaming long-route body at its exact PC, after accounting for the query-answer suffix appended to the RAM program.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM simulation; residual fallback branch wiring.

import Definitions.hex_d7.hex_61.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualHandler
import Definitions.hex_60.hex_24.Def_DynApproxIdx_Main_NativeBoundedFallbackLongRouteAt

namespace DynApproxIdx.Main.NativeBoundedFixedScaleResidualLongRoute
open DynBrooks RangeTree.RAM
open NativeBoundedFixedScaleResidualHandler (Code)
open NativeBoundedFallbackLongRouteCode (longPc)

def Spec : Prop :=
  ∀ (R : Program) (hard rejected commit next frame : ℕ),
    Code R hard rejected commit next frame →
      At R (longPc frame rejected)
        (NativeBoundedFallbackQueryInput.longRoute.emit.code (longPc frame rejected))
end DynApproxIdx.Main.NativeBoundedFixedScaleResidualLongRoute


