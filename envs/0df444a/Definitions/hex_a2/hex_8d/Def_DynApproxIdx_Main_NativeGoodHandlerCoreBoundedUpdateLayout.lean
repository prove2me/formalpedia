-- Prove2me | Definitions.hex_a2.hex_8d.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedUpdateLayout
-- name    : DynApproxIdx_Main_NativeGoodHandlerCoreBoundedUpdateLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T21:38:26.556473+00:00
-- url     : https://prove2.me/theorems/a28d1715-b714-5ca8-9368-44db39c4a303
-- title:
--   Update block location in the bounded handler machine
-- statement:
--   The bounded handler machine contains the exact rejected/accepted update dispatcher block at its declared update PC. This isolates edit execution from the query-handler suffix and lets the fallback edit executor use the same physical update code.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Concrete operation dispatch in the fixed-scale dynamic text index.

import Definitions.hex_b5.hex_1e.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBounded

namespace DynApproxIdx.Main.NativeGoodHandlerCoreBoundedUpdateLayout
open DynBrooks
open RangeTree.RAM
open NativeBoundedInstallUpdateHandlers (updates)
open FixedScaleDispatch (startPc endPc commitPc)
open NativeGoodHandlerCoreBounded (machineOf)

/-- The update dispatcher used by the bounded handler target occurs at the advertised update PC,
independently of the query-handler suffix. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program),
    let next:=startPc levels power
    let entry:=endPc next
    let updates:=NativeBoundedInstallUpdateHandlers.updates (commitPc next) goodEdit entry
    At (machineOf levels power goodEdit goodQuery) entry updates
end DynApproxIdx.Main.NativeGoodHandlerCoreBoundedUpdateLayout


