-- Prove2me | Definitions.hex_00.hex_d5.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedLayout
-- name    : DynApproxIdx_Main_NativeGoodHandlerCoreBoundedLayout
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T21:27:38.493815+00:00
-- url     : https://prove2.me/theorems/00d53013-a090-5e58-8e0d-cc5dfebed627
-- title:
--   Layout of the machine with bounded query fallback
-- statement:
--   The concrete machine named by the bounded good-handler contract has the bounded fallback dispatcher installed at the hard-query slot, with both route bodies, the common commit block, and the next-operation decoder at the proved locations.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Concrete machine assembly for the fixed-scale dynamic index with oversized-pattern streaming.

import Definitions.hex_b5.hex_1e.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBounded
import Definitions.hex_5c.hex_0c.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualDispatch

namespace DynApproxIdx.Main.NativeGoodHandlerCoreBoundedLayout
open DynBrooks
open FixedScaleDispatch (startPc endPc commitPc)
open NativeBoundedFixedScaleResidualDispatch (Code rejected)
open NativeGoodHandlerCoreBounded (machineOf hardPc)

/-- The good-handler target's concrete machine has the bounded fallback route at its hard-query
slot, both assembled route bodies in place, the common commit block, and the next-operation read. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program),
    let next:=startPc levels power
    let update:=endPc next
    let updates : ℕ→Program := fun _ =>
      NativeBoundedInstallUpdateHandlers.updates (commitPc next) goodEdit update
    let hard:=update+(updates update).length
    Code (machineOf levels power goodEdit goodQuery) hard (rejected hard goodQuery)
      (commitPc next) next NativeFallbackEditFrame.base
end DynApproxIdx.Main.NativeGoodHandlerCoreBoundedLayout


