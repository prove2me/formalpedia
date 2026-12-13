-- Prove2me | Definitions.hex_25.hex_1e.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedEditCode
-- name    : DynApproxIdx_Main_NativeGoodHandlerCoreBoundedEditCode
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T21:48:56.614908+00:00
-- url     : https://prove2.me/theorems/251e3b85-e250-5940-a179-4caab554a136
-- title:
--   Rejected edit code in the bounded fixed-scale handler
-- statement:
--   The bounded fixed-scale handler machine contains the rejected-operation gate, rejected edit runner, return jump, shared commit, and next input read at their advertised program locations.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf.

import Definitions.hex_a2.hex_8d.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedUpdateLayout
import Definitions.hex_00.hex_d5.Def_DynApproxIdx_Main_NativeGoodHandlerCoreBoundedLayout
import Definitions.hex_9c.hex_1a.Def_DynApproxIdx_Main_NativeCommitRejectedEdit

namespace DynApproxIdx.Main.NativeGoodHandlerCoreBoundedEditCode
open DynBrooks
open RangeTree.RAM
open FixedScaleDispatch (startPc endPc commitPc)
open NativeGoodHandlerCoreBounded (machineOf)
open NativeBoundedInstallUpdateHandlers (updates goodEntry rejectedEntry)

/-- The actual bounded-handler machine contains the same rejected-edit executor and shared commit
used by the fallback edit ledger. -/
def Spec : Prop :=
  ∀ (levels power : ℕ) (goodEdit goodQuery : ℕ→Program),
    let next:=startPc levels power
    let entry:=endPc next
    let ret:=commitPc next
    let rejected:=rejectedEntry entry goodEdit
    let R:=machineOf levels power goodEdit goodQuery
    At R entry (NativeFallbackGate.code NativeRejectedHardQuery.flagCell entry rejected) ∧
      NativeCommitRejectedEdit.Code R rejected ret next
end DynApproxIdx.Main.NativeGoodHandlerCoreBoundedEditCode


