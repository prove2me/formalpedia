-- Prove2me | Definitions.hex_ca.hex_c7.Def_AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
-- name    : AdaptiveRefresh_Main_Reduction_SchedulerIndexedReconciliation
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T23:54:57.925136+00:00
-- url     : https://prove2.me/theorems/cac71567-51ff-5993-9a68-b43e788ac6c1
-- title:
--   Indexed row lookup and child-output reconciliation
-- statement:
--   The reconciliation code reads the changed child row indices from the write log, looks up each row and routes it to its packed output position.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_08.hex_03.Def_AdaptiveRefresh_Main_Reduction_SchedulerLedgerOutput
import Definitions.hex_a0.hex_8f.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildInputs
import Definitions.hex_5e.hex_f8.Def_AdaptiveRefresh_Main_Reduction_SchedulerChildMetadata
import Definitions.hex_a6.hex_16.Def_AdaptiveRefresh_Main_Reduction_SchedulerStoreLog

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.Reduction

private def relocateKernel (base : ℕ) (code : List ArithmeticInstruction) :=
  code.map (relocateBranch base)

/-- Return the physical child output length in register 36. -/
def schedulerChildHeightCode (base : ℕ) : List ArithmeticInstruction :=
  [.natConst 0 1,.natAdd 0 56 0] ++ relocateKernel (base+2) contextAddressCode ++ [.natLoad 36 4]

private def readIndexedRow (base : ℕ) : List ArithmeticInstruction :=
  let setup : List ArithmeticInstruction := [.natConst 8 1,.natAdd 0 34 34,.natAdd 0 0 8,.natAdd 0 56 0]
  let real := setup ++ relocateKernel (base+setup.length) contextAddressCode ++ [.natConst 8 0,.natAdd 11 4 8]
  let start := real ++
    [.natConst 8 1,.natAdd 0 34 34,.natAdd 0 0 34,.natAdd 0 0 8,.natAdd 0 0 0,
     .natAdd 0 0 8,.natAdd 0 56 0]
  start ++ relocateKernel (base+start.length) contextAddressCode ++
    [.natConst 8 0,.natAdd 10 4 8,.natAdd 12 61 8] ++ readContextRowCode

/-- Replace the contribution of a single child output index. An index
can occur repeatedly in the log, with the same result each time. -/
private def reconcileRowInit : List ArithmeticInstruction := [.natConst 8 1,.natAdd 0 34 8]

private def reconcileRowSelect : List ArithmeticInstruction := [.natConst 8 0,.natAdd 44 4 8,.natLoad 46 44]

private def reconcileRowPointer (base : ℕ) : List ArithmeticInstruction :=
  reconcileRowInit ++ relocateKernel (base+reconcileRowInit.length) ledgerRowPointerCode ++ reconcileRowSelect

def reconcileIndexedRowCode (base next : ℕ) : List ArithmeticInstruction :=
  let pointer := reconcileRowPointer base
  let test := base+pointer.length
  let erase := eraseLedgerOutputCode (test+1)
  let advance := test+1+erase.length
  let fetch := readIndexedRow (advance+2) ++ projectCachedRowCode
  let contract := advance+2+fetch.length
  let append := appendLedgerOutputCode (contract+2)
  pointer ++ [.natBranch 46 8 advance (test+1)] ++ erase ++
    [.natConst 8 1,.natBranch 36 34 next (advance+2)] ++ fetch ++
    [.natBranch 14 15 (contract+1) (contract+2),.natBranch 15 14 next (contract+2)] ++
    append ++ [.jump next]

private def readReconcileHead (base : ℕ) : List ArithmeticInstruction :=
  [.natConst 0 0] ++ relocateKernel (base+1) ledgerRowPointerCode ++
    [.natConst 8 0,.natAdd 45 4 8]

/-- Visit the indices in the height difference once, then replay each
memory store that can affect an output row. Other child stores are
skipped before attempting to decode their addresses. -/
def schedulerReconcileCode (base dispatch : ℕ) : List ArithmeticInstruction :=
  let setup := schedulerChildHeightCode base ++ readReconcileHead (base+12)
  let start := base+setup.length
  let boundary := start+9
  let raw := boundary+3
  let decode := raw+11
  let checkBank := decode+14
  let natQuotient := checkBank+9
  let realRow := natQuotient+17
  let row := realRow+3
  let update := reconcileIndexedRowCode row (row+(reconcileIndexedRowCode 0 0).length)
  let again := row+update.length
  let done := again+5
  setup ++
    [.natConst 8 0,.natConst 51 0,.natAdd 35 38 8,.natBranch 36 37 (start+4) (start+7),
     .natAdd 52 36 8,.natAdd 39 37 8,.jump boundary,.natAdd 52 37 8,.natAdd 39 36 8] ++
    [.natBranch 39 52 raw (boundary+1),.natAdd 34 52 8,.jump row] ++
    [.natBranch 40 35 done (raw+1),.natLoad 31 35,.natAdd 35 35 41,.natAdd 0 39 39,
     .natAdd 0 0 39,.natAdd 0 0 0,.natBranch 31 0 (raw+7) raw,
     .natConst 9 1,.natConst 0 4,.natAdd 32 2 0,.natConst 33 0] ++
    relocateKernel decode (schedulerQuotientCode false) ++
    [.natAdd 0 33 33,.natBranch 31 0 (checkBank+2) realRow,
     .natBranch 33 8 raw (checkBank+3),.natConst 9 1,.natSub 31 33 9,.natConst 0 4,
     .natAdd 32 2 0,.natConst 33 0,.jump natQuotient] ++
    relocateKernel natQuotient (schedulerQuotientCode true) ++
    [.natConst 51 1,.natAdd 34 33 8,.natBranch 39 34 raw row] ++
    [.natConst 51 1,.natAdd 34 33 8,.natBranch 39 34 raw row] ++
    update ++
    [.natConst 8 0,.natBranch 51 8 (again+2) raw,.natConst 9 1,.natAdd 52 52 9,.jump boundary,
     .natConst 8 0,.natAdd 12 61 8,.natConst 1 1,.jump dispatch]

/-- The log parser discards words beyond the largest address that can
name a row in either output. The quotient branches then discard
decoded rows beyond that height. -/
def reconcileLogRow (height : ℕ) (word : ℕ) : Option ℕ :=
  if word ≤ 6*height then
    let half := word/2
    if word ≤ 2*half then
      if half = 0 then none else
        let index := (half-1)/3
        if index < height then some index else none
    else if half < height then some half else none
  else none

end AdaptiveRefresh.Main.Reduction


