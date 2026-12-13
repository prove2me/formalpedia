-- Prove2me | Definitions.hex_e7.hex_4c.Def_DynApproxIdx_Main_NativeBoundedInstallUpdateHandlers
-- name    : DynApproxIdx_Main_NativeBoundedInstallUpdateHandlers
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:30:48.896188+00:00
-- url     : https://prove2.me/theorems/e74cb579-f34a-5d51-acc2-1d611281c929
-- title:
--   Install fixed-scale update and residual handlers with bounded query fallback
-- statement:
--   The fixed-scale program with bounded streaming fallback queries has the expected rejected-edit gate at its update entry and the commit-and-return code at that entry.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM construction; bounded fallback query implementation.

import Definitions.hex_d7.hex_61.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualHandler
import Definitions.hex_9c.hex_1a.Def_DynApproxIdx_Main_NativeCommitRejectedEdit

namespace DynApproxIdx.Main.NativeBoundedInstallUpdateHandlers
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc commitPc)
open NativeRejectedHardQuery (flagCell)
open NativeFallbackEditFrame (base)

def goodEntry (entry : ℕ) := NativeFallbackGate.accepted flagCell entry
def rejectedEntry (entry : ℕ) (good : ℕ→Program) := goodEntry entry+(good (goodEntry entry)).length
def updates (ret : ℕ) (good : ℕ→Program) (entry : ℕ) : Program :=
  let accepted:=goodEntry entry
  let rejected:=rejectedEntry entry good
  NativeFallbackGate.code flagCell entry rejected++good accepted++NativeCommitRejectedEdit.code rejected ret

def program (prob arena : ℕ) (goodEdit goodQuery : ℕ→Program) :=
  NativeBoundedFixedScaleResidualHandler.program prob arena base
    (updates (commitPc (startPc prob arena)) goodEdit) goodQuery

def Spec : Prop :=
  ∀ (prob arena : ℕ) (goodEdit goodQuery : ℕ→Program),
    let P:=program prob arena goodEdit goodQuery
    let entry:=endPc (startPc prob arena)
    let rejected:=rejectedEntry entry goodEdit
    At P entry (NativeFallbackGate.code flagCell entry rejected) ∧
      NativeCommitRejectedEdit.Code P rejected (commitPc (startPc prob arena)) (startPc prob arena)
end DynApproxIdx.Main.NativeBoundedInstallUpdateHandlers


