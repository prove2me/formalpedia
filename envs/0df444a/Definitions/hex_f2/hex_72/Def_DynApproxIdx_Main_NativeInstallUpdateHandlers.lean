-- Prove2me | Definitions.hex_f2.hex_72.Def_DynApproxIdx_Main_NativeInstallUpdateHandlers
-- name    : DynApproxIdx_Main_NativeInstallUpdateHandlers
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T23:02:16.743876+00:00
-- url     : https://prove2.me/theorems/f2721c60-c891-554a-86c7-880ff245c769
-- title:
--   Install accepted and rejected update paths in the fixed-scale machine
-- statement:
--   The physical update entry tests the same sticky flag as residual queries. It jumps to the real compiled raw edit in rejected mode and shares the normal operation commit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_9c.hex_1a.Def_DynApproxIdx_Main_NativeCommitRejectedEdit
import Definitions.hex_99.hex_ff.Def_DynApproxIdx_Main_NativeFixedScaleResidualHandler

namespace DynApproxIdx.Main.NativeInstallUpdateHandlers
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
  NativeFixedScaleResidualHandler.program prob arena base (updates (commitPc (startPc prob arena)) goodEdit) goodQuery

def Spec : Prop :=
  ∀ (prob arena : ℕ) (goodEdit goodQuery : ℕ→Program),
    let P:=program prob arena goodEdit goodQuery
    let next:=startPc prob arena
    let ret:=commitPc next
    let entry:=endPc next
    let rejected:=rejectedEntry entry goodEdit
    At P entry (NativeFallbackGate.code flagCell entry rejected) ∧ NativeCommitRejectedEdit.Code P rejected ret next
end DynApproxIdx.Main.NativeInstallUpdateHandlers


