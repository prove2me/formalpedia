-- Prove2me | Definitions.hex_99.hex_ff.Def_DynApproxIdx_Main_NativeFixedScaleResidualHandler
-- name    : DynApproxIdx_Main_NativeFixedScaleResidualHandler
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T22:55:59.305287+00:00
-- url     : https://prove2.me/theorems/99ff70e9-0124-51d0-a20b-eeedf6c3c577
-- title:
--   Install both residual query branches in the fixed-scale RAM
-- statement:
--   The program places the accepted and rejected handlers at the actual entry addresses selected by the stored flag and uses the ordinary shared commit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM.

import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeFixedScaleResidualHandler
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc commitPc)
open NativeRejectedHardQuery (flagCell Code)

def rejected (hard : ℕ) (fast : ℕ→Program) :=
  NativeFallbackGate.accepted flagCell hard+(fast (NativeFallbackGate.accepted flagCell hard)).length

def handler (frame hard ret : ℕ) (fast : ℕ→Program) : Program :=
  let accepted:=NativeFallbackGate.accepted flagCell hard
  let fallback:=rejected hard fast
  NativeFallbackGate.code flagCell hard fallback++fast accepted++
    (NativeFallbackQueryHandler.program frame).emit.code fallback++[.jmp ret]

def program (b power frame : ℕ) (updates fast : ℕ→Program) : Program :=
  let next:=startPc b power
  FixedScaleDispatch.machine b power updates (fun hard=>handler frame hard (commitPc next) fast)

def Spec : Prop :=
  ∀ (b power frame : ℕ) (updates fast : ℕ→Program),
    let next:=startPc b power
    let update:=endPc next
    let hard:=update+(updates update).length
    Code (program b power frame updates fast) hard (rejected hard fast) (commitPc next) next frame
end DynApproxIdx.Main.NativeFixedScaleResidualHandler


