-- Prove2me | Definitions.hex_5c.hex_0c.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualDispatch
-- name    : DynApproxIdx_Main_NativeBoundedFixedScaleResidualDispatch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T20:13:50.835946+00:00
-- url     : https://prove2.me/theorems/5c0c0377-9ed0-5975-9d69-3ae50246a168
-- title:
--   Install the bounded query dispatcher in the fixed-scale residual handler
-- statement:
--   Install a bounded fallback query dispatcher after the rejected-operation gate in the fixed-scale machine. The gate sends the handler to the bounded dispatcher, whose two routes each jump to the standard counter commit block; the emitted update handlers and next-operation decoder retain their established addresses.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale dispatch and bounded query fallback.

import Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeBoundedFixedScaleResidualDispatch
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc commitPc)
open NativeRejectedHardQuery (flagCell)

structure Code (R : Program) (hard rejected commit next frame : ℕ) : Prop where
  gate : At R hard (NativeFallbackGate.code flagCell hard rejected)
  fallback : At R rejected (NativeBoundedFallbackDispatchCode.code frame rejected commit)
  commit : At R commit (NativeCommitFixedScaleOperation.code commit next)
  next : R[next]?=some (.read 0)

def rejected (hard : ℕ) (fast : ℕ→Program) :=
  NativeFallbackGate.accepted flagCell hard+(fast (NativeFallbackGate.accepted flagCell hard)).length

def handler (frame hard ret : ℕ) (fast : ℕ→Program) : Program :=
  let accepted:=NativeFallbackGate.accepted flagCell hard
  let fallback:=rejected hard fast
  NativeFallbackGate.code flagCell hard fallback++fast accepted++
    NativeBoundedFallbackDispatchCode.code frame fallback ret

def program (b power frame : ℕ) (updates fast : ℕ→Program) : Program :=
  let next:=startPc b power
  FixedScaleDispatch.machine b power updates
    (fun hard=>handler frame hard (commitPc next) fast)

def Spec : Prop :=
  ∀ (b power frame : ℕ) (updates fast : ℕ→Program),
    let next:=startPc b power
    let update:=endPc next
    let hard:=update+(updates update).length
    Code (program b power frame updates fast) hard (rejected hard fast) (commitPc next) next frame
end DynApproxIdx.Main.NativeBoundedFixedScaleResidualDispatch


