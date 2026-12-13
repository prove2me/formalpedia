-- Prove2me | Definitions.hex_d7.hex_61.Def_DynApproxIdx_Main_NativeBoundedFixedScaleResidualHandler
-- name    : DynApproxIdx_Main_NativeBoundedFixedScaleResidualHandler
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T18:28:23.790265+00:00
-- url     : https://prove2.me/theorems/d761b9a5-2a89-5ce1-b98b-4d26bd9ed3dd
-- title:
--   Residual-handler code layout with bounded streaming fallback queries
-- statement:
--   The fixed-scale residual handler can place the bounded fallback query program at its rejected-query branch and preserve the dispatcher, edit handlers, operation commit, and next-operation entry layout.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Theorem 1.1 word-RAM construction; bounded fallback query implementation.

import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM
import Definitions.hex_3b.hex_a5.Def_DynApproxIdx_Main_NativeRejectedHardQuery

namespace DynApproxIdx.Main.NativeBoundedFixedScaleResidualHandler
open DynBrooks RangeTree.RAM
open FixedScaleDispatch (startPc endPc commitPc)
open NativeRejectedHardQuery (flagCell)

structure Code (R : Program) (hard rejected commit next frame : ℕ) : Prop where
  gate : At R hard (NativeFallbackGate.code flagCell hard rejected)
  fallback : At R rejected ((NativeBoundedFallbackQueryRAM.program frame).emit.code rejected)
  return_ : R[rejected+(NativeBoundedFallbackQueryRAM.program frame).emit.size]?=some (.jmp commit)
  commit : At R commit (NativeCommitFixedScaleOperation.code commit next)
  next : R[next]?=some (.read 0)

def rejected (hard : ℕ) (fast : ℕ→Program) :=
  NativeFallbackGate.accepted flagCell hard+(fast (NativeFallbackGate.accepted flagCell hard)).length

def handler (frame hard ret : ℕ) (fast : ℕ→Program) : Program :=
  let accepted:=NativeFallbackGate.accepted flagCell hard
  let fallback:=rejected hard fast
  NativeFallbackGate.code flagCell hard fallback++fast accepted++
    (NativeBoundedFallbackQueryRAM.program frame).emit.code fallback++[.jmp ret]

def program (b power frame : ℕ) (updates fast : ℕ→Program) : Program :=
  let next:=startPc b power
  FixedScaleDispatch.machine b power updates (fun hard=>handler frame hard (commitPc next) fast)

def Spec : Prop :=
  ∀ (b power frame : ℕ) (updates fast : ℕ→Program),
    let next:=startPc b power
    let update:=endPc next
    let hard:=update+(updates update).length
    Code (program b power frame updates fast) hard (rejected hard fast) (commitPc next) next frame
end DynApproxIdx.Main.NativeBoundedFixedScaleResidualHandler


