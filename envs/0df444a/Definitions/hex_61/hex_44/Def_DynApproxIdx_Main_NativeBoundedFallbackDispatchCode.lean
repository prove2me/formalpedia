-- Prove2me | Definitions.hex_61.hex_44.Def_DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
-- name    : DynApproxIdx_Main_NativeBoundedFallbackDispatchCode
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-13T19:48:06.266997+00:00
-- url     : https://prove2.me/theorems/6144a332-92ae-51d6-9b44-20ba768cd371
-- title:
--   Place bounded and streaming fallback routes in one dispatcher
-- statement:
--   The fallback query dispatcher first classifies the pattern length, then uses a bounded unsigned branch to select a streaming drain for oversized patterns or the bounded RAM query for short patterns. The generated program places each route at its exact machine-code offset and joins both routes at the supplied commit address.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Query input and bounded-space handling for the fixed-scale index.

import Definitions.hex_43.hex_fd.Def_DynApproxIdx_Main_NativeStreamingLongFallbackPhysicalFlag
import Definitions.hex_5a.hex_9f.Def_DynApproxIdx_Main_NativeBoundedFallbackQueryRAM
import Definitions.hex_8c.hex_ff.Def_DynApproxIdx_Main_NativeBranchBoundedUnsigned

namespace DynApproxIdx.Main.NativeBoundedFallbackDispatchCode
open DynBrooks RangeTree.RAM

def longCommand := NativeStreamingLongFallbackPhysicalFlag.program
def shortCommand (frame : ℕ) := NativeBoundedFallbackQueryRAM.program frame
def branchPc (pc : ℕ) := pc+NativeQueryPatternCutoff.program.emit.size
def longPc (pc : ℕ) := branchPc pc+(NativeBranchBoundedUnsigned.code 8 7 0 0 0).length
def shortPc (frame pc : ℕ) := longPc pc+longCommand.emit.size+1
def longOffset := NativeQueryPatternCutoff.program.emit.size+
  (NativeBranchBoundedUnsigned.code 8 7 0 0 0).length
def shortOffset := longOffset+longCommand.emit.size+1

def code (frame pc commit : ℕ) : Program :=
  NativeQueryPatternCutoff.program.emit.code pc ++
  NativeBranchBoundedUnsigned.code 8 7 0 (longPc pc) (shortPc frame pc) ++
  longCommand.emit.code (longPc pc) ++ [.jmp commit] ++
  (shortCommand frame).emit.code (shortPc frame pc) ++ [.jmp commit]

def Spec : Prop :=
  ∀ (frame pc commit : ℕ),
    At (code frame pc commit) (NativeQueryPatternCutoff.program.emit.size)
      (NativeBranchBoundedUnsigned.code 8 7 0 (longPc pc) (shortPc frame pc)) ∧
    At (code frame pc commit) longOffset (longCommand.emit.code (longPc pc)) ∧
    At (code frame pc commit) shortOffset ((shortCommand frame).emit.code (shortPc frame pc))
end DynApproxIdx.Main.NativeBoundedFallbackDispatchCode


