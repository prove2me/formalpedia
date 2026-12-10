-- Prove2me | Definitions.hex_92.hex_f9.Def_DynApproxIdx_Main_NativeMixedFringeDirectory
-- name    : DynApproxIdx_Main_NativeMixedFringeDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:14:55.020544+00:00
-- url     : https://prove2.me/theorems/92f9f8a3-377a-5fa5-b006-ede9f80ae3c6
-- title:
--   Addresses of the mixed substring directory program
-- statement:
--   Each label selects its actual instruction segment. The run branch skips the sampled half branch, both branches meet at the common advance instruction, and the guard can exit immediately after the back edge.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native mixed substring pass controller.

import Definitions.hex_64.hex_a1.Def_DynApproxIdx_Main_NativeFringePhaseControl
import Definitions.hex_e9.hex_7d.Def_DynApproxIdx_Main_NativeWordFringePhaseSelect
import Definitions.hex_0c.hex_bf.Def_DynApproxIdx_Main_NativeWordRunFringeLayer

namespace DynApproxIdx.Main.NativeMixedFringeDirectory
open DynBrooks RangeTree.RAM TemporarySideJournal

def selectAt (pc : ℕ) := pc+NativeFringePhaseControl.loadEnd.emit.size+3
def runAt (pc : ℕ) := selectAt pc+NativeWordFringePhaseSelect.setupCmd.emit.size+3
def runEnd (pc : ℕ) := runAt pc+NativeRunJournaledLayer.program.emit.size
def halfAt (pc : ℕ) := runEnd pc+1
def advanceAt (pc : ℕ) := NativeRunSampledLayer.endAt (halfAt pc)
def exitAt (pc : ℕ) := advanceAt pc+NativeFringePhaseControl.advanceCursor.emit.size+1

def code (pc : ℕ) : Program :=
  NativeFringePhaseControl.guard pc (selectAt pc) (exitAt pc) ++
    (NativeWordFringePhaseSelect.code (selectAt pc) (halfAt pc) (runAt pc) ++
      (NativeRunJournaledLayer.program.emit.code (runAt pc) ++
        ([(Instr.jmp (advanceAt pc))] ++
          (NativeRunSampledLayer.code (halfAt pc) ++ NativeFringePhaseControl.advance (advanceAt pc) pc))))

def Layout := ∀ (pc : ℕ) (P : Program),At P pc (code pc) →
  At P pc (NativeFringePhaseControl.guard pc (selectAt pc) (exitAt pc)) ∧
  At P (selectAt pc) (NativeWordFringePhaseSelect.code (selectAt pc) (halfAt pc) (runAt pc)) ∧
  At P (runAt pc) (NativeRunJournaledLayer.program.emit.code (runAt pc)) ∧
  P[runEnd pc]?=some (.jmp (advanceAt pc)) ∧
  At P (halfAt pc) (NativeRunSampledLayer.code (halfAt pc)) ∧
  At P (advanceAt pc) (NativeFringePhaseControl.advance (advanceAt pc) pc) ∧
  pc+(code pc).length=exitAt pc
end DynApproxIdx.Main.NativeMixedFringeDirectory


