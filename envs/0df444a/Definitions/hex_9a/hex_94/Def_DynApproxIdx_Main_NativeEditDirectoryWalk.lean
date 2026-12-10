-- Prove2me | Definitions.hex_9a.hex_94.Def_DynApproxIdx_Main_NativeEditDirectoryWalk
-- name    : DynApproxIdx_Main_NativeEditDirectoryWalk
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:34:02.749045+00:00
-- url     : https://prove2.me/theorems/9a9427da-67e6-5e57-be59-1e60032d3c93
-- title:
--   Branch addresses of the fixed-scale edit loop
-- statement:
--   The physical program has a common directory selector, one run branch, one half branch and two back jumps. Both back jumps point to the original selector. The half program is independent of the selected finite partition.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_a1.hex_75.Def_DynApproxIdx_Main_NativeSelectEditPass

namespace DynApproxIdx.Main.NativeEditDirectoryWalk
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeExecuteEditLayer

def runsAt (pc : ℕ) := NativeSelectEditPass.endAt pc
def runsEnd (pc : ℕ) := NativeExecuteEditLayer.endAt (runsAt pc) .runs
def halfAt (pc : ℕ) := runsEnd pc+1
def halfEnd (pc : ℕ) := NativeExecuteEditLayer.endAt (halfAt pc) (.half ∅)
def exitAt (pc : ℕ) := halfEnd pc+1

def code (pc : ℕ) : Program := NativeSelectEditPass.code pc (halfAt pc) (runsAt pc) (exitAt pc) ++
  (NativeExecuteEditLayer.code (runsAt pc) .runs ++ ([(Instr.jmp pc)] ++
    (NativeExecuteEditLayer.code (halfAt pc) (.half ∅) ++ [Instr.jmp pc])))

def Layout := ∀ (pc : ℕ) (P : Program),At P pc (code pc) →
  At P pc (NativeSelectEditPass.code pc (halfAt pc) (runsAt pc) (exitAt pc)) ∧
  At P (runsAt pc) (NativeExecuteEditLayer.code (runsAt pc) .runs) ∧ P[runsEnd pc]?=some (.jmp pc) ∧
  (∀S,At P (halfAt pc) (NativeExecuteEditLayer.code (halfAt pc) (.half S))) ∧
  (∀S,P[NativeExecuteEditLayer.endAt (halfAt pc) (.half S)]?=some (.jmp pc)) ∧ pc+(code pc).length=exitAt pc
end DynApproxIdx.Main.NativeEditDirectoryWalk


