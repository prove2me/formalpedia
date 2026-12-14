-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_emitted_compiler_buffer_preserved
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T01:47:38.414776+00:00
-- url     : https://prove2.me/submissions/7d374c11-eb27-4408-b118-52b29bc8b571

import Definitions.hex_5a.hex_e4.Def_DynApproxIdx_Main_NativeGoodEmittedCompilerBufferPreserved
import Theorems.hex_54.hex_ea.Thm_DynApproxIdx_Main_native_good_compiler_buffer_preserved
import Theorems.hex_96.hex_c3.Thm_DynApproxIdx_Main_native_good_emitted_compiler_buffer

open DynApproxIdx.Main
open NativeGoodEmittedCompilerBufferPreserved NativeGoodCompilerBufferPreserved
open NativeGoodEmittedCompilerBuffer NativeExecuteEditLayer NativeReplacementTree
open TemporarySideJournal DirectoryParseRepair FixedScaleController
open NativeMeasuredSplice MeasuredSpliceCompanion DualPatchFringes RangeTree.RAM

theorem solution : NativeGoodEmittedCompilerBufferPreserved.Spec := by
  intro bits mode a D j H top words U row x old done p so sn wo wn root L' L'' u s d b
    henough hlimit hjobs htop hgap hrow hq hout hem
  have hwords : NativeNumericFormation.wordsAt (TemporarySideJournal.observe s).mem b.newSrc
      (NativeReplacementTree.buffer p.current.widths
        (NativeReplacementTree.namedRows b.newTable b.newRows)) := by
    exact native_good_emitted_compiler_buffer p so sn wo wn root L' L'' u s hem
  exact native_good_compiler_buffer_preserved mode a D j H top words U b.newSrc row x old done
    (TemporarySideJournal.observe s) (TemporarySideJournal.observe d) p.current.widths
    (NativeReplacementTree.namedRows b.newTable b.newRows)
    henough hlimit hjobs htop hgap hrow hq hout hwords
