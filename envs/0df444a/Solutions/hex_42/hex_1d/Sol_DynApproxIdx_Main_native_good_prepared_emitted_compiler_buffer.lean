-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_emitted_compiler_buffer
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-14T01:57:05.772286+00:00
-- url     : https://prove2.me/submissions/ab1d5893-6188-40b1-a598-ca5713d10eb2

import Definitions.hex_22.hex_92.Def_DynApproxIdx_Main_NativeGoodPreparedEmittedCompilerBuffer
import Theorems.hex_33.hex_e8.Thm_DynApproxIdx_Main_native_good_emitted_compiler_buffer_preserved
import Theorems.hex_17.hex_ef.Thm_DynApproxIdx_Main_native_good_prepared_new_source_floor

open DynApproxIdx.Main
open NativeGoodPreparedEmittedCompilerBuffer NativeGoodEmittedCompilerBufferPreserved
open NativeGoodPreparedNewSourceFloor NativeExecuteEditLayer NativeReplacementTree
open TemporarySideJournal DirectoryParseRepair FixedScaleController
open NativeMeasuredSplice MeasuredSpliceCompanion DualPatchFringes RangeTree.RAM

theorem solution : NativeGoodPreparedEmittedCompilerBuffer.Spec := by
  intro bits mode a D j H top words U fallbackU lower row x old done p so sn wo wn root L' L'' u s d b
    henough hlimit hjobs htop hgap hrow hscale hU hlower hsrc hout hem
  have hfloor := native_good_prepared_new_source_floor U fallbackU top words lower
    hscale hU hlower htop
  have hq : scratch U ≤ b.newSrc := by rw [hsrc]; omega
  exact native_good_emitted_compiler_buffer_preserved mode a D j H top words U row x old done
    p so sn wo wn root L' L'' u s d
    henough hlimit hjobs htop hgap hrow hq hout hem
