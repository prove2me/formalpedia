-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_parse_image_memory_frame
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-12T15:17:45.423784+00:00
-- url     : https://prove2.me/submissions/c1790032-c1ff-406c-9ddb-1263ce6a0148

import Definitions.hex_40.hex_0a.Def_DynApproxIdx_Main_NativeGoodParseImageMemoryFrame
import Theorems.hex_b7.hex_fa.Thm_DynApproxIdx_Main_native_parse_levels_frame

open DynApproxIdx.Main
open NativeGoodParseImageMemoryFrame NativeParseLevelsNoLetter NativeParseLevelsFrame
open NativeParseLevels NativeMeasuredSplice DirectoryParseRepair MeasuredSpliceCompanion
open NativeNumericFormation (Pass)
open FixedScaleController (PassRow)
open RangeTree.RAM

theorem solution : NativeGoodParseImageMemoryFrame.Spec := by
  intro ops arenas D H top U rows xs dones decs names s d image high low comp
  rcases image with ⟨sound, noLetter⟩
  have parse := native_parse_levels_frame ops arenas D H top U rows xs dones decs names
    s d sound.1 high low comp
  exact ⟨⟨parse, sound.2⟩, noLetter⟩
