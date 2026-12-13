-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_parse_and_dictionary_buffer_image
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T07:53:01.518815+00:00
-- url     : https://prove2.me/submissions/cfba7817-807a-4f71-85ab-a3d648644426

import Definitions.hex_a3.hex_7f.Def_DynApproxIdx_Main_NativeGoodPreparedParseAndDictionaryBufferImage
import Theorems.hex_ab.hex_51.Thm_DynApproxIdx_Main_native_good_prepared_buffers_preserve_no_letter_image
import Theorems.hex_48.hex_e3.Thm_DynApproxIdx_Main_native_good_prepared_global_dictionary_image

open DynApproxIdx.Main
open NativeGoodPreparedParseAndDictionaryBufferImage NativeParseLevelsNoLetter
open NativeGoodGlobalDictionaryImage NativeGoodPreparedBuffersPreserveNoLetterImage
open NativeGoodPreparedGlobalDictionaryImage NativeNumericFormation NativeMeasuredSplice
open FixedScaleController DirectoryParseRepair NativePrepareEditPatchBuffers OrderedNameTable
open DualPatchFringes SignatureArena SignatureProvenance RangeTree.RAM
open NativeParseLevels (arenaAt)
open MeasuredSpliceCompanion (base)

theorem solution : NativeGoodPreparedParseAndDictionaryBufferImage.Spec := by
  intro σ B ops arenas D H top U rows xs dones decs names s d op i bo bn before after width side
    hParse hGlobal hhigh hD hU htop hPlanes hbo hbn hResult
  have hParse' := native_good_prepared_buffers_preserve_no_letter_image ops arenas D H top U
    rows xs dones decs names s d op i bo bn before after width side hParse hhigh hD hU htop
    hPlanes hbo hbn hResult
  have hGlobal' := native_good_prepared_global_dictionary_image σ B (RangeTree.RAM.cap σ) top U
    s d op i bo bn (xs 0) (decs 0) (names 0) before after width side rfl hGlobal hU htop hbo hbn hResult
  exact ⟨hParse', hGlobal'⟩
