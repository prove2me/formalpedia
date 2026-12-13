-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_prepared_coupled_compiler_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T08:51:05.043351+00:00
-- url     : https://prove2.me/submissions/92ec1326-4fd8-4a4d-b7d4-4b45539840de

import Definitions.hex_4c.hex_65.Def_DynApproxIdx_Main_NativeGoodPreparedCoupledCompilerReady
import Theorems.hex_18.hex_67.Thm_DynApproxIdx_Main_native_good_prepared_parse_and_dictionary_buffer_image
import Theorems.hex_31.hex_2c.Thm_DynApproxIdx_Main_native_good_global_dictionary_prepared_ready

open DynApproxIdx.Main
open NativeGoodPreparedCoupledCompilerReady NativeGoodPreparedParseAndDictionaryBufferImage
open NativeGoodGlobalDictionaryPreparedReady NativeGoodGlobalDictionaryImage
open NativeParseLevelsNoLetter NativeExecuteEditLayer NativeExecutePatchPair
open NativeParseLevelsCompilerScheduleReadyNoLetter NativePrepareEditPatchBuffers
open NativeNumericFormation NativeMeasuredSplice FixedScaleController DirectoryParseRepair
open OrderedNameTable DualPatchFringes SignatureArena SignatureProvenance RangeTree.RAM

theorem solution :
    NativeGoodPreparedCoupledCompilerReady.Spec := by
  intro bits σ B D H U top ops arenas rows xs dones decs names s p v op i bo bn before after width side
    hParse hHigh hGlobal hs hRadix hTop hOriginal hDecode hName hOp hUPlan hCut hOldMiddle hNewMiddle
    hBefore hAfter hWidth hSide hD hU hTopU hPlanes hbo hbn hReady hRoot
  rcases hGlobal with ⟨dictionary, vocabulary, hGlobalImage, hDictionary, hVocabulary⟩
  rcases hGlobalImage with ⟨hGlobalTop, hHeader, hPlaced, hModel, hFloor⟩
  have hGlobalHold : NativeGoodGlobalDictionaryImage.Holds σ B top s :=
    ⟨hGlobalTop, hHeader, dictionary, vocabulary, hPlaced, hModel, hFloor⟩
  have hPlacedP : optionPlaced p.radix (RangeTree.RAM.cap σ) p.current.top
      (TemporarySideJournal.observe v) (header + 9) p.dictionary := by
    simpa [hRadix, hTop, hDictionary, hs] using hPlaced
  have hModelP : NumericParsePass.models p.dictionary p.vocabulary := by
    simpa [hDictionary, hVocabulary] using hModel
  have hFloorP : ∀ i ∈ SignatureProvenance.optional (TemporarySideJournal.observe v)
      (header + 9) p.dictionary, 160 ≤ i := by
    simpa [hDictionary, hs] using hFloor
  have hRootP : p.root = (TemporarySideJournal.observe v).mem (header + 9) := by
    simpa [hs] using hRoot
  have hReadyP : ∀ (z : DynBrooks.Config bits),
      NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut p.oldMiddle p.newMiddle
        p.current.original p.decode p.name p.before p.after p.current.widths p.current.sides
        (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) →
      NativeExecutePatchPair.Ready σ p.radix p.current.top p.root .old p.edges p.left
        p.current.widths p.current.sides p.dictionary p.vocabulary z ∧
      NativeExecutePatchPair.ReadyAfterOld σ p.radix p.current.top p.edges p.left p.right
        p.current.widths p.current.sides p.dictionary p.vocabulary z := by
    intro z hz
    have hz' : NativePrepareEditPatchBuffers.Result op U i bo bn (xs 0) (decs 0) (names 0)
        before after width side (TemporarySideJournal.observe v) (TemporarySideJournal.observe z) := by
      simpa [hOp, hUPlan, hCut, hOldMiddle, hNewMiddle, hOriginal, hDecode, hName,
        hBefore, hAfter, hWidth, hSide] using hz
    rcases hReady z hz' with ⟨hold, hafter⟩
    exact ⟨by simpa [hRadix, hTop, hWidth, hSide] using hold,
      by simpa [hRadix, hTop, hWidth, hSide] using hafter⟩
  have hPrepared := native_good_global_dictionary_prepared_ready σ p v
    (by simpa [hUPlan] using hU) (by simpa [hTop, hUPlan] using hTopU)
    hRootP hPlacedP hFloorP
    (by simpa [hUPlan, hOldMiddle] using hbo)
    (by simpa [hUPlan, hNewMiddle] using hbn) hReadyP
  intro z hResult
  have hResultP : NativePrepareEditPatchBuffers.Result p.op p.current.U p.current.cut
      p.oldMiddle p.newMiddle p.current.original p.decode p.name p.before p.after
      p.current.widths p.current.sides (TemporarySideJournal.observe v)
      (TemporarySideJournal.observe z) := by
    simpa [hOp, hUPlan, hCut, hOldMiddle, hNewMiddle, hOriginal, hDecode, hName,
      hBefore, hAfter, hWidth, hSide] using hResult
  have hImages := native_good_prepared_parse_and_dictionary_buffer_image σ B
    ops arenas D H top U rows xs dones decs names s (TemporarySideJournal.observe z)
    op i bo bn before after width side hParse hGlobalHold
    hHigh hD hU hTopU hPlanes hbo hbn (by simpa [hs] using hResult)
  exact ⟨hImages, hPrepared z⟩

