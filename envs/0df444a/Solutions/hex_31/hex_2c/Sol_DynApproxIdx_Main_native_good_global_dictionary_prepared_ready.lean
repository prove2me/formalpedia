-- Prove2me | solution 1 for DynApproxIdx.Main.native_good_global_dictionary_prepared_ready
-- status  : ACCEPTED   (prove)
-- author  : @jonas
-- created : 2026-12-13T06:42:34.055354+00:00
-- url     : https://prove2.me/submissions/35efeb3d-c75e-4baa-863a-0e56fa601a32

import Definitions.hex_57.hex_96.Def_DynApproxIdx_Main_NativeGoodGlobalDictionaryPreparedReady
import Theorems.hex_f6.hex_3e.Thm_DynApproxIdx_Main_native_good_prepared_global_dictionary_floor
import Theorems.hex_ea.hex_06.Thm_DynApproxIdx_Main_native_good_prepared_ready_from_facts

open DynApproxIdx.Main
open DynBrooks TemporarySideJournal FixedScaleController DirectoryParseRepair
open NativeExecuteEditLayer NativeExecutePatchPair NativePrepareEditPatchBuffers
open NativeParseLevelsCompilerScheduleReadyNoLetter NativeGoodPreparedGlobalDictionaryFloor
open NativeGoodPreparedReadyFromFacts NativeNumericFormation NativeMeasuredSplice
open OrderedNameTable DualPatchFringes SignatureArena SignatureProvenance RangeTree.RAM

theorem solution :
    NativeGoodGlobalDictionaryPreparedReady.Spec := by
  intro bits σ p v hU htop hRoot hPlaced hFloor hbo hbn hReady
  intro z hResult
  have hResult' := hResult
  rcases hResult with ⟨_, _, _, _, _, _, hmem⟩
  have hRootKept : DualPatchFringes.kept p.current.U p.oldMiddle p.newMiddle
      p.before.length p.after.length (header + 9) := by
    have hRootScratch26 : header + 9 < DualPatchFringes.scratch p.current.U + 26 := by
      norm_num [FixedScaleController.header, DualPatchFringes.scratch]
      omega
    have hRootScratch58 : header + 9 < DualPatchFringes.scratch p.current.U + 58 := by
      norm_num [FixedScaleController.header, DualPatchFringes.scratch]
      omega
    refine ⟨by norm_num [FixedScaleController.header],
      Or.inl (by norm_num [FixedScaleController.header, DualPatchFringes.oldSpan]),
      Or.inl hRootScratch26, Or.inl hRootScratch58, ?_, ?_⟩
    · intro hActive
      dsimp [DualPatchFringes.active] at hActive
      have hRootBelow : header + 9 < DualPatchFringes.scratch p.current.U + 67 := by
        unfold DualPatchFringes.scratch
        norm_num [FixedScaleController.header]
        omega
      omega
    · intro hActive
      dsimp [DualPatchFringes.active] at hActive
      have hRootBelow : header + 9 < DualPatchFringes.scratch p.current.U + 67 := by
        unfold DualPatchFringes.scratch
        norm_num [FixedScaleController.header]
        omega
      omega
  have hRootSaved : header + 9 ≠ NativePatchWindowLoad.savedOrigin := by
    norm_num [FixedScaleController.header, NativePatchWindowLoad.savedOrigin]
  have hRootMem := hmem (header + 9) hRootKept hRootSaved
  have hRootOut : p.root = (TemporarySideJournal.observe z).mem (header + 9) :=
    hRoot.trans hRootMem.symm
  have hFloorOut := native_good_prepared_global_dictionary_floor
    (RangeTree.RAM.cap σ) p.radix p.current.top p.current.U
    (TemporarySideJournal.observe v) (TemporarySideJournal.observe z)
    p.op p.current.cut p.oldMiddle p.newMiddle p.current.original p.decode p.name
    p.before p.after p.current.widths p.current.sides p.dictionary
    hU htop hPlaced hFloor hbo hbn hResult'
  have hFloorTarget : ∀ i ∈ SignatureProvenance.optional
      ((SignatureArena.observe z).put 50 p.root) 50 p.dictionary, 160 ≤ i := by
    simpa [hRootOut, SignatureArena.observe, TemporarySideJournal.observe] using hFloorOut
  simpa [NativeParseLevelsCompilerScheduleReadyNoLetter.PreparedReady] using
    (native_good_prepared_ready_from_facts σ p v z hResult' (hReady z hResult') hFloorTarget) hResult'
