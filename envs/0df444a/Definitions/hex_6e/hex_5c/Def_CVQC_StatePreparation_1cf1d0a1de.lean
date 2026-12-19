-- Prove2me | Definitions.hex_6e.hex_5c.Def_CVQC_StatePreparation_1cf1d0a1de
-- name    : CVQC_StatePreparation_1cf1d0a1de
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T16:58:18.833496+00:00
-- url     : https://prove2.me/theorems/6e5c03a7-eb77-5580-96c5-bb1859b1fb93
-- title:
--   RSP Marked Defect Record
-- statement:
--   - **RSP Marked Defect Record.** The measured basis is the original kept axes unless the selected coherence family requests a forced coordinate.
--   - **RSPMBQC Shared Replay.** Use a single final raw record to replay all copies, with the common retained keys and mask tape at their original chronological offsets.
--   - **RSPMBQC Copy Input.** The compact register consists of the chronological data bank and its clean workspace. This is the per-wire input of the honest native tail.
--   - **RSPMBQC Compact Replay.** The compact honest prover uses the native MBQC schedule covered by the chronological shared replay.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPMarkedDefectRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedDefectRecord.lean), [Lem_QSampVerif_RSPMBQCSharedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCSharedReplay.lean), [Lem_QSampVerif_RSPMBQCCopyInput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCCopyInput.lean), [Lem_QSampVerif_RSPMBQCCompactReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCCompactReplay.lean), [Lem_QSampVerif_RSPMBQCTrapCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCTrapCompleteness.lean), [Lem_QSampVerif_RSPMBQCIdealCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCIdealCompleteness.lean), [Lem_QSampVerif_RSPRetainedModeReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedModeReplay.lean), [Lem_QSampVerif_RSPMBQCAcceptedSource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCAcceptedSource.lean), [Lem_QSampVerif_RSPMBQCReplayTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCReplayTail.lean), [Lem_QSampVerif_RSPMBQCRetainedController](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCRetainedController.lean), [Lem_QSampVerif_RSPMBQCRoutedBranchTransfer](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCRoutedBranchTransfer.lean), [Lem_QSampVerif_RSPPlacedTerminalEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPlacedTerminalEffect.lean), [Lem_QSampVerif_RSPRetainedPostEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedPostEffect.lean), [Lem_QSampVerif_RSPCanonicalMBQCPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCanonicalMBQCPlacement.lean), [Lem_QSampVerif_RSPFreshPrefixPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFreshPrefixPaths.lean), [Lem_QSampVerif_RSPIndependentForcedCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentForcedCompiler.lean), [Lem_QSampVerif_RSPMarkedDefectPayload](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedDefectPayload.lean), [Lem_QSampVerif_RSPIndependentMarkedIndexed](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedIndexed.lean), [Lem_QSampVerif_RSPRetainedTagHandoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedTagHandoff.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedDefectRecord.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_00.hex_b5.Def_CVQC_GraphState_db19dbc7b5
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01
import Definitions.hex_19.hex_41.Def_CVQC_StatePreparation_55c553447b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedDefectRecord


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The measured basis is the original kept axes unless the selected
coherence family requests a forced coordinate. -/
def markedPreparationAxes (choice : Fin 21) (axes : Fin 9 → Axis) : Fin 9 → Axis :=
  Fin.cases axes (Fin.cases axes fun i : Fin 19 => forcedSourceAxes i axes) choice

theorem markedPreparationQuestion_paired (reference : Question 9) (axes : Fin 9 → Axis)
    (f : SourceDefectFamily) :
    markedPreparationQuestion reference (markedPreparationChoice (.paired f)) axes =
      preparationQuestion 9 (markedPreparationAxes (markedPreparationChoice (.paired f)) axes) := by
  rcases f with ⟨⟨i, sign⟩, pair⟩
  cases i <;> rfl

def markedDefectAxisIndex : Fin 9 × Fin 3 ≃ Fin 27 := finProdFinEquiv

/-- The axes are stored as consecutive three-bit codes, using the same
little-endian ordering as the runtime G/B comparison. -/
def markedDefectAxesCode (axes : Fin 9 → Axis) : Str :=
  List.ofFn fun j : Fin 27 =>
    let site := markedDefectAxisIndex.symm j
    (axes site.1).val.testBit site.2.val

theorem markedDefectAxesCode_read (axes : Fin 9 → Axis) (i : Fin 9) (j : Fin 3) :
    (markedDefectAxesCode axes).getD (markedDefectAxisIndex (i, j)).val false = (axes i).val.testBit j.val := by
  have hl : (markedDefectAxisIndex (i, j)).val < (markedDefectAxesCode axes).length := by
    simpa only [markedDefectAxesCode, List.length_ofFn] using (markedDefectAxisIndex (i, j)).isLt
  rw [List.getD_eq_getElem _ _ hl]
  simp only [markedDefectAxesCode, List.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

def markedDefectLabels (decoded : Str) : Qubits 9 := fun i => decoded.getD i.val false

def markedDefectLabelCode (decoded : Str) : Str := List.ofFn (markedDefectLabels decoded)

theorem markedDefectLabelCode_read (decoded : Str) (i : Fin 9) :
    (markedDefectLabelCode decoded).getD i.val false = markedDefectLabels decoded i := by
  have hi : i.val < (markedDefectLabelCode decoded).length := by
    simpa only [markedDefectLabelCode, List.length_ofFn] using i.isLt
  rw [List.getD_eq_getElem _ _ hi]
  simp only [markedDefectLabelCode, List.getElem_ofFn, Fin.eta]

/-- Read the exact nine answer bits using the original short-reply
default, so malformed raw reports still determine a total native record. -/
theorem markedDefectLabelCode_polytime : PolyTimeComputable markedDefectLabelCode := by
  obtain ⟨read, hRead, hr⟩ := RSPTapeField.read_polytime
  let prependCount := encNat 0 ++ encNat 9
  have h : read ∘ (fun w => prependCount ++ w) = markedDefectLabelCode := by
    funext w
    change read (encNat 0 ++ (encNat 9 ++ w)) = _
    rw [hr]
    simp only [markedDefectLabelCode, Nat.zero_add]
    rfl
  rw [← h]
  exact hRead.comp (StringTransducers.prepend_polytime prependCount)

/-- The desired and forced axes are read from the original pair of mode
bits and tag coins selected for the same marked packet. -/
theorem rspMarkedDefectAxesCode_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (mode : RSPComputationMode) (equator : Fin 4) (choice : Fin 21) (bits : ℕ)
        (tags : Qubits (tagSampleBits bits)),
        let axes := rspPreparationAxes mode equator (sampleRSPTagAxes bits tags)
        f (tup [unary (markedModeIndex (mode, equator)).val, tup [unary choice.val, List.ofFn tags]]) =
          markedDefectAxesCode (markedPreparationAxes choice axes) := by
  choose code hCode hc using (fun (j : Fin 8) (choice : Fin 21) =>
    rspPreparationReadout_polytime (markedModeIndex.symm j).1 (markedModeIndex.symm j).2
      (fun axes => markedDefectAxesCode (markedPreparationAxes choice axes)))
  choose dispatch hDispatch hd using (fun j : Fin 8 => finiteProgramChoice_polytime (code j) (hCode j))
  obtain ⟨run, hRun, hr⟩ := finiteProgramChoice_polytime dispatch hDispatch
  refine ⟨run, hRun, ?_⟩
  intro mode equator choice bits tags
  rw [hr, hd, hc]
  simp only [Equiv.symm_apply_apply]

/-- The fresh prepared axes and clipped decoded label fill exactly the
literal readout predicates of the native coherent G/B circuit. -/
theorem NativeLabel.DefectRecordLayout.private_record {n m : ℕ} (D : NativeLabel.DefectRecordLayout n m)
    (x : Qubits m) (axes : Fin 9 → Axis) (label : Str)
    (hAxes : ∀ i j, x (D.record (.inr (.inl (i, j)))) =
      (markedDefectAxesCode axes).getD (markedDefectAxisIndex (i, j)).val false)
    (hLabel : ∀ i, x (D.record (.inr (.inr i))) = (markedDefectLabelCode label).getD i.val false) :
    ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (D.record (.inr i)) = NativeLabel.defectRecordBit (axes, markedDefectLabels label) (.inr i) := by
  rintro (⟨i, j⟩ | i)
  · exact (hAxes i j).trans (markedDefectAxesCode_read axes i j)
  · exact (hLabel i).trans (markedDefectLabelCode_read label i)

private theorem cvqcPrivate1_markedModeIndex_val_for_record (mode : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (mode, c)).val = 4 * mode.codeBit.toNat + c.val := by
  cases mode
  · change c.val + 4 * 0 = 4 * 0 + c.val
    omega
  · change c.val + 4 * 1 = 4 * 1 + c.val
    omega

/-- The raw native response generates the complete private G/B record for
the same indexed request and retained mode. All test rounds keep the
separate inactive measurement control. -/
theorem rspMarkedIndexedDefectRecord_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let A := rspIndexedRequest C₀ d modes coins i
        let retained := (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length
        let actual := rspPreparationAxes (modes.getD retained .computational) (bitsEquivFin 2 (coins i).equatorial)
          (sampleRSPTagAxes bits (coins i).tags)
        let measured := markedPreparationAxes (markedPreparationChoice policy) actual
        let label := rspMarkedFirstLabel (sourceFirstDecoder code) A reference policy (coins i) raw
        f (tup [rspMarkedIndexedInput C₀ d κ L bits i modes tape policy, code, raw]) =
          tup [markedDefectAxesCode measured, markedDefectLabelCode label] := by
  obtain ⟨decode, hDecode, hDec⟩ := rspMarkedIndexedFirstLabel_polytime hS reference
  obtain ⟨axis, hAxis, hAxisEq⟩ := rspMarkedDefectAxesCode_polytime
  obtain ⟨ordinal, hOrdinal, hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨mode, hMode, hModeEq⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose outer hOuter hOut using (fun j : Fin 3 => tupField_polytime j)
  choose inner hInner hIn using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨tagField, hTagField, hTags⟩ := tupField_polytime (2 : Fin 6)
  let original := inner 0 ∘ outer 0
  let policy := inner 1 ∘ outer 0
  let rawTags := tagField ∘ coins ∘ inner 0 ∘ original
  let readMode := mode ∘ selfDelim ∘ ordinal ∘ original
  have hOriginal := (hInner 0).comp (hOuter 0)
  have hPolicy := (hInner 1).comp (hOuter 0)
  have hRawTags := hTagField.comp (hCoins.comp ((hInner 0).comp hOriginal))
  have hReadMode := hMode.comp (StringTransducers.selfDelim_polytime.comp (hOrdinal.comp hOriginal))
  let axisInput (w : Str) := tup [readMode w, tup [policy w, rawTags w]]
  have hAxisInput : PolyTimeComputable axisInput := hReadMode.tup2 (hPolicy.tup2 hRawTags)
  refine ⟨fun w => tup [axis (axisInput w), markedDefectLabelCode (decode w)],
    (hAxis.comp hAxisInput).tup2 (markedDefectLabelCode_polytime.comp hDecode), ?_⟩
  intro C₀ d κ L bits i modes tape code raw choice hC hd hK seed hKeep
  let A := rspIndexedRequest C₀ d modes seed i
  let mark := markedPreparationChoice choice
  let indexed := rspMarkedIndexedInput C₀ d κ L bits i modes tape choice
  let originalWord := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i]
  let w := tup [indexed, code, raw]
  let retained := (rspKeptIndices (rspIndexedChoice C₀ modes.length d seed) modes.length i).length
  let m := modes.getD retained .computational
  let equator := bitsEquivFin 2 (seed i).equatorial
  have hOuterIn : outer 0 w = indexed := hOut 0 ![indexed, code, raw]
  have hOriginalIn : original w = originalWord := by
    change inner 0 (outer 0 w) = _
    rw [hOuterIn]
    exact hIn 0 ![originalWord, unary mark.val]
  have hChoice : policy w = unary mark.val := by
    change inner 1 (outer 0 w) = _
    rw [hOuterIn]
    exact hIn 1 ![originalWord, unary mark.val]
  have hRow : inner 0 originalWord = row := hIn 0 ![row, rspModeWord modes]
  have hRaw : rawTags w = List.ofFn (seed i).tags := by
    change tagField (coins (inner 0 (original w))) = _
    rw [hOriginalIn, hRow, hCoin C₀ modes.length d κ L bits i tape, RSPAttemptCoins.encode_fields]
    exact hTags (seed i).fields
  have hModeRead : readMode w = unary (markedModeIndex (m, equator)).val := by
    change mode (selfDelim (ordinal (original w))) = _
    rw [hOriginalIn, hOrd _ _ _ _ _ _ _ _ hC hd hK]
    let idx := (rspIndexedCodeIndex C₀ d modes seed i).val
    have hSingle : selfDelim (unary idx) = input (![idx] : Fin 1 → ℕ) := by simp [input, tup]
    change mode (selfDelim (unary idx)) = _
    rw [hSingle, hModeEq]
    change unary (idx - 1) = _
    have hIdx : idx = (markedModeIndex (m, equator)).val + 1 := by
      change (rspRequestCodeIndex (rspIndexedChoice C₀ modes.length d seed i) m equator).val = _
      rw [hKeep, rspRequestCodeIndex_value, cvqcPrivate1_markedModeIndex_val_for_record]
      simp
      omega
    rw [hIdx, Nat.add_sub_cancel]
  change tup [axis (axisInput w), markedDefectLabelCode (decode w)] = _
  rw [hDec C₀ d κ L bits i modes tape code raw choice hC hd hK]
  have hInput : axisInput w = tup [unary (markedModeIndex (m, equator)).val, tup [unary mark.val, List.ofFn (seed i).tags]] := by
    simp only [axisInput, hModeRead, hChoice, hRaw]
  rw [hInput, hAxisEq]

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCSharedReplay


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open HonestSourceEval MBQCPadWord MBQCSharedRecords
open scoped Classical

noncomputable section

abbrev dimensions (plans : List MBQCCopyPlan) := plans.map MBQCCopyPlan.dimensions

abbrev copy (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) : MBQCVerifierCopy :=
  (mbqcVerifierCopies 0 0 start plans)[i.val]'(by simpa only [mbqcVerifierCopies_length,List.length_map] using i.isLt)

theorem copy_info (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    let j : Fin plans.length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    let p := plans[j]
    let area := mbqcPlanVertices (plans.take i.val)
    copy plans start i = ⟨⟨p.shape.rows,p.shape.columns,area,area,start+mbqcPlanEdgeRounds (plans.take i.val)⟩,p.choice⟩ := by
  let ix : Fin (mbqcVerifierCopies 0 0 start plans).length := ⟨i.val,by simpa only [mbqcVerifierCopies_length,List.length_map] using i.isLt⟩
  exact mbqcVerifierCopies_at_zero start plans ix

theorem copy_rows (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    (copy plans start i).layout.rows = (dimensions plans)[i].1 := by
  rw [copy_info]
  change _ = ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).1
  rw [List.getElem_map]
  rfl

theorem copy_cols (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    (copy plans start i).layout.columns = (dimensions plans)[i].2 := by
  rw [copy_info]
  change _ = ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).2
  rw [List.getElem_map]
  rfl

theorem copy_first (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    (copy plans start i).layout.firstRound = start+mbqcPlanEdgeRounds (plans.take i.val) := by
  rw [copy_info]

theorem terminal_sizes (plans : List MBQCCopyPlan) (start : ℕ)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    (mbqcVerifierCopies 0 0 start plans).map MBQCVerifierCopy.terminalRounds = (dimensions plans).map Prod.fst := by
  apply List.ext_getElem
  · simp only [List.length_map,mbqcVerifierCopies_length,dimensions]
  · intro j _ hJ
    let i : Fin (dimensions plans).length := ⟨j,by simpa only [List.length_map] using hJ⟩
    simp only [List.getElem_map]
    have hRow := copy_rows plans start i
    change _ = ((plans.map MBQCCopyPlan.dimensions)[j]'i.isLt).1 at hRow
    rw [List.getElem_map] at hRow
    have hCol : 0 < (copy plans start i).layout.columns := (copy_cols plans start i).symm ▸ hCols i
    change (copy plans start i).terminalRounds = _
    rw [MBQCVerifierCopy.terminalRounds,if_pos hCol,hRow]

/-- Use a single final raw record to replay all copies, with the common
retained keys and mask tape at their original chronological offsets. -/
def replay (plans : List MBQCCopyPlan) (start : ℕ) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (full : Transcript) (i : Fin (dimensions plans).length) : MBQCCopyReplay :=
  let c := copy plans start i
  c.layout.replay c.choice keys mask V x full

private theorem cvqcPrivate2_record_eq_empty (raw : Str) (h : raw.length = 0) : raw = [] := List.length_eq_zero_iff.mp h

private theorem cvqcPrivate2_record_eq_single (raw : Str) (h : raw.length = 1) : ∃ b : Bool, raw = [b] := by
  cases raw with
  | nil => simp at h
  | cons b bs =>
    have h₀ : bs.length = 0 := by simpa using h
    exact ⟨b,by rw [cvqcPrivate2_record_eq_empty bs h₀]⟩

private theorem cvqcPrivate2_native_edge_width {n width rows cols : ℕ} (bank : Fin width ↪ Fin n)
    (L : MBQCQuantumGrid rows cols width) (B : MBQCCopyReplay) (e : BrickworkEdge) (h : e.inGrid rows cols) :
    ((remapRecord bank (MBQCRecordedCopy.edgeRecord L B e)).1.map fun s => s.outW.length).getD 0 =
      match e with | .vertical .. => 0 | .horizontal .. => 1 := by
  cases e <;> simp only [MBQCRecordedCopy.edgeRecord,dif_pos h] <;> rfl

private theorem cvqcPrivate2_absolute_edge_index (plans : List MBQCCopyPlan) (start j : ℕ) (i : Fin (dimensions plans).length)
    (offset : ℕ) (hAt : mbqcCopyAtRound ((dimensions plans).map MBQCDimensions.edgeRounds) j = (i.val,offset)) :
    (copy plans start i).layout.firstRound + offset = start+j := by
  have hi := mbqcCopyAtRound_prefix_le ((dimensions plans).map MBQCDimensions.edgeRounds) j
  have ho := mbqcCopyAtRound_offset ((dimensions plans).map MBQCDimensions.edgeRounds) j
  rw [hAt] at hi ho
  change (((dimensions plans).map MBQCDimensions.edgeRounds).take i.val).sum ≤ j at hi
  have hPrefix : ((((dimensions plans).map MBQCDimensions.edgeRounds).take i.val).sum) =
      mbqcPlanEdgeRounds (plans.take i.val) := by simp only [mbqcPlanEdgeRounds,dimensions,List.map_take]
  simp only [hPrefix] at hi ho
  rw [copy_first]
  omega

/-- Dispatch the native copy messages from the ordered plans and replayed
keys at a specified point in the transcript. -/
def CopyReplayDispatch (plans : List MBQCCopyPlan) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (past : Transcript) (start : ℕ) (msg : Str) : Prop :=
  let verify := mbqcVerifierCopies 0 0 start plans
  let terminalFirst := start+mbqcPlanEdgeRounds plans
  (start ≤ past.length → past.length < terminalFirst →
    let sizes := verify.map MBQCVerifierCopy.rounds
    ∃ (i : Fin verify.length) (e : BrickworkEdge),
      (mbqcCopyAtRound sizes (past.length-start)).1 = i.val ∧
      (brickworkEdges verify[i].layout.rows verify[i].layout.columns)[(mbqcCopyAtRound sizes (past.length-start)).2]? = some e ∧
      msg = (verify[i].layout.replay verify[i].choice keys maskTape V x past).edgeMessage e) ∧
  (terminalFirst ≤ past.length → past.length-terminalFirst < (verify.map MBQCVerifierCopy.terminalRounds).sum →
    ∃ (i : Fin verify.length) (row : ℕ),
      mbqcCopyAtRound (verify.map MBQCVerifierCopy.terminalRounds) (past.length-terminalFirst) = (i.val,row) ∧
      let q := verify[i]
      let k := (q.layout.replay q.choice keys maskTape V x past).outputKey q.layout.columns row
      msg = List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand k.1 k.2))))

set_option maxHeartbeats 600000 in
/-- The ordered dispatcher and native schedule determine each recorded
copy replay, including on paths with arbitrary physical reports. -/
theorem adaptiveRecords_eq_of_dispatch (plans : List MBQCCopyPlan) (keys : List Key) (maskTape : Str)
    (V : ClassicalVerifier) (x : Str) (P : Prover) (next : Transcript → Str) (start : ℕ)
    (sourceTrace : Transcript) (data work : ℕ)
    (hData : data + mbqcVertexCount (dimensions plans) ≤ work)
    (hWork : work + mbqcVertexCount (dimensions plans)*7 ≤ P.n)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ past, past.take sourceTrace.length = sourceTrace →
      CopyReplayDispatch plans keys maskTape V x past sourceTrace.length (next past))
    (a : Path P start (mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum))
    (hSteps : let placed := placedMBQCSteps data work (dimensions plans) hData hWork
      ∀ j < mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum,
        ((placed.1 ++ placed.2).map some)[j]? = some P.steps[start+j]?) :
    let records := adaptiveRecords P next start _ a sourceTrace
    let full := sourceTrace ++ records.map Prod.snd
    records = placedRecords (MBQCCopyBanks.bank data work (dimensions plans) hData hWork)
      (jobs (dimensions plans) (replay plans sourceTrace.length keys maskTape V x full)) := by
  intro records full
  let copies := dimensions plans
  let verify := mbqcVerifierCopies 0 0 sourceTrace.length plans
  let bank := MBQCCopyBanks.bank data work copies hData hWork
  let E := mbqcPlanEdgeRounds plans
  let T := (copies.map Prod.fst).sum
  let B := replay plans sourceTrace.length keys maskTape V x full
  let C := placedRecords bank (jobs copies B)
  have hSize : C.length = E+T := placedRecords_length copies bank B hCols
  have hFields : ∀ j < E+T, (C.map Prod.fst)[j]? = some P.steps[start+j]? := by
    intro j hj
    change ((placedRecords (MBQCCopyBanks.bank data work copies hData hWork) (jobs copies B)).map Prod.fst)[j]? = _
    rw [steps_match]
    exact hSteps j hj
  apply adaptiveRecords_eq_of_fields P next start (E+T) a sourceTrace C hSize hFields
  intro j act want hAct hWant
  let past := full.take (sourceTrace.length+j)
  have hj : j < E+T := hSize ▸ (List.getElem?_eq_some_iff.mp hWant).1
  have hPast : past.length = sourceTrace.length+j := by
    have hR : records.length = E+T := adaptiveRecords_length P next start _ a sourceTrace
    simp only [past,List.length_take,full,List.length_append,List.length_map,hR]
    omega
  have hFrozen : past.take sourceTrace.length = sourceTrace := by
    change (full.take (sourceTrace.length+j)).take sourceTrace.length = sourceTrace
    rw [List.take_take, min_eq_left (by omega)]
    exact List.take_append_length
  have hActual := adaptiveRecords_at P next start (E+T) a sourceTrace j act hAct
  have hMessage : act.2.1 = next past := hActual.2.1
  have hWordLen : act.2.2.length = (want.1.map fun s => s.outW.length).getD 0 := by
    have hMap := hFields j hj
    rw [List.getElem?_map,hWant,Option.map_some] at hMap
    rw [hActual.2.2,hActual.1,Option.some.inj hMap]
  have hTrace : full[sourceTrace.length+j]? = some act.2 := by
    change (sourceTrace ++ records.map Prod.snd)[sourceTrace.length+j]? = _
    rw [List.getElem?_append_right (by omega),show sourceTrace.length+j-sourceTrace.length = j by omega,
      List.getElem?_map,hAct]
    rfl
  have hDispatch := hNext past hFrozen
  unfold CopyReplayDispatch at hDispatch
  by_cases hEdge : j < E
  · obtain ⟨v,e,hIndex,hEdgeAt,hSend⟩ := hDispatch.1 (by omega) (by omega)
    let i : Fin copies.length := ⟨v.val,by simpa only [verify,mbqcVerifierCopies_length,copies,dimensions,List.length_map] using v.isLt⟩
    let q := copy plans sourceTrace.length i
    let off := (mbqcCopyAtRound (copies.map MBQCDimensions.edgeRounds) j).2
    have hSizes : verify.map MBQCVerifierCopy.rounds = copies.map MBQCDimensions.edgeRounds :=
      mbqcVerifierCopies_orderedRounds 0 0 sourceTrace.length plans
    change (mbqcCopyAtRound (verify.map MBQCVerifierCopy.rounds) (past.length-sourceTrace.length)).1 = v.val at hIndex
    change (brickworkEdges q.layout.rows q.layout.columns)[(mbqcCopyAtRound (verify.map MBQCVerifierCopy.rounds)
      (past.length-sourceTrace.length)).2]? = some e at hEdgeAt
    rw [show past.length-sourceTrace.length = j by omega,hSizes] at hIndex hEdgeAt
    have hAt : mbqcCopyAtRound (copies.map MBQCDimensions.edgeRounds) j = (i.val,off) := Prod.ext hIndex rfl
    have hOnCopy : (brickworkEdges q.layout.rows q.layout.columns)[off]? = some e := hEdgeAt
    have hOnGrid : (brickworkEdges copies[i].1 copies[i].2)[off]? = some e := by
      rwa [copy_rows,copy_cols] at hOnCopy
    have hWantAt := placedRecords_edges_at copies bank B j hEdge i off hAt e hOnGrid
    rw [hWant] at hWantAt
    let L := MBQCQuantumGrid.affine copies[i].1 copies[i].2
    have hWantEq : want = remapRecord (bank i) (MBQCRecordedCopy.edgeRecord L (B i) e) := Option.some.inj hWantAt
    have hIn : e.inGrid copies[i].1 copies[i].2 :=
      brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨off,hOnGrid⟩)
    have hSent : next past = (q.layout.replay q.choice keys maskTape V x past).edgeMessage e := hSend
    rw [hWantEq,cvqcPrivate2_native_edge_width (bank i) L (B i) e hIn] at hWordLen
    rw [hWantEq]
    cases e with
    | vertical r c =>
      exact Prod.ext (hMessage.trans hSent) (cvqcPrivate2_record_eq_empty act.2.2 hWordLen)
    | horizontal r c =>
      have hGrid : r < q.layout.rows ∧ c+1 < q.layout.columns := by
        rw [copy_rows,copy_cols]
        exact ⟨hIn.1,hIn.2.2.2⟩
      have hHor := brickworkHorizontalRound_getElem? hGrid.1 hGrid.2
      have hOff := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hOnCopy).1 (brickworkEdges_nodup _ _)).mp
        (hOnCopy.trans hHor.symm)
      have hAbs := cvqcPrivate2_absolute_edge_index plans sourceTrace.length j i off hAt
      rw [hOff] at hAbs
      obtain ⟨b,hRaw⟩ := cvqcPrivate2_record_eq_single act.2.2 hWordLen
      have hRead : (B i).report r c = b := by
        apply q.layout.report_eq_single q.choice keys maskTape V x full r c act.2.1 b hCap
        rw [hAbs,hTrace]
        exact congrArg some (Prod.ext rfl hRaw)
      have hMsg := q.layout.horizontalMessage_take_round q.choice keys maskTape V x full r c hGrid.1
      change (q.layout.replay q.choice keys maskTape V x (full.take (q.layout.firstRound+_))).horizontalMessage r c = _ at hMsg
      rw [hAbs] at hMsg
      change next past = List.ofFn (phaseBits ((q.layout.replay q.choice keys maskTape V x past).horizontalMessage r c)) at hSent
      change act.2 = (List.ofFn (phaseBits ((B i).horizontalMessage r c)),[(B i).report r c])
      exact Prod.ext ((hMessage.trans hSent).trans (congrArg (fun v => List.ofFn (phaseBits v)) hMsg))
        (hRaw.trans (congrArg (fun v => [v]) hRead.symm))
  · have hSizes : verify.map MBQCVerifierCopy.terminalRounds = copies.map Prod.fst := terminal_sizes plans sourceTrace.length hCols
    have hFirst : sourceTrace.length+E ≤ past.length := by omega
    have hWithin : past.length-(sourceTrace.length+E) < (verify.map MBQCVerifierCopy.terminalRounds).sum := by
      rw [hSizes]
      change past.length-(sourceTrace.length+E) < T
      omega
    obtain ⟨v,r,hAt,hSend⟩ := hDispatch.2 hFirst hWithin
    let i : Fin copies.length := ⟨v.val,by simpa only [mbqcVerifierCopies_length,copies,dimensions,List.length_map] using v.isLt⟩
    let q := copy plans sourceTrace.length i
    have hPastAt : past.length-(sourceTrace.length+E) = j-E := by omega
    rw [hSizes,hPastAt] at hAt
    have hI := mbqcCopyAtRound_within (show j-E < (copies.map Prod.fst).sum by change j-E<T; omega)
    obtain ⟨i',hIt,hRt⟩ := hI
    rw [hAt] at hIt hRt
    change v.val = i'.val at hIt
    change r < (copies.map Prod.fst)[i'.val] at hRt
    have hr : r < copies[i].1 := by
      change r < (copies[v.val]'i.isLt).1
      simpa only [List.getElem_map,← hIt] using hRt
    let row : Fin copies[i].1 := ⟨r,hr⟩
    have hR := placedRecords_terminal_at copies bank B hCols (j-E) i row hAt
    change C[E+(j-E)]? = _ at hR
    rw [show E+(j-E) = j by omega,hWant] at hR
    have hWantEq := Option.some.inj hR
    have hEmpty : act.2.2 = [] := cvqcPrivate2_record_eq_empty _ (by rw [hWordLen,hWantEq]; rfl)
    have hQ : q ∈ verify := List.getElem_mem _
    have hDone := (mbqcVerifierCopies_bounded sourceTrace.length plans q hQ).2
    have hKey := q.layout.outputKey_take_after_edges q.choice keys maskTape V x full (sourceTrace.length+j) r
      (by rwa [copy_rows]) (by change q.layout.firstRound+q.rounds ≤ _; omega)
    have hColsEq := copy_cols plans sourceTrace.length i
    let kPast := (q.layout.replay q.choice keys maskTape V x past).outputKey q.layout.columns r
    let kFull := (B i).outputKey copies[i].2 r
    have hPastFull : kPast = kFull := hKey.trans
      (congrArg (fun cols => (q.layout.replay q.choice keys maskTape V x full).outputKey cols r) hColsEq)
    let packet (key : Key) := MBQCNativeTerminal.packet (fun _ : Fin copies[i].1 => key) row
    have hSent : next past = packet kPast := hSend
    rw [hWantEq]
    change act.2 = (packet kFull,[])
    exact Prod.ext ((hMessage.trans hSent).trans (congrArg packet hPastFull)) hEmpty


set_option maxHeartbeats 600000 in
/-- The MBQC front stage and the honest placed native schedule give the
same record consumed by every local copy replay. The source transcript prefix is
frozen, while the edge reports are read from this very native path. -/
theorem adaptiveRecords_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (P : Prover) (next : Transcript → Str) (start : ℕ) (sourceTrace : Transcript) (data work : ℕ)
    (hData : data + mbqcVertexCount (dimensions plans) ≤ work)
    (hWork : work + mbqcVertexCount (dimensions plans)*7 ≤ P.n)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))).retained.length)
    (a : Path P start (mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum))
    (hSteps : let placed := placedMBQCSteps data work (dimensions plans) hData hWork
      ∀ j < mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum,
        ((placed.1 ++ placed.2).map some)[j]? = some P.steps[start+j]?) :
    let records := adaptiveRecords P next start _ a sourceTrace
    let full := sourceTrace ++ records.map Prod.snd
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    records = placedRecords (MBQCCopyBanks.bank data work (dimensions plans) hData hWork)
      (jobs (dimensions plans) (replay plans sourceTrace.length keys maskTape V x full)) := by
  intro records full log keys
  apply adaptiveRecords_eq_of_dispatch plans keys maskTape V x P next start sourceTrace data work hData hWork hCols hCap _ a hSteps
  intro past hFrozen
  have hFront := (hNext past hValid).2
  rw [hFrozen] at hFront
  exact hFront hSetup hKept hModes hPlans

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCCopyInput


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCPadWord
open scoped Matrix Classical

noncomputable section

/-- The compact register consists of the chronological data bank and its
clean workspace. This is the per-wire input of the honest native tail. -/
def inputKet (plans : List MBQCCopyPlan) (keys : List Key) {n : ℕ} (q : Fin n) : Bool → ℂ :=
  if q.val < mbqcPlanVertices plans then
    let key := keys.getD q.val (0,0)
    let mode := (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD q.val .computational
    padXT key.1 key.2 *ᵥ mode.plain
  else Pi.single false 1

private theorem cvqcPrivate3_zeroState_product {n : ℕ} (x : Qubits n) :
    zeroState n x = ∏ q, (Pi.single false (1 : ℂ) : Bool → ℂ) (x q) := by
  by_cases h : x = fun _ => false
  · rw [h]
    simp [zeroState]
  · obtain ⟨q,hq⟩ : ∃ q, x q ≠ false := by simpa only [funext_iff,not_forall] using h
    rw [zeroState,if_neg h,Finset.prod_eq_zero (Finset.mem_univ q) (by simp [Pi.single_eq_of_ne hq])]

/-- The post-Bell keyed data vector and the fresh zero workspace equal
the local physical input expected by the placed copy programs. -/
theorem appendZeroState_inputKet {r : ℕ} [NeZero r] (log : RSPAttemptLog) (plans : List MBQCCopyPlan)
    (hKeep : r*r ≤ log.retained.length) (hM : mbqcPlanVertices plans ≤ r*r) (keyTape : Str) (q : ℕ)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let m := mbqcPlanVertices plans
    appendZeroState (rspMBQCPaddedInput log m keyTape) q =
      TrapCopy.wireProduct (inputKet plans (rspMBQCKeyList log m keyTape)) := by
  let m := mbqcPlanVertices plans
  let keys := rspMBQCKeyList log m keyTape
  let mode (i : Fin m) := (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational
  change appendZeroState (rspMBQCPaddedInput log m keyTape) q = _
  rw [rspMBQCPaddedInput_modes log hKeep hM mode keyTape hModes]
  funext x
  simp only [appendZeroState,TrapCopy.wireProduct,Fin.prod_univ_add,cvqcPrivate3_zeroState_product]
  change (∏ i : Fin m, _) * (∏ i : Fin q, _) = _
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    have h : (Fin.castAdd q i).val < mbqcPlanVertices plans := i.isLt
    rw [inputKet,if_pos h]
    rfl
  · apply Finset.prod_congr rfl
    intro i _
    have h : ¬ (Fin.natAdd (mbqcPlanVertices plans) i).val < mbqcPlanVertices plans := by simp
    rw [inputKet,if_neg h]
    rfl

theorem bank_data {n : ℕ} (plans : List MBQCCopyPlan) (work : ℕ)
    (hData : mbqcPlanVertices plans ≤ work) (hWork : work + mbqcPlanVertices plans*7 ≤ n)
    (i : Fin (dimensions plans).length) (r : Fin (dimensions plans)[i].1) (c : Fin (dimensions plans)[i].2) :
    let copies := dimensions plans
    let bank := MBQCCopyBanks.bank 0 work copies (Nat.zero_add _ ▸ hData) hWork
    let L : MBQCQuantumGrid copies[i].1 copies[i].2 (MBQCSharedRecords.logWidth copies i) := MBQCQuantumGrid.affine copies[i].1 copies[i].2
    (bank i (L.data (r,c))).val = mbqcPlanVertices (plans.take i.val)+c.val*copies[i].1+r.val ∧
      (bank i (L.data (r,c))).val < mbqcPlanVertices plans := by
  intro copies bank L
  have hi : (L.data (r,c)).val < copies[i].vertices := (MBQCQuantumGrid.vertexEquiv copies[i].1 copies[i].2 (r,c)).isLt
  have hc := (MBQCCopyBanks.count_after copies i).symm ▸
    (show mbqcVertexCount (copies.take (i.val+1)) ≤ mbqcVertexCount copies from by
      simp only [mbqcVertexCount,List.map_take]
      have hSplit := List.take_append_drop (i.val+1) (copies.map MBQCDimensions.vertices)
      conv_rhs => rw [← hSplit,List.sum_append]
      omega)
  have hValue : (bank i (L.data (r,c))).val = mbqcVertexCount (copies.take i.val)+(L.data (r,c)).val := by
    have hv := MBQCCopyBanks.bank_val 0 work copies (show 0+mbqcVertexCount copies ≤ work from Nat.zero_add _ ▸ hData)
      hWork i (L.data (r,c))
    rw [if_pos hi] at hv
    exact hv.trans (congrArg (· + (L.data (r,c)).val) (Nat.zero_add _))
  constructor
  · rw [hValue]
    have hOff : mbqcVertexCount (copies.take i.val) = mbqcPlanVertices (plans.take i.val) := by
      simp only [mbqcVertexCount,mbqcPlanVertices,copies,dimensions,List.map_take]
    rw [hOff]
    change mbqcPlanVertices (plans.take i.val)+(r.val+copies[i].1*c.val) = _
    rw [Nat.mul_comm c.val]
    omega
  · rw [hValue]
    change _ < mbqcVertexCount copies
    omega

/-- The data ket in each physical copy agrees with its own chronological
replay key, and every native outgoing message port starts at zero. -/
theorem local_inputKet {n : ℕ} (plans : List MBQCCopyPlan) (start work : ℕ)
    (hData : mbqcPlanVertices plans ≤ work) (hWork : work + mbqcPlanVertices plans*7 ≤ n)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (full : Transcript)
    (i : Fin (dimensions plans).length) :
    let copies := dimensions plans
    let bank := MBQCCopyBanks.bank 0 work copies (Nat.zero_add _ ▸ hData) hWork
    let L : MBQCQuantumGrid copies[i].1 copies[i].2 (MBQCSharedRecords.logWidth copies i) := MBQCQuantumGrid.affine copies[i].1 copies[i].2
    let B := replay plans start keys mask V x full i
    let ket := inputKet plans keys ∘ bank i
    let pi : Fin plans.length := ⟨i.val,by simpa only [List.length_map] using i.isLt⟩
    (∀ r c, ket (L.data (r,c)) = padXT (B.initial r.val c.val).1 (B.initial r.val c.val).2 *ᵥ
      (RSPCopyShape.inputMode plans[pi].shape.trapColor r.val c.val).plain) ∧
    ∀ r c j, ket (L.work ((r,c),j)) = Pi.single false (1 : ℂ) := by
  intro copies bank L B ket pi
  constructor
  · intro r c
    obtain ⟨hAt,hV⟩ := bank_data plans work hData hWork i r c
    have hRows : copies[i].1 = plans[pi].shape.rows := by
      change ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).1 = _
      rw [List.getElem_map]
      rfl
    have hCols : copies[i].2 = plans[pi].shape.columns := by
      change ((plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt).2 = _
      rw [List.getElem_map]
      rfl
    have hMode := rspCopyModes_at_plan plans pi (Fin.cast hRows r) (Fin.cast hCols c)
    have hMode' : (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
        (mbqcPlanVertices (plans.take i.val)+c.val*copies[i].1+r.val) .computational =
        RSPCopyShape.inputMode plans[pi].shape.trapColor r.val c.val := by
      exact (congrArg (fun width => (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD
        (mbqcPlanVertices (plans.take i.val)+c.val*width+r.val) .computational) hRows).trans
        (by simpa only [Fin.val_cast] using hMode)
    have hKey : B.initial r.val c.val = keys.getD (mbqcPlanVertices (plans.take i.val)+c.val*copies[i].1+r.val) (0,0) := by
      change ((copy plans start i).layout.replay (copy plans start i).choice keys mask V x full).initial r.val c.val = _
      rw [copy_info]
      exact congrArg (fun width => keys.getD (mbqcPlanVertices (plans.take i.val)+c.val*width+r.val) (0,0)) hRows.symm
    change inputKet plans keys (bank i (L.data (r,c))) = _
    rw [inputKet,if_pos hV,hAt,hKey,hMode']
  · intro r c j
    have hW : ¬ (L.work ((r,c),j)).val < copies[i].vertices := by
      change ¬ (_ + _) < copies[i].2 * copies[i].1
      omega
    have hOut : ¬ (bank i (L.work ((r,c),j))).val < mbqcPlanVertices plans := by
      have hv := MBQCCopyBanks.bank_val 0 work copies (show 0+mbqcVertexCount copies ≤ work from Nat.zero_add _ ▸ hData)
        hWork i (L.work ((r,c),j))
      rw [if_neg hW] at hv
      change (bank i (L.work ((r,c),j))).val = _ at hv
      omega
    change inputKet plans keys (bank i (L.work ((r,c),j))) = _
    exact if_neg hOut

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCCompactReplay


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCSharedRecords HonestSourceEval

noncomputable section

/-- The compact honest prover uses the native MBQC schedule covered by
the chronological shared replay. -/
theorem compactRecords_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (sourceTrace : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))).retained.length)
    (a : Path (NativeMeasurement.compactMBQCProver (dimensions plans)) 0
      (mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum)) :
    let copies := dimensions plans
    let P := NativeMeasurement.compactMBQCProver copies
    let m := mbqcPlanVertices plans
    let records := adaptiveRecords P next 0 _ a sourceTrace
    let full := sourceTrace ++ records.map Prod.snd
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log m keyTape
    records = placedRecords (MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl)
      (jobs copies (replay plans sourceTrace.length keys maskTape V x full)) := by
  intro copies P m records full log keys
  have hData : 0 + mbqcVertexCount copies ≤ m := Nat.zero_add _ ▸ le_rfl
  have hWork : m+mbqcVertexCount copies*7 ≤ P.n := le_rfl
  refine adaptiveRecords_eq S setup V x tape keyTape maskTape p plans P next 0 sourceTrace 0 m hData hWork
    hCols hSetup hValid hPlans hModes hCap hNext hKept a ?_
  intro placed j hj
  let B := replay plans sourceTrace.length keys maskTape V x full
  let bank := MBQCCopyBanks.bank 0 m copies hData hWork
  have hLen := congrArg List.length (steps_match 0 m copies hData hWork B)
  change ((placedRecords bank (jobs copies B)).map Prod.fst).length = ((placed.1 ++ placed.2).map some).length at hLen
  simp only [List.length_map,placedRecords_length copies bank B hCols] at hLen
  have hj' : j < (placed.1 ++ placed.2).length := hLen ▸ hj
  let steps := placed.1 ++ placed.2
  have hAt : P.steps[0+j]? = steps[j]? := congrArg (fun i : ℕ => steps[i]?) (Nat.zero_add j)
  change (steps.map some)[j]? = some P.steps[0+j]?
  rw [hAt,List.getElem?_map,List.getElem?_eq_getElem hj']
  rfl

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCTrapCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCSharedRecords MBQCPadWord
open scoped Matrix Classical

noncomputable section

abbrev planAt (plans : List MBQCCopyPlan) (i : Fin (dimensions plans).length) : MBQCCopyPlan :=
  plans[i.val]'(by simpa only [List.length_map] using i.isLt)

theorem replay_choice (plans : List MBQCCopyPlan) (start : ℕ) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (full : Transcript) (i : Fin (dimensions plans).length) :
    (replay plans start keys mask V x full i).choice = (planAt plans i).choice := by
  change (copy plans start i).choice = _
  rw [copy_info]
  rfl

/-- Any compact native path rejected by an actual trap copy has zero
vector even after the other copies and terminal corrections finish. -/
theorem compact_reject_zero (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (i : Fin (dimensions plans).length) (color : Bool)
    (hTrap : (planAt plans i).shape.trapColor = some color)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let actual := adaptiveRecords P next 0 k a sourceTrace
    let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    actual = placedRecords bank (jobs copies B) →
    (B i).accepts copies[i].2 = false →
    (adaptivePath P next 0 k a sourceTrace initial).2 = 0 := by
  intro copies m P bank actual B initial hRecords hReject
  let globalKet := inputKet (n := P.n) plans keys
  let localKet (j : Fin copies.length) := globalKet ∘ bank j
  let spectator := unusedProduct bank globalKet
  let full := sourceTrace ++ actual.map Prod.snd
  let v (j : Fin copies.length) := TrapCopy.wireProduct (localKet j)
  have hSplit : initial = copyProduct bank v spectator :=
    preparation_split bank (MBQCCopyBanks.bank_disjoint 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl) globalKet
  have hPassive (j : Fin copies.length) (u w : Qubits P.n)
      (h : ∀ q, q ∉ Set.range (bank j) → u q = w q) : spectator u = spectator w :=
    unusedProduct_independent bank globalKet j u w h
  let L : MBQCQuantumGrid copies[i].1 copies[i].2 (logWidth copies i) := MBQCQuantumGrid.affine copies[i].1 copies[i].2
  obtain ⟨hData,hWork⟩ := local_inputKet plans sourceTrace.length m le_rfl (show m+m*7 ≤ P.n from le_rfl) keys mask V x full i
  have hChoice : (B i).choice = .trap color := by
    change (copy plans sourceTrace.length i).choice = _
    rw [copy_info]
    change (planAt plans i).choice = _
    rw [MBQCCopyPlan.choice,hTrap]
  have hRows : (B i).rows = copies[i].1 := copy_rows plans sourceTrace.length i
  have hInit (row : Fin copies[i].1) (c : Fin copies[i].2) :
      localKet i (L.data (row,c)) = TrapCopy.Column.initialKet (B i) color row c := by
    have h := hData row c
    change localKet i (L.data (row,c)) = padXT ((B i).initial row.val c.val).1 ((B i).initial row.val c.val).2 *ᵥ
      (RSPCopyShape.inputMode (planAt plans i).shape.trapColor row.val c.val).plain at h
    rw [hTrap,RSPCopyShape.inputMode_plain color row c] at h
    exact h
  have hZero : (localEdge copies B i).foldl replayRecord (v i) = 0 := by
    exact (MBQCRecordedCopy.edgeRecords_run L (B i) (v i)).trans
      (TrapCopy.brickwork_reject_zero L (B i) hRows color hChoice (localKet i) hInit hWork hReject)
  rw [hSplit]
  exact adaptive_rejected_zero P next 0 k a sourceTrace 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    B v spectator hPassive hRecords i hZero

/-- On every nonzero honest compact report branch, all of the front
verifier's real-copy and trap-copy flags are true. -/
theorem compact_all_checks (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let actual := adaptiveRecords P next 0 k a sourceTrace
    let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    let leaf := adaptivePath P next 0 k a sourceTrace initial
    actual = placedRecords bank (jobs copies B) → leaf.2 ≠ 0 →
    ((mbqcVerifierCopies 0 0 sourceTrace.length plans).map fun q =>
      (q.layout.replay q.choice keys mask V x leaf.1).accepts q.layout.columns).all id = true := by
  intro copies m P bank actual B initial leaf hRecords hNonzero
  have hTrace : leaf.1 = sourceTrace ++ actual.map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay P next 0 k a sourceTrace initial)
  apply List.all_eq_true.mpr
  intro b hb
  obtain ⟨q,hMem,rfl⟩ := List.mem_map.mp hb
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hMem
  let i : Fin copies.length := ⟨j,by simpa only [copies,dimensions,mbqcVerifierCopies_length,List.length_map] using hj⟩
  let q := copy plans sourceTrace.length i
  let full := sourceTrace ++ actual.map Prod.snd
  change (q.layout.replay q.choice keys mask V x leaf.1).accepts q.layout.columns = true
  rw [hTrace]
  change (B i).accepts q.layout.columns = true
  have hC := copy_cols plans sourceTrace.length i
  rw [hC]
  cases hColor : (planAt plans i).shape.trapColor with
  | none =>
    have hm := replay_choice plans sourceTrace.length keys mask V x full i
    change (B i).choice = _ at hm
    simp only [MBQCCopyPlan.choice,hColor] at hm
    simp [MBQCCopyReplay.accepts,hm,MBQCCopyChoice.mode,mbqcHorizontalResult]
  | some color =>
    cases hAccept : (B i).accepts copies[i].2
    · exact (hNonzero (compact_reject_zero plans keys mask V x next sourceTrace i color hColor k a hRecords hAccept)).elim
    · rfl

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCIdealCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCSharedRecords MBQCPadWord
open scoped Classical

noncomputable section

def validateCopies (plans : List MBQCCopyPlan) (start : ℕ) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) : Bool :=
  ((mbqcVerifierCopies 0 0 start plans).map fun q =>
    (q.layout.replay q.choice keys mask V x tr).accepts q.layout.columns).all id

/-- The front verifier's native trap checks accept the entire incoming
compact ideal Born mass once the source and Bell tests have accepted. -/
theorem compact_checks_acceptMass (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript) (k : ℕ) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    (∀ a : Path P 0 k,
      let actual := adaptiveRecords P next 0 k a sourceTrace
      let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
      actual = placedRecords bank (jobs copies B)) →
    runFrom (party next (validateCopies plans sourceTrace.length keys mask V x)) P (some [true]) 0 k sourceTrace initial =
      bornWeight initial := by
  intro copies m P bank initial hRecords
  let accept := validateCopies plans sourceTrace.length keys mask V x
  let decision (tr : Transcript) := some [accept tr]
  let baseline (_ : Transcript) : Option Str := some [true]
  have hZero (a : Path P 0 k) :
      let leaf := adaptivePath P next 0 k a sourceTrace initial
      decision leaf.1 ≠ baseline leaf.1 → leaf.2 = 0 := by
    intro leaf hFail
    by_contra hNonzero
    have hAccept : accept leaf.1 = true := compact_all_checks plans keys mask V x next sourceTrace k a (hRecords a) hNonzero
    exact hFail (congrArg (fun b : Bool => some [b]) hAccept)
  have hFail := runFrom_ignore_zeroPaths P next decision baseline (some [false]) 0 k sourceTrace initial hZero
  have hAlways : runFrom (adaptiveParty next baseline) P (some [false]) 0 k sourceTrace initial = 0 := by
    rw [runFrom_eq_adaptivePaths]
    simp [baseline]
  have h := boolean_runFrom_total P next accept 0 k sourceTrace initial
  change runFrom (party next accept) P (some [true]) 0 k sourceTrace initial +
    runFrom (adaptiveParty next decision) P (some [false]) 0 k sourceTrace initial = _ at h
  rw [hFail,hAlways,add_zero] at h
  exact h

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedModeReplay


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeMeasurement

private def cvqcPrivate7_retainedModeCorrect (modes : List RSPComputationMode) (log : RSPAttemptLog) : Prop :=
  ∀ (i : ℕ) (record : RSPRetainedPreparation), log.retained.reverse[i]? = some record →
    ∃ choice : Fin 4, record.axes 0 = (modes.getD i .computational).axis choice

private theorem cvqcPrivate7_mode_replay_step {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (log : RSPAttemptLog) (r : RSPAttemptCoins S κ L bits)
    (word : Str × Str) (hBefore : cvqcPrivate7_retainedModeCorrect modes log) :
    cvqcPrivate7_retainedModeCorrect modes (rspReplayAttempt decode C₀ d modes log r word) := by
  unfold rspReplayAttempt rspAttemptRequest rspAttemptRequestAtCount
  split
  · simp only [rspRecordAttempt]
    by_cases hKeep : log.retained.length < modes.length
    · simp only [if_pos hKeep]
      intro i record hRecord
      change ((RSPRetainedPreparation.mk _ _ _) :: log.retained).reverse[i]? = some record at hRecord
      rw [List.reverse_cons] at hRecord
      by_cases hi : i < log.retained.length
      · rw [List.getElem?_append_left (by simpa using hi)] at hRecord
        exact hBefore i record hRecord
      · have hInside := (List.getElem?_eq_some_iff.mp hRecord).1
        simp only [List.length_append,List.length_reverse,List.length_singleton] at hInside
        have hI : i = log.retained.length := by omega
        rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),List.length_reverse,hI,Nat.sub_self,List.getElem?_cons_zero] at hRecord
        have hR := Option.some.inj hRecord
        subst record
        exact ⟨bitsEquivFin 2 r.equatorial,by rw [hI]; rfl⟩
    · simp only [if_neg hKeep]
      exact hBefore
  · exact hBefore

private theorem cvqcPrivate7_mode_replay {S : QFHEScheme} {κ L bits : ℕ} (decode : RSPFirstDecoder)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (log : RSPAttemptLog)
    (tr : List (RSPAttemptCoins S κ L bits × (Str × Str))) (hBefore : cvqcPrivate7_retainedModeCorrect modes log) :
    cvqcPrivate7_retainedModeCorrect modes (rspReplayAttempts decode C₀ d modes log tr) := by
  induction tr generalizing log with
  | nil => exact hBefore
  | cons row rest ih => exact ih _ (cvqcPrivate7_mode_replay_step decode C₀ d modes log row.1 row.2 hBefore)

/-- Every retained computation coordinate comes from the mode at its
chronological preparation ordinal, even when failed tests and extra
attempts intervene. -/
theorem rspVerifierPrefixLog_axis (S : QFHEScheme) (κ L bits C₀ d : ℕ) (modes : List RSPComputationMode)
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) (i : ℕ)
    (hi : i < (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.length) :
    ∃ choice : Fin 4,
      ((rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.reverse[i]'(by simpa using hi)).axes 0 =
        (modes.getD i .computational).axis choice := by
  have hEmpty : cvqcPrivate7_retainedModeCorrect modes RSPAttemptLog.empty := by
    intro j rec hRec
    simp [RSPAttemptLog.empty] at hRec
  have h := cvqcPrivate7_mode_replay decode C₀ d modes RSPAttemptLog.empty (rspPrefixRows S κ L bits coins raw) hEmpty
  exact h i _ (List.getElem?_eq_getElem (by simpa only [List.length_reverse,rspVerifierPrefixLog] using hi))

theorem rspRetained_mode_axis {r : ℕ} [NeZero r] (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (plans : List MBQCCopyPlan) (decode : RSPFirstDecoder) (coins : Str) (raw : List Str)
    (hM : mbqcPlanVertices plans ≤ r*r)
    (hKeep : r*r ≤ (rspVerifierPrefixLog S κ L bits C₀ d
      (rspPaddedModes d (rspCopyModes (plans.map MBQCCopyPlan.shape))) decode coins raw).retained.length)
    (i : Fin (mbqcPlanVertices plans)) :
    let modes := rspCopyModes (plans.map MBQCCopyPlan.shape)
    let log := rspVerifierPrefixLog S κ L bits C₀ d (rspPaddedModes d modes) decode coins raw
    ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        (modes.getD i.val .computational).axis choice := by
  intro modes log
  have hi : i.val < log.retained.length := i.isLt.trans_le (hM.trans hKeep)
  obtain ⟨choice,h⟩ := rspVerifierPrefixLog_axis S κ L bits C₀ d (rspPaddedModes d modes) decode coins raw i.val hi
  have hLen : modes.length = mbqcPlanVertices plans := by
    rw [show modes = rspCopyModes (plans.map MBQCCopyPlan.shape) from rfl,mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hMode : (rspPaddedModes d modes).getD i.val .computational = modes.getD i.val .computational := by
    rw [rspPaddedModes,List.getD_eq_getElem?_getD,List.getElem?_append_left (hLen.symm ▸ i.isLt),← List.getD_eq_getElem?_getD]
  refine ⟨choice,?_⟩
  simp only [keptAtTagVertex,Equiv.apply_symm_apply,Fin.val_castLE]
  exact h.trans (congrArg (fun mode => mode.axis choice) hMode)

theorem rspRetained_mode_axis_of_modes {r : ℕ} [NeZero r] (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (plans : List MBQCCopyPlan) (modes : List RSPComputationMode)
    (hModes : modes = rspPaddedModes d (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (decode : RSPFirstDecoder) (coins : Str) (raw : List Str) (hM : mbqcPlanVertices plans ≤ r*r)
    (hKeep : r*r ≤ (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw).retained.length)
    (i : Fin (mbqcPlanVertices plans)) :
    ∃ choice : Fin 4,
      (keptAtTagVertex r (rspVerifierPrefixLog S κ L bits C₀ d modes decode coins raw) hKeep
        ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
      ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice := by
  subst modes
  exact rspRetained_mode_axis S κ L bits C₀ d plans decode coins raw hM hKeep i

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCAcceptedSource


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval
open scoped Classical

noncomputable section

/-- After an accepted source and Bell transcript, all native MBQC copy
checks have unit probability on the ideal retained data. The retained
source is read through the same mode table as the hidden copy plans. -/
theorem acceptedSource_compact_accepts (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (sourceTrace : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hSource : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x)) = true) :
    let m := mbqcPlanVertices plans
    let raw := sourceTrace.map fun row => row.2.take (V.msgBound x)
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape raw
    let keys := rspMBQCKeyList log m keyTape
    let k := mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum
    runFrom (party next (validateCopies plans sourceTrace.length keys maskTape V x)) (compactMBQCProver (dimensions plans))
      (some [true]) 0 k sourceTrace (appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)) = 1 := by
  intro m raw log keys k
  have hFull : log.retained.length = p.modes.length :=
    rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape raw hSource
  have hKept : p.side*p.side ≤ log.retained.length := by rw [hFull,hValid.2.2.2.2]
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = m := by
    rw [mbqcSourceModes_width]
    simp only [m,mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hM : m ≤ p.side*p.side := by
    rw [← hValid.2.2.2.2,hModes,rspPaddedModes,hArea,List.length_append]
    exact hArea.symm.trans_le (Nat.le_add_right _ _)
  have hAxis := rspRetained_mode_axis_of_modes S p.security p.depth p.bits p.calibration p.defect plans p.modes hModes
    (sourceFirstDecoder p.evalCode) tape raw hM hKept
  have hInitial := appendZeroState_inputKet log plans hKept hM keyTape (m*7) hAxis
  have hNorm : bornWeight (appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)) = 1 :=
    (appendZeroState_bornWeight _ _).trans (rspMBQCPaddedInput_bornWeight log hKept hM keyTape)
  have hMass := compact_checks_acceptMass plans keys maskTape V x next sourceTrace k (fun a =>
    compactRecords_eq S setup V x tape keyTape maskTape p plans next sourceTrace hCols
      hSetup hValid hPlans hModes hCap hNext hFull.ge a)
  exact (congrArg (runFrom (party next (validateCopies plans sourceTrace.length keys maskTape V x))
    (compactMBQCProver (dimensions plans)) (some [true]) 0 k sourceTrace) hInitial).trans
    (hMass.trans ((congrArg bornWeight hInitial).symm.trans hNorm))

/-- On an ideal retained source branch with an accepted Bell transcript,
the complete placed native MBQC run accepts exactly the routed branch
Born mass, independently of the discarded spectator bank. -/
theorem acceptedSource_placed_accepts {n : ℕ} (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (sourceTrace : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape sourceTrace) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCap : 1 ≤ V.msgBound x)
    (hNext : ∀ tr, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr sourceTrace.length p plans (next tr))
    (hSource : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x)) = true)
    (log : RSPAttemptLog) (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (sourceTrace.map fun row => row.2.take (V.msgBound x)))
    (hKeep : p.side*p.side ≤ log.retained.length)
    (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (bank : (Fin log.attempts × Fin 9) ↪ Fin n)
    (output : RSPTagVertex p.side ↪ Fin n) (hOutput : ∀ q z, bank q ≠ output z)
    (data : ℕ) (hOrder : ∀ z, (output z).val = data+(rspTagVertexOrder p.side z).val)
    (unused : QState n)
    (hUnused : ∀ y (z : RSPTagVertex p.side) (j : Fin 9) b,
      unused (Function.update y (bank ((rspTagChosenAttempts p.side log hKeep hb hn) z,j)) b) = unused y)
    (raw : Str) (hCount : mbqcPlanVertices plans ≤ p.side*p.side) (hFit : data+mbqcPlanVertices plans ≤ n)
    (front : List (RoundStep (n+mbqcPlanVertices plans*7))) :
    let m := mbqcPlanVertices plans
    let width := n+m*7
    let keys := rspMBQCKeyList log m keyTape
    let a := validateCopies plans sourceTrace.length keys maskTape V x
    let placed := placedMBQCSteps (n := width) data n (dimensions plans) hFit (Nat.le_refl width)
    let tag := rspTagRoutedStep bank (rspTagChosenAttempts p.side log hKeep hb hn) output hOutput
    let input := chronologicalBankInput p.side log hKeep hb hn bank unused
    let ψ : QState n := fun y => if tag.outW.map y = raw then runLayered tag.circ input y else 0
    let k := mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum
    runFrom (party next a) ⟨width,front ++ (placed.1 ++ placed.2)⟩ (some [true]) front.length k sourceTrace
      (appendZeroState ψ (m*7)) = bornWeight ψ := by
  subst log
  intro m width keys accept placed tag input ψ k
  have h := rspIdealRoutedReply_MBQCContinuation _ hKeep hb hn bank output hOutput data hOrder unused hUnused
    raw keyTape (dimensions plans) hCount hFit front next accept k sourceTrace
  have hMass := acceptedSource_compact_accepts S setup V x tape keyTape maskTape p plans next sourceTrace
    hCols hSetup hValid hPlans hModes hCap hNext hSource
  exact h.trans ((congrArg ((bornWeight ψ) * ·) hMass).trans (mul_one _))

/-- The compiled front decision on every continuation of an accepted
source transcript is the native copy check used in the mass theorem. -/
theorem compiled_accept_after_source {S : QFHEScheme} (hS : S.Efficient) {setup : Str → Str}
    (hSetupComputable : PolyTimeComputable setup) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (V : ClassicalVerifier) (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side]
        (plans : List MBQCCopyPlan) (sourceTrace tr : Transcript),
        sourceTrace.length = 2*rspAttemptCount p.calibration p.modes.length p.defect+1 →
        tr.take sourceTrace.length = sourceTrace →
        sourceTrace.length+mbqcPlanEdgeRounds plans ≤ tr.length →
        setup (V.view x tape sourceTrace) = p.encode → p.Valid →
        p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)) →
        (∀ q ∈ plans, q.Valid) →
        let raw := sourceTrace.map fun row => row.2.take (V.msgBound x)
        let decode := sourceFirstDecoder p.evalCode
        rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw = true →
        let m := mbqcPlanVertices plans
        let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw
        let keys := rspMBQCKeyList log m keyTape
        f (rspPreparedMBQCInput sourceTrace.length (sourceTrace.length+mbqcPlanEdgeRounds plans) m keyTape maskTape
          (V.view x tape tr) plans) = [validateCopies plans sourceTrace.length keys maskTape V x tr] := by
  obtain ⟨f,hf,hSpec⟩ := rspMBQCFrontAccept_polytime hS hSetupComputable
  refine ⟨f,hf,?_⟩
  intro V x tape keyTape maskTape p hSide plans sourceTrace tr hLen hPrefix hTime hSetup hValid hModes hPlans raw decode hSource m log keys
  have h := hSpec V x tape keyTape maskTape tr p plans
  dsimp only at h
  rw [← hLen,hPrefix] at h
  have hOut := h hSetup hValid hModes hPlans hTime
  change _ = [_ && validateCopies plans sourceTrace.length keys maskTape V x tr] at hOut
  rw [hSource,Bool.true_and] at hOut
  exact hOut

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCReplayTail


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord HonestSourceEval
open scoped Classical

noncomputable section

private theorem cvqcPrivate9_layout_replay_append (L : MBQCCopyLayout) (choice : MBQCCopyChoice)
    (keys : List Key) (mask : Str) (V : ClassicalVerifier) (x : Str) (prior tail : Transcript) :
    ({L with firstRound := prior.length+L.firstRound}).replay choice keys mask V x (prior ++ tail) =
      L.replay choice keys mask V x tail := by
  have hGet (r c : ℕ) :
      (prior ++ tail).getD (prior.length+L.firstRound+brickworkHorizontalRound L.rows r c) ([],[]) =
        tail.getD (L.firstRound+brickworkHorizontalRound L.rows r c) ([],[]) := by
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),
      show prior.length+L.firstRound+brickworkHorizontalRound L.rows r c-prior.length =
        L.firstRound+brickworkHorizontalRound L.rows r c by omega,List.getD_eq_getElem?_getD]
  have hReport : (({L with firstRound := prior.length+L.firstRound}).replay choice keys mask V x (prior ++ tail)).report =
      (L.replay choice keys mask V x tail).report := by
    funext r c
    change (((prior ++ tail).getD _ ([],[])).2.take (V.msgBound x)).getD 0 false = _
    rw [hGet r c]
    rfl
  exact congrArg (fun report => {(L.replay choice keys mask V x tail) with report := report}) hReport

private theorem cvqcPrivate9_copy_shift (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length) :
    copy plans start i = ⟨{(copy plans 0 i).layout with firstRound := start+(copy plans 0 i).layout.firstRound},
      (copy plans 0 i).choice⟩ := by
  simp only [copy_info,Nat.zero_add]

/-- The physical copy replay reads the same pads and replies after
dropping the entire source and Bell prefix. -/
theorem replay_append (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (prior tail : Transcript) (i : Fin (dimensions plans).length) :
    replay plans prior.length keys mask V x (prior ++ tail) i = replay plans 0 keys mask V x tail i := by
  unfold replay
  rw [cvqcPrivate9_copy_shift plans prior.length i]
  exact cvqcPrivate9_layout_replay_append (copy plans 0 i).layout (copy plans 0 i).choice keys mask V x prior tail

theorem validateCopies_append (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (prior tail : Transcript) :
    validateCopies plans prior.length keys mask V x (prior ++ tail) = validateCopies plans 0 keys mask V x tail := by
  unfold validateCopies
  congr 1
  apply List.ext_getElem
  · simp only [List.length_map,mbqcVerifierCopies_length]
  · intro j hJ _
    let i : Fin (dimensions plans).length := ⟨j,by simpa only [List.length_map,mbqcVerifierCopies_length,dimensions] using hJ⟩
    simp only [List.getElem_map]
    change (replay plans prior.length keys mask V x (prior ++ tail) i).accepts (copy plans prior.length i).layout.columns =
      (replay plans 0 keys mask V x tail i).accepts (copy plans 0 i).layout.columns
    rw [replay_append,copy_cols,copy_cols]

/-- A purely retained-key controller starts its replay immediately after
the Bell report. It uses the same chronological round dispatcher as the
compiled front. -/
def retainedNext (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tail : Transcript) : Str :=
  let copies := mbqcVerifierCopies 0 0 0 plans
  let edges := mbqcPlanEdgeRounds plans
  let empty : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  if tail.length < edges then
    let slot := mbqcCopyAtRound (copies.map MBQCVerifierCopy.rounds) tail.length
    let q := copies.getD slot.1 empty
    let e := (brickworkEdges q.layout.rows q.layout.columns).getD slot.2 (.vertical 0 0)
    (q.layout.replay q.choice keys mask V x tail).edgeMessage e
  else
    let slot := mbqcCopyAtRound (copies.map MBQCVerifierCopy.terminalRounds) (tail.length-edges)
    let q := copies.getD slot.1 empty
    let key := (q.layout.replay q.choice keys mask V x tail).outputKey q.layout.columns slot.2
    List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand key.1 key.2)))

private theorem cvqcPrivate9_copy_getD (plans : List MBQCCopyPlan) (start : ℕ) (i : Fin (dimensions plans).length)
    (empty : MBQCVerifierCopy) : (mbqcVerifierCopies 0 0 start plans).getD i.val empty = copy plans start i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [mbqcVerifierCopies_length,List.length_map] using i.isLt)]

/-- The actual compiled controller agrees with the retained-only
controller on every branch, including arbitrary non-honest raw replies.
The statement is purely classical and imposes no restriction on the
quantum state carried by that prefix. -/
theorem frontNext_afterSource (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (prior tail : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hNext : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans (next (prior ++ tail)))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))).retained.length)
    (hTime : tail.length < mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum) :
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    next (prior ++ tail) = retainedNext plans keys maskTape V x tail := by
  intro log keys
  let C := mbqcVerifierCopies 0 0 prior.length plans
  let D := mbqcVerifierCopies 0 0 0 plans
  let E := mbqcPlanEdgeRounds plans
  let empty : MBQCVerifierCopy := ⟨⟨0,0,0,0,0⟩,.trap false⟩
  have hFront := (hNext hValid).2
  rw [List.take_append_length] at hFront
  have hDispatch := hFront hSetup hKept hModes hPlans
  have hLen : (prior ++ tail).length = prior.length+tail.length := List.length_append
  have hClock : (prior ++ tail).length-prior.length = tail.length := by rw [hLen]; omega
  have hEdgeSizes : C.map MBQCVerifierCopy.rounds = D.map MBQCVerifierCopy.rounds :=
    (mbqcVerifierCopies_orderedRounds 0 0 prior.length plans).trans (mbqcVerifierCopies_orderedRounds 0 0 0 plans).symm
  have hTermSizes : C.map MBQCVerifierCopy.terminalRounds = D.map MBQCVerifierCopy.terminalRounds :=
    (terminal_sizes plans prior.length hCols).trans (terminal_sizes plans 0 hCols).symm
  by_cases hBefore : tail.length < E
  · obtain ⟨v,e,hIndex,hEdge,hSent⟩ := hDispatch.1 (by rw [hLen]; omega) (by rw [hLen]; omega)
    let i : Fin (dimensions plans).length := ⟨v.val,by simpa only [mbqcVerifierCopies_length,List.length_map] using v.isLt⟩
    let c := copy plans prior.length i
    let d := copy plans 0 i
    let slot := mbqcCopyAtRound (D.map MBQCVerifierCopy.rounds) tail.length
    change (mbqcCopyAtRound (C.map MBQCVerifierCopy.rounds) ((prior ++ tail).length-prior.length)).1 = i.val at hIndex
    change (brickworkEdges c.layout.rows c.layout.columns)[(mbqcCopyAtRound (C.map MBQCVerifierCopy.rounds)
      ((prior ++ tail).length-prior.length)).2]? = some e at hEdge
    rw [hClock,hEdgeSizes] at hIndex hEdge
    have hIndex' : slot.1 = i.val := hIndex
    have hEdge' : (brickworkEdges d.layout.rows d.layout.columns)[slot.2]? = some e := by
      rw [copy_rows,copy_cols] at hEdge ⊢
      exact hEdge
    have hGet (empty : MBQCVerifierCopy) : D.getD slot.1 empty = d := (congrArg (fun j => D.getD j empty) hIndex').trans
      (cvqcPrivate9_copy_getD plans 0 i empty)
    have hReplay := replay_append plans keys maskTape V x prior tail i
    change next (prior ++ tail) = (replay plans prior.length keys maskTape V x (prior ++ tail) i).edgeMessage e at hSent
    rw [hReplay] at hSent
    unfold retainedNext
    rw [if_pos hBefore]
    change next (prior ++ tail) = ((D.getD slot.1 empty).layout.replay (D.getD slot.1 empty).choice
      keys maskTape V x tail).edgeMessage ((brickworkEdges (D.getD slot.1 empty).layout.rows
        (D.getD slot.1 empty).layout.columns).getD slot.2 (.vertical 0 0))
    rw [hGet]
    have hWord : (brickworkEdges d.layout.rows d.layout.columns).getD slot.2 (.vertical 0 0) = e := by
      rw [List.getD_eq_getElem?_getD,hEdge']
      rfl
    rw [hWord]
    exact hSent
  · have hFirst : prior.length+E ≤ (prior ++ tail).length := by rw [hLen]; omega
    have hTerm : (prior ++ tail).length-(prior.length+E) < (C.map MBQCVerifierCopy.terminalRounds).sum := by
      rw [terminal_sizes plans prior.length hCols,hLen]
      omega
    obtain ⟨v,row,hIndex,hSent⟩ := hDispatch.2 hFirst hTerm
    let i : Fin (dimensions plans).length := ⟨v.val,by simpa only [mbqcVerifierCopies_length,List.length_map] using v.isLt⟩
    let c := copy plans prior.length i
    let d := copy plans 0 i
    let slot := mbqcCopyAtRound (D.map MBQCVerifierCopy.terminalRounds) (tail.length-E)
    change mbqcCopyAtRound (C.map MBQCVerifierCopy.terminalRounds) ((prior ++ tail).length-(prior.length+E)) = (i.val,row) at hIndex
    rw [show (prior ++ tail).length-(prior.length+E) = tail.length-E by rw [hLen]; omega,hTermSizes] at hIndex
    have hAt : slot = (i.val,row) := hIndex
    let word (key : Key) := List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm (downgradeCommand key.1 key.2)))
    have hReplay := replay_append plans keys maskTape V x prior tail i
    change next (prior ++ tail) = word ((replay plans prior.length keys maskTape V x (prior ++ tail) i).outputKey c.layout.columns row) at hSent
    have hC : c.layout.columns = d.layout.columns := (copy_cols plans prior.length i).trans (copy_cols plans 0 i).symm
    rw [hReplay,hC] at hSent
    unfold retainedNext
    rw [if_neg hBefore]
    change next (prior ++ tail) = word (((D.getD slot.1 empty).layout.replay (D.getD slot.1 empty).choice
      keys maskTape V x tail).outputKey (D.getD slot.1 empty).layout.columns slot.2)
    rw [hAt,cvqcPrivate9_copy_getD plans 0 i]
    exact hSent

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCRetainedController


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord
open scoped Matrix Classical

noncomputable section

/-- The literal front, after a fixed accepted source/Bell transcript,
has exactly the effect of the retained-only controller on the compact
bank. The equality imposes no condition on its quantum input. -/
theorem frontEffect_afterSource (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (accept : Transcript → Bool) (prior : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (next (prior ++ tail)))
    (hKept : p.modes.length ≤ (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))).retained.length)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum) :
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x))
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    (∀ tail : Transcript, tail.length = k → accept (prior ++ tail) = validateCopies plans prior.length keys maskTape V x (prior ++ tail)) →
    adaptiveEffect (compactMBQCProver (dimensions plans)) next accept 0 k prior =
      adaptiveEffect (compactMBQCProver (dimensions plans)) (retainedNext plans keys maskTape V x)
        (validateCopies plans 0 keys maskTape V x) 0 k [] := by
  intro log keys hAccept
  apply adaptiveEffect_congr_prefix
  · intro tail h
    exact frontNext_afterSource S setup V x tape keyTape maskTape p plans next prior tail hCols hSetup hValid hPlans hModes
      (hNext tail) hKept (h.trans_le hTime)
  · intro tail h
    exact (hAccept tail h).trans (validateCopies_append plans keys maskTape V x prior tail)

variable {r : ℕ} [NeZero r]

private def cvqcPrivate10_keyLog (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9) : RSPAttemptLog :=
  rspTagLabelLog r axes (fun i => List.ofFn (labels i))

private theorem cvqcPrivate10_report_getD {n : ℕ} (bits : Qubits n) (i : Fin n) : (List.ofFn bits).getD i.val false = bits i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

/-- Replaying the original initial-key tape only needs the retained
computation axes and labels, in their chronological order. -/
theorem rspMBQCKeyList_labelLog (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (m : ℕ) (hM : m ≤ r*r) (tape : Str) :
    rspMBQCKeyList (cvqcPrivate10_keyLog (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)) m tape =
      rspMBQCKeyList log m tape := by
  let axes := RetainedContinuation.axes log hKeep
  let labels := RetainedContinuation.labels log hKeep
  let K := cvqcPrivate10_keyLog axes labels
  have hK : r*r ≤ K.retained.length := tagLabelLog_keep axes _
  unfold rspMBQCKeyList
  apply List.map_congr_left
  intro j hj
  have hj' : j < m := List.mem_range.mp hj
  let i : Fin (r*r) := ⟨j,hj'.trans_le hM⟩
  let v := (rspTagVertexOrder r).symm i
  have hIndex : j = (rspTagVertexOrder r v).val :=
    congrArg (fun z : Fin (r*r) => z.val) (Equiv.apply_symm_apply (rspTagVertexOrder r) i).symm
  have hLeft : (K.retained.reverse.map rspComputationLabel).getD j (.computational false) =
      rspComputationLabel (keptAtTagVertex r K hK v) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_reverse] using i.isLt.trans_le hK),List.getElem_map]
    congr 1
    unfold v keptAtTagVertex
    exact congrArg K.retained.reverse.get (Fin.ext hIndex)
  have hRight : (log.retained.reverse.map rspComputationLabel).getD j (.computational false) =
      rspComputationLabel (keptAtTagVertex r log hKeep v) := by
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_map,List.length_reverse] using i.isLt.trans_le hKeep),List.getElem_map]
    congr 1
    unfold v keptAtTagVertex
    exact congrArg log.retained.reverse.get (Fin.ext hIndex)
  rw [hLeft,hRight,show keptAtTagVertex r K hK v = _ from tagLabelLog_entry axes _ v]
  simp only [rspComputationLabel,v,Equiv.apply_symm_apply,axes,labels,RetainedContinuation.axes,RetainedContinuation.labels,
    cvqcPrivate10_report_getD]

/-- The reference continuation uses canonical Bell ports followed by
the same native copy schedule and the retained-key controller. -/
def mbqcRetainedContinuation (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) : RetainedContinuation r (CanonicalMBQC.work r (dimensions plans)) :=
  CanonicalMBQC.continuation r (dimensions plans) hM
    (fun axes labels tr => retainedNext plans (rspMBQCKeyList (cvqcPrivate10_keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x (tr.drop 1))
    (fun axes labels tr => validateCopies plans 0 (rspMBQCKeyList (cvqcPrivate10_keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x (tr.drop 1))

private theorem cvqcPrivate10_rspTagReplyAccepted_labelLog (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (raw : Str) :
    rspTagReplyAccepted r (cvqcPrivate10_keyLog (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)) raw =
      rspTagReplyAccepted r log raw := by
  let axes := RetainedContinuation.axes log hKeep
  let labels (i : Fin (r*r)) := List.ofFn (RetainedContinuation.labels log hKeep i)
  have hPrivate (p : RSPTagVertex r × Fin 8) :
      rspTagPrivateLabel r (rspTagLabelLog r axes labels) p = rspTagPrivateLabel r log p := by
    rw [rspTagPrivateLabel_kept r _ (tagLabelLog_keep axes labels),rspTagPrivateLabel_kept r _ hKeep,tagLabelLog_entry]
    simp only [axes,labels,RetainedContinuation.axes,RetainedContinuation.labels,Equiv.symm_apply_apply,cvqcPrivate10_report_getD]
  change rspTagReplyAccepted r (rspTagLabelLog r axes labels) raw = _
  unfold rspTagReplyAccepted
  simp only [hPrivate]

theorem retainedNext_afterBell (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (tail : Transcript) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    T.next axes labels (([],raw) :: tail) = retainedNext plans keys maskTape V x tail := by
  intro T axes labels keys
  change retainedNext plans (rspMBQCKeyList (cvqcPrivate10_keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x tail = _
  rw [rspMBQCKeyList_labelLog log hKeep _ hM]

theorem retainedAccept_afterBell (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (tail : Transcript) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    T.accept axes labels (([],raw) :: tail) =
      (rspTagReplyAccepted r log raw && validateCopies plans 0 keys maskTape V x tail) := by
  intro T axes labels keys
  change (rspTagReplyAccepted r (cvqcPrivate10_keyLog axes labels) raw &&
    validateCopies plans 0 (rspMBQCKeyList (cvqcPrivate10_keyLog axes labels) (mbqcPlanVertices plans) keyTape) maskTape V x tail) = _
  rw [rspMBQCKeyList_labelLog log hKeep _ hM,cvqcPrivate10_rspTagReplyAccepted_labelLog log hKeep raw]

/-- Each canonical Bell report selects the same compact retained effect
as the actual private tag check and chronological initial pads. This
equality is independent of the data density on the selected bank. -/
theorem retainedController_effect_afterBell (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (k : ℕ) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver (dimensions plans)
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    adaptiveEffect P (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] =
      if rspTagReplyAccepted r log raw then adaptiveEffect P (retainedNext plans keys maskTape V x)
        (validateCopies plans 0 keys maskTape V x) 0 k [] else 0 := by
  intro T P axes labels keys
  by_cases hPass : rspTagReplyAccepted r log raw = true
  · rw [if_pos hPass]
    apply adaptiveEffect_congr_prefix
    · intro tail _
      exact retainedNext_afterBell plans hM V x keyTape maskTape log hKeep raw tail
    · intro tail _
      rw [List.singleton_append,retainedAccept_afterBell plans hM V x keyTape maskTape log hKeep raw tail,
        hPass,Bool.true_and,List.nil_append]
  · rw [if_neg hPass]
    apply adaptiveEffect_zero_of_terminal_rejection
    intro tail _
    have hFail : rspTagReplyAccepted r log raw = false := Bool.eq_false_iff.mpr hPass
    rw [List.singleton_append,retainedAccept_afterBell plans hM V x keyTape maskTape log hKeep raw tail,
      hFail,Bool.false_and]

/-- The actual placed continuation after a passing tag reads the
arbitrary physical input through the same retained effect as the
canonical Bell branch, tracing out all other wires. -/
theorem placedAfterTag_retainedEffect {n : ℕ} (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (next : Transcript → Str) (accept : Transcript → Bool) (prior : Transcript)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (next (prior ++ tail)))
    (log : RSPAttemptLog) (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length) (hKeep : r*r ≤ log.retained.length)
    (raw : Str) (hTag : rspTagReplyAccepted r log raw = true)
    (data work : ℕ) (hM : mbqcPlanVertices plans ≤ r*r)
    (hd : data+mbqcPlanVertices plans ≤ work) (hw : work+mbqcPlanVertices plans*7 ≤ n)
    (front : List (RoundStep n)) (ψ : QState n)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum) :
    let m := mbqcPlanVertices plans
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let keys := rspMBQCKeyList log m keyTape
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let actual := placedMBQCSteps data work (dimensions plans) hd hw
    let E : Fin (compactMBQCProver (dimensions plans)).n ↪ Fin n := mbqcSplitPlacement m data work hd hw
    (∀ tail : Transcript, tail.length = k → accept (prior ++ tail) = validateCopies plans prior.length keys maskTape V x (prior ++ tail)) →
    runFrom (party next accept) ⟨n,front ++ (actual.1 ++ actual.2)⟩ (some [true]) front.length k prior ψ =
      (adaptiveEffect (compactMBQCProver (dimensions plans)) (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] *
        referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  subst log
  intro m T keys axes labels actual E hAccept
  have hFront := frontEffect_afterSource S setup V x tape keyTape maskTape p plans next accept prior hCols
    hSetup hValid hPlans hModes hNext hKept k hTime hAccept
  have hCanonical := retainedController_effect_afterBell plans hM V x keyTape maskTape _ hKeep raw k
  simp only [hTag,if_true] at hCanonical
  have hEval := runFrom_placedMBQC_marginal_after_prefix data work (dimensions plans) hd hw front next accept k prior ψ
  exact hEval.trans (congrArg (fun effect => (effect * referenceMarginal E (Matrix.vecMulVec ψ (star ψ))).trace.re)
    (hFront.trans hCanonical.symm))

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCRoutedBranchTransfer


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The placed first-round report and the fresh workspace lift commute
for each literal reply, including arbitrary words of the wrong length. -/
theorem rawResponse_appendZero {n : ℕ} (scratch : ℕ) (step : RoundStep n) (msg raw : Str) (ψ : QState n) :
    let e := Fin.castLEEmb (Nat.le_add_right n scratch)
    rawResponse (some (remapStep e step)) msg raw (appendZeroState ψ scratch) =
      appendZeroState (rawResponse (some step) msg raw ψ) scratch := by
  intro e
  let target := remapStep e step
  by_cases hLen : raw.length = step.outW.length
  · let a : Qubits step.outW.length := fun j => raw.get ⟨j.val,by rw [hLen]; exact j.isLt⟩
    let b : Outcome (some target) := outcomeRemap e step a
    have hWord : List.ofFn a = raw := by
      apply List.ext_getElem
      · rw [List.length_ofFn,hLen]
      · intro i hi hj
        simp only [a,List.getElem_ofFn,List.get_eq_getElem]
    have hB : reply (some target) b = raw := (outcomeRemap_word e step a).trans hWord
    have hA : reply (some step) a = raw := hWord
    have hBR := rawResponse_reply (some target) msg b (appendZeroState ψ scratch)
    have hAR := rawResponse_reply (some step) msg a ψ
    rw [hB] at hBR
    rw [hA] at hAR
    exact hBR.trans ((remapStep_reply_appendZero scratch step msg a ψ).trans
      (congrArg (fun v => appendZeroState v scratch) hAR).symm)
  · have hBase (u : Qubits n) : step.outW.map u ≠ raw := fun he => hLen (by simpa only [List.length_map] using (congrArg List.length he).symm)
    have hTarget (u : Qubits (n+scratch)) : target.outW.map u ≠ raw := fun he => hLen (by
      simpa only [target,remapStep,List.length_map] using (congrArg List.length he).symm)
    funext u
    change rawResponse (some target) msg raw (appendZeroState ψ scratch) u = _
    simp only [rawResponse,appendZeroState,if_neg (hBase _),if_neg (hTarget u),zero_mul]

/-- Equality of the post-tag data marginals persists after selecting the
active computation prefix and supplying the fresh MBQC workspace. -/
theorem referenceMarginal_appendScratch_congr {n m k : ℕ} (data : Fin m ↪ Fin n) (active : Fin k ↪ Fin m)
    (scratch : ℕ) (real ideal : QState n)
    (h : referenceMarginal data (Matrix.vecMulVec real (star real)) =
      referenceMarginal data (Matrix.vecMulVec ideal (star ideal))) :
    let placed := appendScratchPlacement (active.trans data) scratch
    let φ := appendZeroState real scratch
    let ψ := appendZeroState ideal scratch
    referenceMarginal placed (Matrix.vecMulVec φ (star φ)) = referenceMarginal placed (Matrix.vecMulVec ψ (star ψ)) := by
  dsimp only
  rw [referenceMarginal_appendZero,referenceMarginal_appendZero,← referenceMarginal_trans data active,
    ← referenceMarginal_trans data active,h]

/-- The continuation on the actual interpreter branch has the same
Born mass as the continuation on the corresponding literal routed
branch, for any adaptive controller and any initial source vector. -/
theorem placedAfterTag_equalDataMarginal {n m : ℕ} (data : Fin m ↪ Fin n) (base : ℕ) (copies : List MBQCDimensions)
    (active : Fin (mbqcVertexCount copies) ↪ Fin m) (fit : base+mbqcVertexCount copies ≤ n)
    (hPlacement : active.trans data = wireOffset base fit)
    (real literal : QState n)
    (hPostTag : referenceMarginal data (Matrix.vecMulVec real (star real)) =
      referenceMarginal data (Matrix.vecMulVec literal (star literal)))
    (front : List (RoundStep (n+mbqcVertexCount copies*7))) (next : Transcript → Str)
    (accept : Transcript → Bool) (k : ℕ) (tr : Transcript) :
    let scratch := mbqcVertexCount copies*7
    let width := n+scratch
    let tail := placedMBQCSteps (n := width) base n copies fit (Nat.le_refl width)
    let P := ⟨width,front ++ (tail.1 ++ tail.2)⟩
    runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState real scratch) =
      runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState literal scratch) := by
  intro scratch width tail P
  have h := referenceMarginal_appendScratch_congr data active scratch real literal hPostTag
  change referenceMarginal (appendScratchPlacement (active.trans data) scratch) _ = _ at h
  rw [hPlacement,mbqcSplitPlacement_appendScratch] at h
  have hReal := runFrom_placedMBQC_marginal_after_prefix base n copies fit (Nat.le_refl width) front next accept k tr
    (appendZeroState real scratch)
  have hLiteral := runFrom_placedMBQC_marginal_after_prefix base n copies fit (Nat.le_refl width) front next accept k tr
    (appendZeroState literal scratch)
  exact hReal.trans ((congrArg (fun D => ((adaptiveEffect (compactMBQCProver copies) next accept 0 k tr) * D).trace.re) h).trans hLiteral.symm)

private theorem cvqcPrivate11_acceptance_first_step {n : ℕ} (first : RoundStep n) (rest : List (RoundStep n))
    (next : Transcript → Str) (accept : Transcript → Bool) (k : ℕ) (tr : Transcript) (ψ : QState n) :
    let P := ⟨n,first :: rest⟩
    runFrom (party next accept) P (some [true]) 0 (k+1) tr ψ =
      ∑ a : Qubits first.outW.length,
        runFrom (party next accept) P (some [true]) 1 k (tr ++ [(next tr,List.ofFn a)])
          (project first.outW a (runLayered first.circ (loadX first.inW (padEnc (next tr)) ψ))) := by
  have hCoin (x : ℝ) : (∑ _ : Qubits 0, x) = x := by simp
  simp only [runFrom,party,pow_zero,inv_one,one_mul,List.getElem?_cons_zero]
  exact hCoin _

/-- Two physical tag rounds followed by the same native copy schedule
have identical total acceptance when their ordered raw-report branches
induce the same continuation on the active data marginal. -/
theorem runFrom_tag_congr_branches {n : ℕ} (first second : RoundStep n)
    (hReport : first.outW.length = second.outW.length) (rest : List (RoundStep n))
    (A B : Transcript → Str) (okA okB : Transcript → Bool) (p q : Transcript) (k : ℕ) (ψ : QState n)
    (hTail : ∀ a : Qubits first.outW.length,
      let b : Qubits second.outW.length := a ∘ Fin.cast hReport.symm
      let φ := project first.outW a (runLayered first.circ (loadX first.inW (padEnc (A p)) ψ))
      let χ := project second.outW b (runLayered second.circ (loadX second.inW (padEnc (B q)) ψ))
      runFrom (party A okA) ⟨n,first :: rest⟩ (some [true]) 1 k (p ++ [(A p,List.ofFn a)]) φ =
        runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 1 k (q ++ [(B q,List.ofFn a)]) χ) :
    runFrom (party A okA) ⟨n,first :: rest⟩ (some [true]) 0 (k+1) p ψ =
      runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 0 (k+1) q ψ := by
  rw [cvqcPrivate11_acceptance_first_step,cvqcPrivate11_acceptance_first_step]
  let e := Equiv.arrowCongr (finCongr hReport) (Equiv.refl Bool)
  let f (b : Qubits second.outW.length) := runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 1 k
    (q ++ [(B q,List.ofFn b)]) (project second.outW b (runLayered second.circ (loadX second.inW (padEnc (B q)) ψ)))
  have hReindex : (∑ b, f b) = ∑ a, f (e a) := (e.sum_comp f).symm
  rw [hReindex]
  apply Finset.sum_congr rfl
  intro a _
  have hWord : List.ofFn (e a) = List.ofFn a := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hReport.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  change _ = f (e a)
  change _ = runFrom (party B okB) ⟨n,second :: rest⟩ (some [true]) 1 k (q ++ [(B q,List.ofFn (e a))])
    (project second.outW (e a) (runLayered second.circ (loadX second.inW (padEnc (B q)) ψ)))
  rw [hWord]
  exact hTail a

/-- The actual routed interpreter report can feed the placed continuation
using the corresponding literal native Bell/SWAP projection. This keeps
the original arbitrary incoming quantum state and every raw report. -/
theorem rspRoutedTagBounds_afterMBQC_eq_literal {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    {r : ℕ} [NeZero r] (stride : ℕ) (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base+9 ≤ stride)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) (copies : List MBQCDimensions) (data : ℕ) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let e := dataWire (d.pipeline.layout A)
    let m := mbqcVertexCount copies
    let W := d.pipeline.compilerWires A
    ∀ (active : Fin m ↪ Fin d.pipeline.data) (fit : data+m ≤ d.width A),
    active.trans e = wireOffset data fit →
    ∀ (front : List (RoundStep (d.width A+m*7))) (next : Transcript → Str) (accept : Transcript → Bool)
      (k : ℕ) (tr : Transcript) (ψ : QState (d.width A)), TagInterpreterReady W (fun _ => false) ψ →
    ∀ report : Qubits (d.step A).outW.length,
      let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
      let real := project (d.step A).outW report
        (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc (rspVerifierTagMessage r log)) ψ))
      let literal : QState (d.width A) := fun y =>
        if E.outW.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0
      let tail := placedMBQCSteps (n := d.width A+m*7) data (d.width A) copies fit (Nat.le_refl _)
      let P := ⟨d.width A+m*7,front ++ (tail.1 ++ tail.2)⟩
      runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState real (m*7)) =
        runFrom (party next accept) P (some [true]) front.length k tr (appendZeroState literal (m*7)) := by
  intro A d E e m W active fit hActive front next accept k tr ψ hReady report reply real literal tail P
  exact placedAfterTag_equalDataMarginal e data copies active fit hActive real literal
    (rspRoutedTagBounds_reply_marginal M stride hCompiler base log hStride hKeep hb hn ψ hReady report)
    front next accept k tr

/-- The active computation prefix of the interpreter data is exactly
the physical interval used by the concrete honest placed prover. -/
theorem routedComputation_dataWire {r : ℕ} (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data) :
    (wireOffset (d.attempts*d.tag.stride) hData).trans (dataWire (d.tag.pipeline.layout A)) =
      wireOffset (routedComputationBase A d) (routedComputationBase_fits A d copies hData) := by
  apply Function.Embedding.ext
  intro i
  apply Fin.ext
  change d.tag.pipeline.compilerWidth A+(d.attempts*d.tag.stride+i.val) =
    d.tag.pipeline.compilerWidth A+d.attempts*d.tag.stride+i.val
  exact (Nat.add_assoc ..).symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPlacedTerminalEffect


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open scoped Matrix Classical

noncomputable section

private theorem cvqcPrivate12_adaptivePathKraus_eq_records (P : Prover) (next : Transcript → Str) (i k : ℕ)
    (a : Path P i k) (past : Transcript) :
    adaptivePathKraus P next i k a past = recordedPathOperator (adaptiveRecords P next i k a past) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [adaptivePathKraus_apply,recordedPathOperator_mulVec,adaptivePath_eq_replay]

/-- An arbitrary terminal effect after a native placed path sees
exactly the same chronological compact report instrument on the
reduced input, even when the original prefix included entangled
spectators. -/
theorem adaptiveTerminalEffect_placedTail_marginal {m : ℕ}
    (P : Prover) (e : Fin P.n ↪ Fin m) (front : List (RoundStep m))
    (next : Transcript → Str) (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (i k : ℕ) (prior : Transcript) (ψ : QState m) :
    (quad (adaptiveTerminalEffect (placedTail P e front) next (fun tr => liftReferenceEffect e (finish tr))
      (front.length+i) k prior) ψ).re =
    (adaptiveTerminalEffect P next finish i k prior * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  let Q := placedTail P e front
  let E := placedTailPath P e front i k
  let D := referenceMarginal e (Matrix.vecMulVec ψ (star ψ))
  let g (b : Path Q (front.length+i) k) :=
    let post := adaptivePath Q next (front.length+i) k b prior ψ
    quad (liftReferenceEffect e (finish post.1)) post.2
  rw [adaptiveTerminalEffect_quad]
  change (∑ b, g b).re = _
  rw [← Equiv.sum_comp E g]
  unfold adaptiveTerminalEffect
  simp only [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let records := adaptiveRecords P next i k a prior
  let K := recordedPathOperator records
  have hRecords : adaptiveRecords Q next (front.length+i) k (E a) prior = records.map (remapRecord e) :=
    placedTailPath_records P e front next i k a prior
  have hPost : adaptivePath Q next (front.length+i) k (E a) prior ψ =
      (prior ++ records.map Prod.snd,(records.map (remapRecord e)).foldl replayRecord ψ) := by
    rw [adaptivePath_eq_replay,hRecords]
    simp only [List.map_map,Function.comp_def,remapRecord]
  dsimp only [g]
  rw [hPost,quad_liftReferenceEffect,referenceMarginal_replayRecords,cvqcPrivate12_adaptivePathKraus_eq_records]
  change (finish (prior ++ records.map Prod.snd) * (K * D * Kᴴ)).trace.re =
    (Kᴴ * finish (prior ++ records.map Prod.snd) * K * D).trace.re
  rw [← Matrix.mul_assoc,Matrix.trace_mul_comm _ Kᴴ]
  simp only [Matrix.mul_assoc]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedPostEffect


set_option autoImplicit false
set_option maxHeartbeats 1900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix ComplexOrder MatrixOrder

noncomputable section

variable {r : ℕ} [NeZero r]

/-- Pull a bounded output event on the active computation wires back
through canonical Bell readout and copy preparation. The controller and
the terminal effect share only the chronological retained axes and labels. -/
def RetainedContinuation.effectWithFinal {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (log : RSPAttemptLog) : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ :=
  if hKeep : r*r ≤ log.retained.length then
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let final (tr : Transcript) := if T.accept axes labels tr then liftReferenceEffect active (finish axes labels tr) else 0
    let Z := zeroAppendMatrix (r*r*9) q
    Zᴴ * adaptiveTerminalEffect ⟨r*r*9+q,T.steps⟩ (T.next axes labels) final 0 T.steps.length T.startTranscript * Z
  else 0

theorem RetainedContinuation.effectWithFinal_bounded {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (hFinish : ∀ axes labels tr, IndependentEnsembleHybrid.IsEffect (finish axes labels tr))
    (log : RSPAttemptLog) : IndependentEnsembleHybrid.IsEffect (T.effectWithFinal active finish log) := by
  let _ : DecidableEq (Qubits (r*r*9)) := Classical.decEq _
  let _ : DecidableEq (Qubits (r*r*9+q)) := Classical.decEq _
  by_cases hKeep : r*r ≤ log.retained.length
  · rw [effectWithFinal,dif_pos hKeep]
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let final (tr : Transcript) := if T.accept axes labels tr then liftReferenceEffect active (finish axes labels tr) else 0
    have hFinal (tr : Transcript) : IndependentEnsembleHybrid.IsEffect (final tr) := by
      unfold final
      split
      · exact liftReferenceEffect_bounded _ _ (hFinish _ _ _)
      · exact ⟨Matrix.PosSemidef.zero,by simpa only [sub_zero] using Matrix.PosSemidef.one⟩
    let Z := zeroAppendMatrix (r*r*9) q
    let F := adaptiveTerminalEffect ⟨r*r*9+q,T.steps⟩ (T.next axes labels) final 0 T.steps.length T.startTranscript
    have hF := adaptiveTerminalEffect_bounded ⟨r*r*9+q,T.steps⟩ (T.next axes labels) final hFinal 0 T.steps.length T.startTranscript
    have hZ : Zᴴ*Z = 1 := by
      refine (zeroAppendMatrix_isometry (r*r*9) q).trans ?_
      ext x y
      by_cases h : x = y <;> simp only [Matrix.one_apply,h,if_true,if_false]
    refine ⟨hF.1.conjTranspose_mul_mul_same Z,?_⟩
    have he := hF.2.conjTranspose_mul_mul_same Z
    change (Zᴴ * ((1 : Matrix (Qubits (r*r*9+q)) (Qubits (r*r*9+q)) ℂ)-F)*Z).PosSemidef at he
    simpa only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,hZ] using he
  · rw [effectWithFinal,dif_neg hKeep]
    exact ⟨Matrix.PosSemidef.zero,by simpa only [sub_zero] using Matrix.PosSemidef.one⟩

theorem RetainedContinuation.effectWithFinal_dependsOnLabels {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ) :
    RSPRetainedEffectDependsOnLabels (T.effectWithFinal active finish) := by
  intro w b log hKeep hAxes hLabel
  let K := rspTagLabelLog r w b
  have hK : r*r ≤ K.retained.length := tagLabelLog_keep w b
  have hW : axes K hK = axes log hKeep := by
    funext i
    unfold axes
    rw [show keptAtTagVertex r K hK ((rspTagVertexOrder r).symm i) = _ from tagLabelLog_entry w b ((rspTagVertexOrder r).symm i),hAxes]
  have hB : labels K hK = labels log hKeep := by
    funext i
    unfold labels
    rw [show keptAtTagVertex r K hK ((rspTagVertexOrder r).symm i) = _ from tagLabelLog_entry w b ((rspTagVertexOrder r).symm i),hLabel]
  rw [show rspTagLabelLog r w b = K from rfl,effectWithFinal,dif_pos hK,effectWithFinal,dif_pos hKeep,hW,hB]

/-- The retained effect evaluates the exact accepted compact output event
on every original Bell and copy report branch. -/
theorem RetainedContinuation.effectWithFinal_quad {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (ψ : QState (r*r*9)) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P : Prover := ⟨r*r*9+q,T.steps⟩
    (quad (T.effectWithFinal active finish log) ψ).re =
      ∑ a : Path P 0 T.steps.length,
        let branch := adaptivePath P (T.next axes labels) 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
        if T.accept axes labels branch.1 then
          (finish axes labels branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re
        else 0 := by
  intro axes labels P
  rw [effectWithFinal,dif_pos hKeep]
  have hPull (F : Matrix (Qubits (r*r*9+q)) (Qubits (r*r*9+q)) ℂ) :
      quad ((zeroAppendMatrix (r*r*9) q)ᴴ * F * zeroAppendMatrix (r*r*9) q) ψ = quad F (appendZeroState ψ q) := by
    rw [← zeroAppendMatrix_mulVec]
    unfold quad
    simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]
  rw [hPull,adaptiveTerminalEffect_quad,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let branch := adaptivePath P (T.next axes labels) 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
  change (quad (if T.accept axes labels branch.1 then liftReferenceEffect active (finish axes labels branch.1) else 0) branch.2).re =
    (if T.accept axes labels branch.1 then
      (finish axes labels branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re else 0)
  by_cases h : T.accept axes labels branch.1 = true
  · rw [if_pos h,if_pos h,quad_liftReferenceEffect]
  · simp [h,quad]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCanonicalMBQCPlacement


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid NativeRoundSerializer NativeEvalProgram
open BoundedStackExecution Turing
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ}

private def cvqcPrivate14_join {a b n : ℕ} (e : Fin a ↪ Fin n) (f : Fin b ↪ Fin n) (h : ∀ i j, e i ≠ f j) : Fin (a+b) ↪ Fin n where
  toFun := Fin.addCases e f
  inj' := by
    intro i j hij
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [Fin.addCases_left,Fin.addCases_right] at hij
    · exact congrArg (Fin.castAdd b) (e.injective hij)
    · exact (h _ _ hij).elim
    · exact (h _ _ hij.symm).elim
    · exact congrArg (Fin.natAdd a) (f.injective hij)

/-- Place the chronological retained references and the public output
bank on their actual disjoint data wires, followed by fresh work. -/
def physicalPlacement {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) :
    Fin (width r copies) ↪ Fin (n+mbqcVertexCount copies*7) :=
  let cast : Fin (width r copies) ↪ Fin ((r*r*9+r*r)+mbqcVertexCount copies*7) :=
    Fin.castLEEmb (by unfold width work; omega)
  cast.trans (appendScratchPlacement (cvqcPrivate14_join reference destination clear) (mbqcVertexCount copies*7))

theorem physicalPlacement_reference {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) (i : Fin (r*r*9)) :
    physicalPlacement copies reference destination clear (Fin.castAdd (work r copies) i) =
      Fin.castAdd (mbqcVertexCount copies*7) (reference i) := by
  unfold physicalPlacement
  change appendScratchPlacement (cvqcPrivate14_join reference destination clear) (mbqcVertexCount copies*7)
    (Fin.castAdd (mbqcVertexCount copies*7) (Fin.castAdd (r*r) i)) = _
  rw [appendScratchPlacement_data]
  have h : cvqcPrivate14_join reference destination clear (Fin.castAdd (r*r) i) = reference i := by
    change Fin.addCases (motive := fun _ => Fin n) (fun j => reference j) (fun j => destination j) (Fin.castAdd _ i) = _
    rw [Fin.addCases_left]
  exact congrArg (Fin.castAdd (mbqcVertexCount copies*7)) h

theorem physicalPlacement_destination {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) (i : Fin (r*r)) :
    physicalPlacement copies reference destination clear
      (Fin.cast (by unfold width work; omega) (Fin.castAdd (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9) i))) =
      Fin.castAdd (mbqcVertexCount copies*7) (destination i) := by
  unfold physicalPlacement
  change appendScratchPlacement (cvqcPrivate14_join reference destination clear) (mbqcVertexCount copies*7)
    (Fin.castAdd (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9) i)) = _
  rw [appendScratchPlacement_data]
  have h : cvqcPrivate14_join reference destination clear (Fin.natAdd (r*r*9) i) = destination i := by
    change Fin.addCases (motive := fun _ => Fin n) (fun j => reference j) (fun j => destination j) (Fin.natAdd _ i) = _
    rw [Fin.addCases_right]
  exact congrArg (Fin.castAdd (mbqcVertexCount copies*7)) h

theorem physicalPlacement_work {n : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j) (i : Fin (mbqcVertexCount copies*7)) :
    physicalPlacement copies reference destination clear
      (Fin.cast (by unfold width work; omega) (Fin.natAdd (r*r*9+r*r) i)) = Fin.natAdd n i := by
  unfold physicalPlacement
  change appendScratchPlacement (cvqcPrivate14_join reference destination clear) (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9+r*r) i) = _
  rw [appendScratchPlacement_scratch]

/-- The physical active data and workspace coordinates agree with the
checked placement used by the concrete MBQC prover. -/
theorem physicalPlacement_active {n : ℕ} (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (reference : Fin (r*r*9) ↪ Fin n) (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j)
    (data : ℕ) (fit : data+mbqcVertexCount copies ≤ n) (hDest : ∀ i, (destination i).val = data+i.val) :
    let m := mbqcVertexCount copies
    let part := mbqcSplitPlacement (n := width r copies) m (r*r*9) (r*r*9+r*r) (by omega) (by unfold width work; omega)
    part.trans (physicalPlacement copies reference destination clear) = mbqcSplitPlacement m data n fit (Nat.le_refl _) := by
  intro m part
  let E := physicalPlacement copies reference destination clear
  apply Function.Embedding.ext
  intro i
  induction i using Fin.addCases with
  | left j =>
    have he : part (Fin.castAdd (m*7) j) =
        Fin.cast (by unfold width work; omega) (Fin.castAdd (m*7) (Fin.natAdd (r*r*9) (Fin.castLE hM j))) := by
      apply Fin.ext
      rw [mbqcSplitPlacement_val]
      simp only [Fin.val_castAdd,if_pos j.isLt,Fin.val_cast,Fin.val_natAdd,Fin.val_castLE]
    change E (part (Fin.castAdd (m*7) j)) = _
    rw [he,physicalPlacement_destination]
    apply Fin.ext
    rw [mbqcSplitPlacement_val]
    simp only [Fin.val_castAdd,if_pos j.isLt,hDest,Fin.val_castLE]
  | right j =>
    have h : ¬ (Fin.natAdd m j).val < m := by simp
    have he : part (Fin.natAdd m j) = Fin.cast (by unfold width work; omega) (Fin.natAdd (r*r*9+r*r) j) := by
      apply Fin.ext
      rw [mbqcSplitPlacement_val,if_neg h]
      simp only [Fin.val_natAdd,Fin.val_cast,Nat.add_sub_cancel_left]
    change E (part (Fin.natAdd m j)) = _
    rw [he,physicalPlacement_work]
    apply Fin.ext
    rw [mbqcSplitPlacement_val,if_neg h]
    simp only [Fin.val_natAdd,Nat.add_sub_cancel_left]

theorem physicalPlacement_unoccupiedWork {n t : ℕ} (copies : List MBQCDimensions) (reference : Fin (r*r*9) ↪ Fin n)
    (destination : Fin (r*r) ↪ Fin n) (clear : ∀ i j, reference i ≠ destination j)
    (occupied : Fin t ↪ Fin n) (hDest : ∀ i, destination i ∉ Set.range occupied)
    (j : Fin (work r copies)) :
    physicalPlacement copies reference destination clear (Fin.natAdd (r*r*9) j) ∉
      Set.range (occupied.trans (Fin.castLEEmb (Nat.le_add_right n (mbqcVertexCount copies*7)))) := by
  induction j using Fin.addCases with
  | left i =>
    have he : Fin.natAdd (r*r*9) (Fin.castAdd (mbqcVertexCount copies*7) i) =
        Fin.cast (by omega) (Fin.castAdd (mbqcVertexCount copies*7) (Fin.natAdd (r*r*9) i)) := Fin.ext rfl
    rw [he,physicalPlacement_destination]
    rintro ⟨s,hs⟩
    exact hDest i ⟨s,Fin.ext (congrArg (fun u : Fin (n+mbqcVertexCount copies*7) => u.val) hs)⟩
  | right i =>
    have he : Fin.natAdd (r*r*9) (Fin.natAdd (r*r) i) =
        Fin.cast (by omega) (Fin.natAdd (r*r*9+r*r) i) := by
      apply Fin.ext
      simp only [Fin.val_natAdd,Fin.val_cast,Nat.add_assoc]
    rw [he,physicalPlacement_work]
    rintro ⟨s,hs⟩
    have hv := congrArg Fin.val hs
    change (occupied s).val = n+i.val at hv
    have hf := (occupied s).isLt
    omega

section Honest

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)] (d : HonestRSPSchedule r)

private theorem cvqcPrivate14_destination_fits (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) :
    routedComputationBase A d+r*r ≤ d.tag.width A := by
  have h : d.attempts*d.tag.stride + mbqcVertexCount [(r*r,1)] ≤ d.tag.pipeline.data := by
    simpa only [mbqcVertexCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,MBQCDimensions.vertices,Nat.one_mul,Nat.add_zero] using hFull
  simpa only [mbqcVertexCount,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,MBQCDimensions.vertices,Nat.one_mul,Nat.add_zero]
    using routedComputationBase_fits A d [(r*r,1)] h

def honestDestination (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) : Fin (r*r) ↪ Fin (d.tag.width A) :=
  wireOffset (routedComputationBase A d) (cvqcPrivate14_destination_fits A d hFull)

private theorem cvqcPrivate14_attemptWire_below_destination (i : Fin d.attempts) (j : Fin d.attempt.n) :
    (d.attemptWire A i j).val < routedComputationBase A d := by
  change d.tag.pipeline.compilerWidth A+d.tag.stride*i.val+j.val < d.tag.pipeline.compilerWidth A+d.attempts*d.tag.stride
  have hi := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt i.isLt)
  rw [Nat.mul_succ,Nat.mul_comm d.tag.stride d.attempts] at hi
  have hLocal := d.attemptFits
  have hj := j.isLt
  omega

theorem honestDestination_unoccupied (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) (i : Fin (r*r)) :
    honestDestination A d hFull i ∉ Set.range (d.allAttemptWires A) := by
  rintro ⟨q,h⟩
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective q
  simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] at h
  have hValue := congrArg Fin.val h
  change (d.attemptWire A j k).val = routedComputationBase A d+i.val at hValue
  exact (Nat.not_lt_of_ge ((Nat.le_add_right (routedComputationBase A d) i.val).trans_eq hValue.symm))
    (cvqcPrivate14_attemptWire_below_destination A d j k)

variable [NeZero r]

private theorem cvqcPrivate14_honestReferences_disjoint (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : ∀ i j,
    rspTagReferenceBank r (d.attemptReferences A) keep i ≠ honestDestination A d hFull j := by
  intro i j he
  obtain ⟨⟨v,k⟩,rfl⟩ := (rspTagReferenceOrder r).surjective i
  rw [rspTagReferenceBank_at] at he
  apply honestDestination_unoccupied A d hFull j
  refine ⟨finProdFinEquiv (keep v,d.reference k),?_⟩
  simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  exact he

/-- The concrete physical embedding chooses the exact chronological
attempt references, the interpreter's public routed output bank, and
the prover's appended scratch suffix. -/
def honestPlacement (copies : List MBQCDimensions) (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : Fin (width r copies) ↪ Fin (d.tag.width A+mbqcVertexCount copies*7) :=
  physicalPlacement copies (rspTagReferenceBank r (d.attemptReferences A) keep) (honestDestination A d hFull)
    (cvqcPrivate14_honestReferences_disjoint A d hFull keep)

/-- The compact canonical active coordinates agree with their literal
placement in the original routed data bank and appended workspace. -/
theorem honestPlacement_compact (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let m := mbqcVertexCount copies
    let small := mbqcSplitPlacement (n := width r copies) m (r*r*9) (r*r*9+r*r)
      (Nat.add_le_add_left hM _) (by unfold width work; omega)
    let fit := routedComputationBase_fits A d copies ((Nat.add_le_add_left hM _).trans hFull)
    small.trans (honestPlacement A d copies hFull keep) =
      mbqcSplitPlacement m (routedComputationBase A d) (d.tag.width A) fit le_rfl := by
  intro m small fit
  exact physicalPlacement_active copies hM (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (cvqcPrivate14_honestReferences_disjoint A d hFull keep)
    (routedComputationBase A d) fit (fun _ => rfl)

private theorem cvqcPrivate14_honestTag_disjoint (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (p : Fin d.attempts × Fin 9) (v : RSPTagVertex r) :
    d.attemptReferences A p ≠ honestDestination A d hFull (rspTagVertexOrder r v) := by
  intro h
  apply honestDestination_unoccupied A d hFull (rspTagVertexOrder r v)
  refine ⟨finProdFinEquiv (p.1,d.reference p.2),?_⟩
  simp only [HonestRSPSchedule.allAttemptWires,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
  exact h

def honestLiteralTag (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : RoundStep (d.tag.width A) :=
  rspTagRoutedStep (d.attemptReferences A) keep ((rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull))
    (cvqcPrivate14_honestTag_disjoint A d hFull)

/-- The canonical first step placed on the concrete honest schedule uses
the exact original nine-wire attempt references, decoded chronological
selection, and routed output locations. -/
theorem honestPlacement_tag (copies : List MBQCDimensions) (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) (mbqcVertexCount copies*7))
    let out := (rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull)
    let literal := rspTagRoutedStep (d.attemptReferences A) keep out (cvqcPrivate14_honestTag_disjoint A d hFull)
    remapStep (honestPlacement A d copies hFull keep) (tag r copies) = remapStep lift literal := by
  intro lift out literal
  let E := honestPlacement A d copies hFull keep
  let source := rspTagReferenceBank r (d.attemptReferences A) keep
  let dest := honestDestination A d hFull
  let clear := cvqcPrivate14_honestReferences_disjoint A d hFull keep
  have hOut : (output r copies).trans E = out.trans lift := by
    apply Function.Embedding.ext
    intro v
    exact physicalPlacement_destination copies source dest clear (rspTagVertexOrder r v)
  have hWire (v : RSPTagVertex r) (j : Fin 9) :
      ((original r copies).trans E) (rspTagVertexOrder r v,j) = (d.attemptReferences A).trans lift (keep v,j) := by
    calc
      _ = lift (source (rspTagReferenceOrder r (v,j))) :=
        physicalPlacement_reference copies source dest clear (rspTagReferenceOrder r (v,j))
      _ = _ := congrArg lift (rspTagReferenceBank_at r (d.attemptReferences A) keep v j)
  change remapStep E (tag r copies) = remapStep lift (rspTagRoutedStep (d.attemptReferences A) keep out (cvqcPrivate14_honestTag_disjoint A d hFull))
  unfold tag
  rw [rspTagRoutedStep_remap]
  exact (rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOut _ _ hWire).trans
    (rspTagRoutedStep_remap lift (d.attemptReferences A) keep out (cvqcPrivate14_honestTag_disjoint A d hFull)).symm

private theorem cvqcPrivate14_honestDataTag_disjoint (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (p : Fin d.attempts × Fin 9) (v : RSPTagVertex r) :
    d.tag.attemptBank d.attempts d.bankFits d.dataFits p ≠
      wireOffset (d.attempts*d.tag.stride) hFull (rspTagVertexOrder r v) := by
  intro he
  have h := congrArg Fin.val he
  change d.tag.stride*p.1.val+d.tag.base+p.2.val = d.attempts*d.tag.stride+(rspTagVertexOrder r v).val at h
  have hBefore := Nat.mul_le_mul_left d.tag.stride (Nat.succ_le_of_lt p.1.isLt)
  rw [Nat.mul_succ,Nat.mul_comm d.tag.stride d.attempts] at hBefore
  have hFit := d.bankFits
  have hPort := p.2.isLt
  omega

/-- The literal native program on the actual shared interpreter data
bank, with the concrete schedule's chronological attempt selection. -/
def honestDataTag (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) : RoundStep d.tag.pipeline.data :=
  rspTagRoutedStep (d.tag.attemptBank d.attempts d.bankFits d.dataFits) keep
    ((rspTagVertexOrder r).toEmbedding.trans (wireOffset (d.attempts*d.tag.stride) hFull)) (cvqcPrivate14_honestDataTag_disjoint d hFull)

/-- The routed word on the interpreter data registers embeds as the
same literal physical step used by the canonical continuation. -/
theorem honestDataTag_embed (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let e := dataWire (d.tag.pipeline.layout A)
    let step := honestDataTag d hFull keep
    (⟨[],Steane.embedCircuit e step.circ,step.outW.map e⟩ : RoundStep (d.tag.width A)) =
      rspTagRoutedStep (d.attemptReferences A) keep ((rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull))
        (cvqcPrivate14_honestTag_disjoint A d hFull) := by
  intro e step
  let bank := d.tag.attemptBank d.attempts d.bankFits d.dataFits
  let out := (rspTagVertexOrder r).toEmbedding.trans (wireOffset (d.attempts*d.tag.stride) hFull)
  have hOut : out.trans e = (rspTagVertexOrder r).toEmbedding.trans (honestDestination A d hFull) := by
    apply Function.Embedding.ext
    intro v
    apply Fin.ext
    change d.tag.pipeline.compilerWidth A+(d.attempts*d.tag.stride+(rspTagVertexOrder r v).val) =
      d.tag.pipeline.compilerWidth A+d.attempts*d.tag.stride+(rspTagVertexOrder r v).val
    omega
  have hWire (v : RSPTagVertex r) (j : Fin 9) : (bank.trans e) (keep v,j) = d.attemptReferences A (keep v,j) :=
    (d.attemptWire_reference A (keep v) j).symm
  exact (rspTagRoutedStep_embed e bank keep out (cvqcPrivate14_honestDataTag_disjoint d hFull)).symm.trans
    (rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOut _ _ hWire)

/-- The complete placed canonical retained word agrees with the
literal physical Bell interpreter program and every native MBQC step. -/
theorem honestPlacement_steps (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data) (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let m := mbqcVertexCount copies
    let n := d.tag.width A
    let lift := Fin.castLEEmb (Nat.le_add_right n (m*7))
    let data := routedComputationBase A d
    let fit := routedComputationBase_fits A d copies (Nat.le_trans (Nat.add_le_add_left hM _) hFull)
    let placed := placedMBQCSteps (n := n+m*7) data n copies fit le_rfl
    (steps r copies hM).map (remapStep (honestPlacement A d copies hFull keep)) =
      remapStep lift (honestLiteralTag A d hFull keep) :: (placed.1 ++ placed.2) := by
  intro m n lift data fit placed
  let E := honestPlacement A d copies hFull keep
  have hApart : ∀ a b, ((original r copies).trans E) a ≠ ((output r copies).trans E) b := by
    intro a b he
    have hEq := E.injective he
    have hValue := congrArg Fin.val hEq
    have hIdx := (finProdFinEquiv a).isLt
    change (finProdFinEquiv a).val = r*r*9+(rspTagVertexOrder r b).val at hValue
    omega
  have hActive := physicalPlacement_active copies hM (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (cvqcPrivate14_honestReferences_disjoint A d hFull keep) data fit (fun _ => rfl)
  have hMapped := canonicalMBQC_steps_remap copies hM E data n fit (Nat.le_refl _) hApart hActive
  have hTail := (List.cons.inj hMapped).2
  change remapStep E (tag r copies) :: ((tail copies hM).1 ++ (tail copies hM).2).map (remapStep E) = _
  rw [hTail]
  exact congrArg (· :: (placed.1 ++ placed.2)) (honestPlacement_tag A d copies hFull keep)

private theorem cvqcPrivate14_honestPlacement_sourceSplit (copies : List MBQCDimensions)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (keep : RSPTagVertex r ↪ Fin d.attempts) :
    let E := honestPlacement A d copies hFull keep
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) (mbqcVertexCount copies*7))
    (Fin.castLEEmb (Nat.le_add_right (r*r*9) (work r copies))).trans E =
      (rspTagReferenceBank r (d.attemptReferences A) keep).trans lift ∧
    ∀ j : Fin (work r copies), E (Fin.natAdd (r*r*9) j) ∉ Set.range ((d.allAttemptWires A).trans lift) := by
  intro E lift
  refine ⟨?_,physicalPlacement_unoccupiedWork copies (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (cvqcPrivate14_honestReferences_disjoint A d hFull keep)
    (d.allAttemptWires A) (honestDestination_unoccupied A d hFull)⟩
  apply Function.Embedding.ext
  intro i
  exact physicalPlacement_reference copies (rspTagReferenceBank r (d.attemptReferences A) keep)
    (honestDestination A d hFull) (cvqcPrivate14_honestReferences_disjoint A d hFull keep) i

/-- On the real honest attempt state, the concrete canonical placement
has exactly the selected source effect and the unselected Born factors. -/
theorem honestPlacement_mass (copies : List MBQCDimensions) (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (T : RetainedContinuation r (work r copies)) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (keep : RSPTagVertex r ↪ Fin d.attempts) (states : Fin d.attempts → QState d.attempt.n) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P := remapProver ⟨width r copies,T.steps⟩ (honestPlacement A d copies hFull keep)
    runFrom (party (T.next axes labels) (T.accept axes labels)) P (some [true]) 0 T.steps.length T.startTranscript
      (appendZeroState (d.bankState A states) (mbqcVertexCount copies*7)) =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (T.effect log) (d.retainedProduct keep states s)).re := by
  intro axes labels P
  let E := honestPlacement A d copies hFull keep
  obtain ⟨hRef,hWork⟩ := cvqcPrivate14_honestPlacement_sourceSplit A d copies hFull keep
  exact d.bankState_retainedContinuationMass_append A T log hKeep keep states E hRef hWork

/-- A terminal output effect after the placed Bell and copy circuit
evaluates on the same retained source fibers as the finite analytic
effect, with one Born factor per unselected attempt. -/
theorem honestPlacement_outputEffect {m : ℕ} (copies : List MBQCDimensions)
    (hFull : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data)
    (T : RetainedContinuation r (work r copies)) (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length)
    (keep : RSPTagVertex r ↪ Fin d.attempts) (states : Fin d.attempts → QState d.attempt.n)
    (active : Fin m ↪ Fin (width r copies))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ) :
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let P : Prover := ⟨width r copies,T.steps⟩
    let E := honestPlacement A d copies hFull keep
    let final (tr : Transcript) := if T.accept axes labels tr then liftReferenceEffect active (finish axes labels tr) else 0
    (quad (adaptiveTerminalEffect (remapProver P E) (T.next axes labels)
      (fun tr => liftReferenceEffect E (final tr)) 0 T.steps.length T.startTranscript)
      (appendZeroState (d.bankState A states) (mbqcVertexCount copies*7))).re =
      (∏ i : Outside keep, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex r → d.AttemptSpectator,
          (quad (T.effectWithFinal active finish log) (d.retainedProduct keep states s)).re := by
  intro axes labels P E final
  let ψ := appendZeroState (d.bankState A states) (mbqcVertexCount copies*7)
  let M := adaptiveTerminalEffect P (T.next axes labels) final 0 T.steps.length T.startTranscript
  obtain ⟨hRef,hWork⟩ := cvqcPrivate14_honestPlacement_sourceSplit A d copies hFull keep
  have hPlaced := adaptiveTerminalEffect_placedTail_marginal P E [] (T.next axes labels) final 0
    T.steps.length T.startTranscript ψ
  have hMass := d.bankState_retainedTrace_append A keep states E hRef hWork M
  have hEffect : T.effectWithFinal active finish log =
      (zeroAppendMatrix (r*r*9) (work r copies))ᴴ * M * zeroAppendMatrix (r*r*9) (work r copies) := by
    unfold RetainedContinuation.effectWithFinal
    rw [dif_pos hKeep]
  rw [hEffect]
  exact hPlaced.trans hMass

end Honest

end

end QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFreshPrefixPaths


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement NativeRoundSerializer
open scoped Classical

noncomputable section

/-- Expand the literal initial attempt paths on the original core even
when the actual prover has a fresh suffix and a later continuation.
The branch carries the same raw transcript and original state lifted
into the larger prover's workspace. -/
theorem runFrom_prefix_paths_appendZero (P : Prover) (scratch : ℕ)
    (steps : List (RoundStep (P.n+scratch)))
    (next : Transcript → Str) (accept : Transcript → Bool) (message : ℕ → Str) (cutoff : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (hProgram : ∀ j < cutoff,
      steps[j]? = P.steps[j]?.map (remapStep (Fin.castLEEmb (Nat.le_add_right P.n scratch))))
    (i k remaining : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i+k ≤ cutoff) (ψ : QState P.n) :
    let Q : Prover := ⟨P.n+scratch,steps⟩
    let lift (u : QState P.n) : QState Q.n := appendZeroState u scratch
    runFrom (party next accept) Q (some [true]) i (k+remaining) tr (lift ψ) =
      ∑ a : Path P i k, runFrom (party next accept) Q (some [true]) (i+k) remaining
        (tr ++ pathTranscript P message i k a) (lift (pathState P message i k a ψ)) := by
  intro Q lift
  let e := Fin.castLEEmb (Nat.le_add_right P.n scratch)
  have hLift (s : RoundStep P.n) (msg : Str) (a : Qubits s.outW.length) (u : QState P.n) :
      response (some (remapStep e s)) msg (lift u) (outcomeRemap e s a) = lift (response (some s) msg u a) :=
    remapStep_reply_appendZero scratch s msg a u
  induction k generalizing i tr ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (party next accept) Q (some [true]) (i+0) remaining (tr ++ []) (lift ψ)
    simp
  | succ k ih =>
    have hNext : next tr = message i := (hFixed tr (by omega)).trans (congrArg message hLen)
    have hProg : Q.steps[i]? = P.steps[i]?.map (remapStep e) := hProgram i (by omega)
    rw [show k+1+remaining = (k+remaining)+1 by omega]
    let f (msg raw : Str) (u : QState Q.n) := runFrom (party next accept) Q (some [true]) (i+1) (k+remaining)
      (tr ++ [(msg,raw)]) u
    have hCoin (x : ℝ) : (∑ _ : Qubits 0, x) = x := by simp
    change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match Q.steps[i]? with
      | none => f (next tr) [] (lift ψ)
      | some s => ∑ a : Qubits s.outW.length, f (next tr) (List.ofFn a)
          (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) (lift ψ))))) = _
    simp only [pow_zero,inv_one,one_mul,hCoin,hProg,hNext]
    trans (∑ a : Outcome P.steps[i]?, f (message i) (reply P.steps[i]? a) (lift (response P.steps[i]? (message i) ψ a)))
    · generalize h : P.steps[i]? = s
      cases s with
      | none =>
        change f (message i) [] (lift ψ) = ∑ _ : Unit, f (message i) [] (lift ψ)
        simp
      | some s =>
        let b := outcomeRemap e s
        let term (a : Qubits (remapStep e s).outW.length) :=
          f (message i) (List.ofFn a) (response (some (remapStep e s)) (message i) (lift ψ) a)
        change (∑ a, term a) = _
        rw [← b.sum_comp term]
        apply Finset.sum_congr rfl
        intro a _
        change f (message i) (List.ofFn (b a)) (response (some (remapStep e s)) (message i) (lift ψ) (b a)) =
          f (message i) (List.ofFn a) (lift (response (some s) (message i) ψ a))
        rw [outcomeRemap_word e s a,hLift s (message i) a ψ]
    · change _ = ∑ a : Outcome P.steps[i]? × Path P (i+1) k,
        runFrom (party next accept) Q (some [true]) (i+(k+1)) remaining
          (tr ++ ((message i,reply P.steps[i]? a.1) :: pathTranscript P message (i+1) k a.2))
          (lift (pathState P message (i+1) k a.2 (response P.steps[i]? (message i) ψ a.1)))
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      have hLen' : (tr ++ [(message i,reply P.steps[i]? a)]).length = i+1 := by simp [hLen]
      have h := ih (i+1) (tr ++ [(message i,reply P.steps[i]? a)]) hLen' (by omega)
        (response P.steps[i]? (message i) ψ a)
      simpa only [f,List.append_assoc,List.singleton_append,show i+1+k = i+(k+1) by omega] using h

end

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer BoundedStackExecution Turing
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

theorem appendZeroState_zeroState (n scratch : ℕ) : appendZeroState (zeroState n) scratch = zeroState (n+scratch) := by
  funext x
  have hParts : x ∘ Fin.castAdd scratch = (fun _ => false) ∧ x ∘ Fin.natAdd n = (fun _ => false) ↔ x = (fun _ => false) := by
    constructor
    · rintro ⟨hL,hR⟩
      funext j
      induction j using Fin.addCases
      · exact congrFun hL _
      · exact congrFun hR _
    · intro h
      rw [h]
      exact ⟨rfl,rfl⟩
  unfold appendZeroState zeroState
  by_cases h : x = fun _ => false
  · rw [if_pos h,if_pos ((hParts.mpr h).1),if_pos ((hParts.mpr h).2),mul_one]
  · rw [if_neg h]
    by_cases hFirst : x ∘ Fin.castAdd scratch = fun _ => false
    · rw [if_pos hFirst,if_neg (fun hSecond => h (hParts.mp ⟨hFirst,hSecond⟩)),mul_zero]
    · rw [if_neg hFirst,zero_mul]

/-- The full QPT preparation prover has exactly the original source
prefix path expansion. Later MBQC rounds start on the corresponding
branches with all added workspace qubits still at zero. -/
theorem runFrom_appendPlacedMBQC_prefix (P : Prover) (data : ℕ) (copies : List MBQCDimensions)
    (fit : data+mbqcVertexCount copies ≤ P.n) (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (cutoff : ℕ) (hLength : cutoff ≤ P.steps.length)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (i k remaining : ℕ) (tr : Transcript) (hLen : tr.length = i) (hCut : i+k ≤ cutoff) (ψ : QState P.n) :
    let Q := appendPlacedMBQC P data copies fit
    let scratch := mbqcVertexCount copies*7
    runFrom (party next accept) Q (some [true]) i (k+remaining) tr (appendZeroState ψ scratch) =
      ∑ a : Path P i k, runFrom (party next accept) Q (some [true]) (i+k) remaining
        (tr ++ pathTranscript P message i k a) (appendZeroState (pathState P message i k a ψ) scratch) := by
  intro Q scratch
  refine runFrom_prefix_paths_appendZero P scratch Q.steps next accept message cutoff hFixed ?_ i k remaining tr hLen hCut ψ
  intro j hj
  change (P.steps.map (remapStep (Fin.castLEEmb (Nat.le_add_right P.n scratch))) ++ _)[j]? = _
  have hJ : j < P.steps.length := hj.trans_le hLength
  rw [List.getElem?_append_left (by simpa only [List.length_map] using hJ),List.getElem?_map]

/-- Expand the actual full honest preparation prover into its original
source outcomes. The following routed tag and MBQC stage receives each
real fixed-tape attempt product with the same raw transcript. -/
theorem HonestRSPSchedule.routedMBQC_prefix_outcomes {r : ℕ} (A : TM2ComputableAux Bool Bool)
    [∀ k, Fintype (A.tm.Γ k)] (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data)
    (next : Transcript → Str) (accept : Transcript → Bool) (message : ℕ → Str)
    (hFixed : ∀ tr : Transcript, tr.length < 2*d.attempts → next tr = message tr.length) (remaining : ℕ) :
    let P := d.prover A
    let Q := routedSourceMBQCProver A d copies hData
    let scratch := mbqcVertexCount copies*7
    runParty (party next accept) Q (2*d.attempts+remaining) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let tr := pathTranscript P message 0 (2*d.attempts) (d.sourcePaths A a)
        let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
        runFrom (party next accept) Q (some [true]) (2*d.attempts) remaining tr
          (appendZeroState (d.bankState A states) scratch) := by
  intro P Q scratch
  let N := d.attempts
  have hLen : 2*N ≤ P.steps.length := by
    change 2*N ≤ (d.sourceSteps A ++ [d.tag.step A]).length
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    exact Nat.le_add_right _ _
  let f (path : Path P 0 (2*N)) := runFrom (party next accept) Q (some [true]) (2*N) remaining
    (pathTranscript P message 0 (2*N) path) (appendZeroState (pathState P message 0 (2*N) path (zeroState P.n)) scratch)
  let fit : routedComputationBase A d+mbqcVertexCount copies ≤ P.n := routedComputationBase_fits A d copies hData
  have hRun := runFrom_appendPlacedMBQC_prefix P (routedComputationBase A d) copies fit
    next accept message (2*N) hLen hFixed 0 (2*N) remaining [] rfl (Nat.zero_add _ ▸ le_rfl) (zeroState P.n)
  change runFrom (party next accept) Q (some [true]) 0 (2*N+remaining) [] (zeroState Q.n) = _
  have hInit : zeroState Q.n = appendZeroState (zeroState P.n) scratch := (appendZeroState_zeroState P.n scratch).symm
  rw [hInit]
  have hSum : runFrom (party next accept) Q (some [true]) 0 (2*N+remaining) [] (appendZeroState (zeroState P.n) scratch) = ∑ a, f a := by
    dsimp only [Q,f,scratch,routedSourceMBQCProver]
    simpa only [Nat.zero_add,List.nil_append] using hRun
  rw [hSum,← (d.sourcePaths A).sum_comp f]
  apply Finset.sum_congr rfl
  intro a _
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  have hState : pathState P message 0 (2*N) (d.sourcePaths A a) (zeroState P.n) = d.bankState A states := by
    have hStart : zeroState P.n = d.bankState A (fun _ => zeroState d.attempt.n) := (d.bankState_zero A).symm
    rw [hStart]
    change pathState (d.prover A) message (2*0) (2*N)
      (d.sourcePath A a 0 N (by omega)) (d.bankState A (fun _ => zeroState d.attempt.n)) = _
    have h := d.sourcePath_state A message a 0 N (by omega) (fun _ => zeroState d.attempt.n)
    refine h.trans ?_
    apply congrArg (d.bankState A)
    funext i
    have hi : 0 ≤ i.val ∧ i.val < 0+N := by simpa only [Nat.zero_le,Nat.zero_add,true_and,N] using i.isLt
    rw [if_pos hi]
  change f (d.sourcePaths A a) = _
  unfold f
  rw [hState]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif.HNTest

open QAlgorithms.Complexity

/-- After the literal Bell answer, the front's source flag is exactly
the original counter decision and the private tag comparison. -/
theorem rspVerifierAccepted_appendBell {r : ℕ} [NeZero r] (S : QFHEScheme) (κ L bits C₀ d : ℕ)
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) (tag : Str)
    (hLen : raw.length = 2*rspAttemptCount C₀ modes.length d) :
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
    rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw ++ [tag]) =
      (rspAttemptChecks C₀ d modes.length log && rspTagReplyAccepted r log tag) := by
  intro log
  let N := rspAttemptCount C₀ modes.length d
  have hTake : (raw ++ [tag]).take (2*N) = raw := by rw [← hLen,List.take_append_length]
  have hTag : (raw ++ [tag]).getD (2*N) [] = tag := by
    rw [← hLen,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hFull : (raw ++ [tag]).length = 2*N+1 := by rw [List.length_append,List.length_singleton,hLen]
  unfold rspVerifierAccepted
  change (decide ((raw ++ [tag]).length = 2*N+1) &&
    rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[tag]).take (2*N))) &&
    rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[tag]).take (2*N)))
      ((raw++[tag]).getD (2*N) [])) = _
  simp only [hFull,decide_true,Bool.true_and,hTake,hTag]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentForcedCompiler


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

/-- The two separate axis fields stay private. The first generates the
intended retained label, and the second supplies the auxiliary request
for a forced family only. -/
def independentMarkedPreparationCodeInput (mode : RSPComputationMode) (equator : Fin 4)
    (choice : Fin 21) {bits : ℕ} (original fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [unary (markedModeIndex (mode,equator)).val,
    tup [unary choice.val,tup [List.ofFn original,List.ofFn fresh]]]

private theorem cvqcPrivate16_independentMarkedReadout_fixed_polytime (mode : RSPComputationMode) (equator : Fin 4)
    (choice : Fin 21) (read : SourceAxisRequest → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        let W := rspPreparationAxes mode equator (sampleRSPTagAxes bits original)
        f (tup [List.ofFn original,List.ofFn fresh]) =
          read (independentMarkedAxes choice W (sampleRSPTagAxes bits fresh)) := by
  obtain ⟨left, hLeft, hL⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨right, hRight, hR⟩ := tupField_polytime (1 : Fin 2)
  have hOriginal : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        f (tup [List.ofFn original,List.ofFn fresh]) =
          read (rspPreparationAxes mode equator (sampleRSPTagAxes bits original)) := by
    obtain ⟨f, hf, he⟩ := rspPreparationReadout_polytime mode equator read
    refine ⟨f ∘ left, hf.comp hLeft, ?_⟩
    intro bits original fresh
    have hRead : left (tup [List.ofFn original,List.ofFn fresh]) = List.ofFn original :=
      hL ![List.ofFn original,List.ofFn fresh]
    rw [Function.comp_apply,hRead,he]
  refine Fin.cases ?_ (Fin.cases ?_ (fun i : Fin 19 => ?_)) choice
  · exact hOriginal
  · exact hOriginal
  · obtain ⟨f, hf, he⟩ := independentForcedAxes_readout_polytime i read
    refine ⟨f ∘ right, hf.comp hRight, ?_⟩
    intro bits original fresh
    have hRead : right (tup [List.ofFn original,List.ofFn fresh]) = List.ofFn fresh :=
      hR ![List.ofFn original,List.ofFn fresh]
    rw [Function.comp_apply,hRead,he]
    rfl

/-- The selected inner axes support any bounded-stack readout, including
the exact plaintext and the exact G/B diagnosis axes. -/
theorem independentMarkedReadout_polytime (read : Fin 21 → SourceAxisRequest → Str) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (mode : RSPComputationMode) (equator : Fin 4)
      (choice : Fin 21) (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        let W := rspPreparationAxes mode equator (sampleRSPTagAxes bits original)
        f (independentMarkedPreparationCodeInput mode equator choice original fresh) =
          read choice (independentMarkedAxes choice W (sampleRSPTagAxes bits fresh)) := by
  choose row hRow hR using (fun (j : Fin 8) (c : Fin 21) =>
    cvqcPrivate16_independentMarkedReadout_fixed_polytime (markedModeIndex.symm j).1 (markedModeIndex.symm j).2 c (read c))
  choose branch hBranch hB using (fun j : Fin 8 => finiteProgramChoice_polytime (row j) (hRow j))
  obtain ⟨run, hRun, hr⟩ := finiteProgramChoice_polytime branch hBranch
  refine ⟨run,hRun,?_⟩
  intro mode equator choice bits original fresh
  rw [independentMarkedPreparationCodeInput,hr,hB,hR]
  simp only [Equiv.symm_apply_apply]

/-- One uniform two-field program emits the exact framed question and
the matching native axis code, so encryption and diagnosis cannot
disagree on which fresh axes were used. -/
theorem independentMarkedPreparationCodes_polytime (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ (mode : RSPComputationMode) (equator : Fin 4)
      (choice : Fin 21) (bits : ℕ) (original fresh : Qubits (tagSampleBits bits)),
        let W := rspPreparationAxes mode equator (sampleRSPTagAxes bits original)
        let a := sampleRSPTagAxes bits fresh
        let q := independentMarkedQuestion reference choice W a
        f (independentMarkedPreparationCodeInput mode equator choice original fresh) =
          tup [q.fixedCode (Question.frameWidth 9),markedDefectAxesCode (independentMarkedAxes choice W a)] := by
  let read (c : Fin 21) (axes : SourceAxisRequest) :=
    tup [(if c = 1 then reference else preparationQuestion 9 axes).fixedCode (Question.frameWidth 9),
      markedDefectAxesCode axes]
  exact independentMarkedReadout_polytime read

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedDefectPayload


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFiniteChoice

/-- Payload of the native G/B record. The active bit is placed separately
by the stopped marking controller. -/
def markedDefectPayload (s : DefectSetting) : Str := markedDefectAxesCode s.1 ++ List.ofFn s.2

def markedDefectPayloadIndex : ((Fin 9 × Fin 3) ⊕ Fin 9) ≃ Fin 36 :=
  (Equiv.sumCongr markedDefectAxisIndex (Equiv.refl (Fin 9))).trans finSumFinEquiv

theorem markedDefectPayload_read (s : DefectSetting) (i : (Fin 9 × Fin 3) ⊕ Fin 9) :
    (markedDefectPayload s).getD (markedDefectPayloadIndex i).val false = defectRecordBit s (.inr i) := by
  rcases i with ⟨j,k⟩ | j
  · have hIndex : (markedDefectPayloadIndex (.inl (j,k))).val = (markedDefectAxisIndex (j,k)).val := rfl
    have hFirst : (markedDefectAxisIndex (j,k)).val < (markedDefectAxesCode s.1).length := by
      simpa only [markedDefectAxesCode, List.length_ofFn] using (markedDefectAxisIndex (j,k)).isLt
    have hBoth : (markedDefectAxisIndex (j,k)).val < (markedDefectPayload s).length := by
      rw [markedDefectPayload, List.length_append]
      omega
    dsimp only [markedDefectPayload] at hBoth ⊢
    rw [hIndex, List.getD_eq_getElem _ _ hBoth, List.getElem_append_left hFirst]
    rw [← List.getD_eq_getElem _ false hFirst, markedDefectAxesCode_read]
    rfl
  · have hIndex : (markedDefectPayloadIndex (.inr j)).val = 27 + j.val := rfl
    have hLen : (markedDefectAxesCode s.1).length = 27 := List.length_ofFn
    have hBoth : 27 + j.val < (markedDefectPayload s).length := by
      rw [markedDefectPayload, List.length_append, hLen, List.length_ofFn]
      omega
    dsimp only [markedDefectPayload] at hBoth ⊢
    rw [hIndex, List.getD_eq_getElem _ _ hBoth, List.getElem_append_right (by rw [hLen]; omega)]
    simp only [hLen, Nat.add_sub_cancel_left, List.getElem_ofFn, Fin.eta, defectRecordBit]

def markedDefectPayloadBits (s : DefectSetting) : Qubits 36 :=
  fun j => defectRecordBit s (.inr (markedDefectPayloadIndex.symm j))

theorem markedDefectPayload_eq_ofFn (s : DefectSetting) : markedDefectPayload s = List.ofFn (markedDefectPayloadBits s) := by
  have hLength : (markedDefectPayload s).length = 36 := by
    simp [markedDefectPayload, markedDefectAxesCode]
  apply List.ext_getElem
  · simp only [hLength, List.length_ofFn]
  · intro j hj hk
    let i : Fin 36 := ⟨j, hLength ▸ hj⟩
    rw [List.getElem_ofFn]
    change (markedDefectPayload s)[j] = markedDefectPayloadBits s i
    have h := markedDefectPayload_read s (markedDefectPayloadIndex.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact (List.getD_eq_getElem (markedDefectPayload s) false hj).symm.trans h

/-- A uniform formatter produces the literal axes/label payload from the
actual marked first answer and the key/ciphertext of its selected request. -/
theorem rspMarkedIndexedDefectPayload_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (policy : SourceSubstitution SourceDefectFamily),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        rspIndexedChoice C₀ modes.length d coins i = true →
        let A := rspIndexedRequest C₀ d modes coins i
        let retained := (rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length i).length
        let actual := rspPreparationAxes (modes.getD retained .computational) (bitsEquivFin 2 (coins i).equatorial)
          (sampleRSPTagAxes bits (coins i).tags)
        let measured := markedPreparationAxes (markedPreparationChoice policy) actual
        let label := rspMarkedFirstLabel (sourceFirstDecoder code) A reference policy (coins i) raw
        f (tup [rspMarkedIndexedInput C₀ d κ L bits i modes tape policy, code, raw]) =
          markedDefectPayload (measured, markedDefectLabels label) := by
  obtain ⟨compile, hCompile, hc⟩ := rspMarkedIndexedDefectRecord_polytime hS reference
  obtain ⟨first, hFirst, h₀⟩ := tupField_polytime (0 : Fin 2)
  obtain ⟨second, hSecond, h₁⟩ := tupField_polytime (1 : Fin 2)
  refine ⟨fun w => first (compile w) ++ second (compile w), (hFirst.comp hCompile).append (hSecond.comp hCompile), ?_⟩
  intro C₀ d κ L bits i modes tape code raw policy hC hd hK coins hRequest A kept actual measured label
  dsimp only
  rw [hc C₀ d κ L bits i modes tape code raw policy hC hd hK hRequest]
  exact congrArg₂ List.append (h₀ ![markedDefectAxesCode measured, markedDefectLabelCode label])
    (h₁ ![markedDefectAxesCode measured, markedDefectLabelCode label])

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedIndexed


set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def independentMarkedIndexedInput (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (policy : SourceSubstitution SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape, unary (markedPreparationChoice policy).val, List.ofFn fresh]

def independentMarkedFirstQuestion (A : RSPAttemptRequest) (reference : Question 9)
    (policy : SourceSubstitution SourceDefectFamily) (fresh : Fin 8 → Axis) : Question 9 :=
  match A with
  | .test t => t.first
  | .prepare W => independentMarkedQuestion reference (markedPreparationChoice policy) W fresh

def independentMarkedDiagnosticAxes (A : RSPAttemptRequest) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) : Str :=
  match A with
  | .test _ => []
  | .prepare W => markedDefectAxesCode (independentMarkedAxes (markedPreparationChoice policy) W fresh)

theorem independentMarkedFirstQuestion_real (A : RSPAttemptRequest) (reference : Question 9)
    (fresh : Fin 8 → Axis) : independentMarkedFirstQuestion A reference .real fresh = A.first := by
  cases A <;> rfl

theorem independentMarkedFirstQuestion_ideal (W : SourceAxisRequest) (reference : Question 9)
    (fresh : Fin 8 → Axis) : independentMarkedFirstQuestion (.prepare W) reference .ideal fresh = reference := rfl

private theorem cvqcPrivate18_independentMarkedModeIndex_val (mode : RSPComputationMode) (c : Fin 4) :
    (markedModeIndex (mode,c)).val = 4 * mode.codeBit.toNat + c.val := by
  have h : (finTwoEquiv.symm mode.codeBit).val = mode.codeBit.toNat := by cases mode <;> rfl
  change c.val + 4 * (finTwoEquiv.symm mode.codeBit).val = _
  rw [h,Nat.add_comm]

/-- Per original attempt, emit the framed first question, its private
diagnosis axes, and the original second message. Tests do not consult
the new axis field. -/
theorem independentMarkedIndexedCodes_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let coins := fun j => rspAttemptCoinsAt S κ L bits j tape
        let A := rspIndexedRequest C₀ d modes coins i
        let a := sampleRSPTagAxes bits fresh
        f (independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh) =
          tup [tup [(independentMarkedFirstQuestion A reference policy a).fixedCode (Question.frameWidth 9),
            independentMarkedDiagnosticAxes A policy a], A.secondMessage] := by
  obtain ⟨codes, hCodes, hCode⟩ := rspIndexedRequestCodes_polytime hS
  obtain ⟨ordinal, hOrdinal, hOrd⟩ := rspIndexedCodeIndex_polytime hS
  obtain ⟨coins, hCoins, hCoin⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨prep, hPrep, hPrepare⟩ := independentMarkedPreparationCodes_polytime reference
  obtain ⟨isKeep, hIsKeep, hIs⟩ := min (constant 1) (argument (0 : Fin 1))
  obtain ⟨mode, hMode, hModeVal⟩ := sub (argument (0 : Fin 1)) (constant 1)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pairField hPairField hPF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨coinTag, hCoinTag, hTag⟩ := tupField_polytime (2 : Fin 6)
  let ordinary := codes ∘ field 0
  let ordinalInput := selfDelim ∘ ordinal ∘ field 0
  have hOrdinalInput : PolyTimeComputable ordinalInput :=
    StringTransducers.selfDelim_polytime.comp (hOrdinal.comp (hField 0))
  let branch := isKeep ∘ ordinalInput
  have hBranch : PolyTimeComputable branch := hIsKeep.comp hOrdinalInput
  let rawTags := coinTag ∘ coins ∘ pairField 0 ∘ field 0
  have hRawTags : PolyTimeComputable rawTags := hCoinTag.comp (hCoins.comp ((hPairField 0).comp (hField 0)))
  let kept (w : Str) := prep (tup [mode (ordinalInput w),tup [field 1 w,tup [rawTags w,field 2 w]]])
  have hKept : PolyTimeComputable kept :=
    hPrep.comp ((hMode.comp hOrdinalInput).tup2 ((hField 1).tup2 (hRawTags.tup2 (hField 2))))
  let empty : Str → Str := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hEmpty : PolyTimeComputable empty := StringTransducers.rewriteBits_polytime ..
  have hEmptyVal (w : Str) : empty w = [] := by simp [empty,StringTransducers.rewriteBits]
  let p : Fin 2 → Str → Str := fun b => if b = 0 then fun w => tup [pairField 0 (ordinary w),empty w] else kept
  have hP (i : Fin 2) : PolyTimeComputable (p i) := by
    unfold p
    split
    · exact ((hPairField 0).comp (hCodes.comp (hField 0))).tup2 hEmpty
    · exact hKept
  obtain ⟨choose, hChoose, hChosen⟩ := finiteProgramChoice_polytime p hP
  have hIdEq : StringTransducers.rewriteBits [] [] (fun b => [b]) = id := by
    funext w
    simp [StringTransducers.rewriteBits]
  have hId : PolyTimeComputable id := hIdEq ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => tup [choose (tup [branch w,w]),pairField 1 (ordinary w)],
    (hChoose.comp (hBranch.tup2 hId)).tup2 ((hPairField 1).comp (hCodes.comp (hField 0))), ?_⟩
  intro C₀ d κ L bits i modes tape policy fresh hC hd hK
  let cs := fun j => rspAttemptCoinsAt S κ L bits j tape
  let A := rspIndexedRequest C₀ d modes cs i
  let nKeep := (rspKeptIndices (rspIndexedChoice C₀ modes.length d cs) modes.length i).length
  let modeNow := modes.getD nKeep .computational
  let eqNow := bitsEquivFin 2 (cs i).equatorial
  let go := rspIndexedChoice C₀ modes.length d cs i
  let idx := (rspIndexedCodeIndex C₀ d modes cs i).val
  let source := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let packet := independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh
  let row := tup [rspReplayHeader C₀ modes.length d κ L bits tape, unary i]
  let j := markedPreparationChoice policy
  let a := sampleRSPTagAxes bits fresh
  let inputs : Fin 3 → Str := ![source,unary j.val,List.ofFn fresh]
  have hOld : field 0 packet = source := hF 0 inputs
  have hChoice : field 1 packet = unary j.val := hF 1 inputs
  have hFresh : field 2 packet = List.ofFn fresh := hF 2 inputs
  have hRow : pairField 0 source = row := hPF 0 ![row,rspModeWord modes]
  have hOldCodes : ordinary packet = tup [A.first.fixedCode (Question.frameWidth 9),A.secondMessage] := by
    change codes (field 0 packet) = _
    rw [hOld]
    exact hCode _ _ _ _ _ _ _ _ hC hd hK
  have hOrdinalEq : ordinalInput packet = input (![idx] : Fin 1 → ℕ) := by
    change selfDelim (ordinal (field 0 packet)) = _
    rw [hOld,hOrd _ _ _ _ _ _ _ _ hC hd hK]
    change selfDelim (unary idx) = _
    simp [input,tup]
  have hIdx : idx = if go then (markedModeIndex (modeNow,eqNow)).val + 1 else 0 := by
    change (rspRequestCodeIndex go modeNow eqNow).val = _
    rw [rspRequestCodeIndex_value,cvqcPrivate18_independentMarkedModeIndex_val]
    cases go
    · simp
    · simp
      omega
  have hBranchEq : branch packet = unary (finTwoEquiv.symm go).val := by
    change isKeep (ordinalInput packet) = _
    rw [hOrdinalEq,hIs]
    change unary (min 1 idx) = _
    rw [hIdx]
    cases go
    · rfl
    · have h : 1 ≤ (markedModeIndex (modeNow,eqNow)).val + 1 := by omega
      rw [if_pos rfl,min_eq_left h]
      rfl
  have hRaw : rawTags packet = List.ofFn (cs i).tags := by
    dsimp only [rawTags,Function.comp_apply]
    rw [hOld,hRow,hCoin C₀ modes.length d κ L bits i tape,RSPAttemptCoins.encode_fields]
    exact hTag (cs i).fields
  have hRequest : A = if go then .prepare (rspPreparationAxes modeNow eqNow (sampleRSPTagAxes bits (cs i).tags))
      else .test (sourceTrial (sampleSourceCoins (bits + 120) (cs i).test)) := rfl
  have hSecond : pairField 1 (ordinary packet) = A.secondMessage := by
    rw [hOldCodes]
    exact hPF 1 ![A.first.fixedCode (Question.frameWidth 9), A.secondMessage]
  change tup [choose (tup [branch packet,packet]),pairField 1 (ordinary packet)] = _
  rw [hBranchEq,hChosen,hSecond]
  apply congrArg (fun clause => tup [clause,A.secondMessage])
  change p (finTwoEquiv.symm go) packet = tup [(independentMarkedFirstQuestion A reference policy a).fixedCode _,
    independentMarkedDiagnosticAxes A policy a]
  by_cases hgo : go = true
  · rw [hRequest,if_pos hgo]
    have hModeEq : mode (ordinalInput packet) = unary (markedModeIndex (modeNow,eqNow)).val := by
      rw [hOrdinalEq,hModeVal]
      change unary (idx - 1) = _
      rw [hIdx,if_pos hgo,Nat.add_sub_cancel]
    rw [hgo]
    change kept packet = _
    dsimp only [kept]
    rw [hModeEq,hChoice,hRaw,hFresh]
    exact hPrepare modeNow eqNow j bits (cs i).tags fresh
  · have hg : go = false := Bool.eq_false_iff.mpr hgo
    rw [hg]
    change tup [pairField 0 (ordinary packet),empty packet] = _
    rw [hOldCodes,hEmptyVal]
    have hFirst : pairField 0 (tup [A.first.fixedCode (Question.frameWidth 9),A.secondMessage]) =
        A.first.fixedCode (Question.frameWidth 9) :=
      hPF 0 ![A.first.fixedCode (Question.frameWidth 9),A.secondMessage]
    rw [hFirst,hRequest,if_neg hgo]
    rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedTagHandoff


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable {r : ℕ} [NeZero r]

/-- After the same literal report word, the routed interpreter and its
native Bell and SWAP program have identical shared data density. The
formula holds for every report word, including words of the wrong length. -/
theorem rspRoutedTagBounds_rawResponse_marginal (stride : ℕ) (hCompiler : RoutedTagCompilerCorrect f)
    (base : ℕ) (log : RSPAttemptLog) (hStride : base+9 ≤ stride)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspRoutedTagBounds M r log.attempts stride base
    let E := rspRoutedTagEvalOnLog M r stride base log hStride hKeep hb hn
    let e := dataWire (d.pipeline.layout A)
    let literal : RoundStep (d.width A) := ⟨[],Steane.embedCircuit e E.circ,E.outW.map e⟩
    ∀ (ψ : QState (d.width A)), TagInterpreterReady (d.pipeline.compilerWires A) (fun _ => false) ψ →
    ∀ raw : Str,
      let φ := rawResponse (some (d.step A)) (rspVerifierTagMessage r log) raw ψ
      let χ := rawResponse (some literal) [] raw ψ
      referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ)) := by
  intro A d E e literal ψ hReady raw φ χ
  let w : List (Fin d.pipeline.data) := E.outW
  have hWidth : w.length = 8*r^2 :=
    rspRoutedTagEval_reportLength r _ _ _ _
  have hLiteralWidth : literal.outW.length = (d.step A).outW.length := by
    change (w.map e).length = _
    rw [List.length_map,hWidth,d.step_reportLength A]
  by_cases hLen : raw.length = (d.step A).outW.length
  · let report : Qubits (d.step A).outW.length := fun i => raw.get ⟨i.val,hLen.symm ▸ i.isLt⟩
    let reply : Qubits d.pipeline.reports := fun j => report (Fin.cast List.length_ofFn.symm j)
    have hReport : List.ofFn report = raw := by
      apply List.ext_getElem
      · rw [List.length_ofFn,hLen]
      · intro i hi hj
        simp only [report,List.getElem_ofFn,List.get_eq_getElem]
    have hReply : List.ofFn reply = raw := by
      rw [← hReport]
      apply List.ext_getElem
      · simp only [List.length_ofFn]
        exact (List.length_ofFn : (d.step A).outW.length = d.pipeline.reports).symm
      · intro i hi hj
        simp only [List.getElem_ofFn]
        rfl
    have hφ : φ = project (d.step A).outW report
        (runLayered (d.step A).circ (loadX (d.step A).inW (padEnc (rspVerifierTagMessage r log)) ψ)) := by
      have h := rawResponse_reply (some (d.step A)) (rspVerifierTagMessage r log) report ψ
      change rawResponse (some (d.step A)) (rspVerifierTagMessage r log) (List.ofFn report) ψ = _ at h
      rw [hReport] at h
      exact h
    have hχ : χ = fun y => if E.outW.map (y ∘ e) = List.ofFn reply then
        runLayered (Steane.embedCircuit e E.circ) ψ y else 0 := by
      funext y
      have hLoad : loadX [] (padEnc []) ψ = ψ := by
        unfold loadX
        have hMask (j : Fin (d.width A)) : xmask [] (padEnc []) j = false := rfl
        simp only [hMask,Bool.xor_false]
      change (if (w.map e).map y = raw then runLayered (Steane.embedCircuit e E.circ) (loadX [] (padEnc []) ψ) y else 0) =
        (if w.map (y ∘ e) = List.ofFn reply then runLayered (Steane.embedCircuit e E.circ) ψ y else 0)
      rw [List.map_map,hReply,hLoad]
    change referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ))
    rw [hφ,hχ]
    exact rspRoutedTagBounds_reply_marginal M stride hCompiler base log hStride hKeep hb hn ψ hReady report
  · have hRaw (s : RoundStep (d.width A)) (hs : s.outW.length = (d.step A).outW.length) (msg : Str) :
        rawResponse (some s) msg raw ψ = 0 := by
      funext y
      change (if s.outW.map y = raw then _ else _) = 0
      rw [if_neg (fun hy => hLen ((congrArg List.length hy).symm.trans ((List.length_map ..).trans hs)))]
    have hφ : φ = 0 := hRaw (d.step A) rfl _
    have hχ : χ = 0 := hRaw literal hLiteralWidth _
    change referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ))
    rw [hφ,hχ]

/-- The tag round installed by the concrete honest source compiler has the
same per-report data density as the canonical Bell/SWAP circuit on the
selected physical attempt references. -/
theorem rspPublicRoutedSchedule_tag_marginal {g : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (params : PublicSource) (hK : 11 ≤ params.circuit.k) (hCompiler : RoutedTagCompilerCorrect f)
    (N : ℕ) (log : RSPAttemptLog) (hCount : log.attempts = N)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params r N hK
    let keep : RSPTagVertex r ↪ Fin d.attempts := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let fit : d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data := le_rfl
    let literal := CanonicalMBQC.honestLiteralTag A d fit keep
    let e := dataWire (d.tag.pipeline.layout A)
    ∀ (ψ : QState (d.tag.width A)), TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    ∀ raw : Str,
      let φ := rawResponse (some (d.tag.step A)) (rspVerifierTagMessage r log) raw ψ
      let χ := rawResponse (some literal) [] raw ψ
      referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ)) := by
  subst N
  intro A d keep fit literal e ψ hReady raw φ χ
  let stride := d.tag.stride
  let base := d.tag.base
  have h := rspRoutedTagBounds_rawResponse_marginal M stride hCompiler base log d.bankFits hKeep hb hn ψ hReady raw
  let E := rspRoutedTagEvalOnLog M r stride base log d.bankFits hKeep hb hn
  let L : RoundStep (d.tag.width A) := ⟨[],Steane.embedCircuit e E.circ,E.outW.map e⟩
  have hL : L = literal := CanonicalMBQC.honestDataTag_embed A d fit keep
  change referenceMarginal e (Matrix.vecMulVec φ (star φ)) = referenceMarginal e (Matrix.vecMulVec χ (star χ))
  change referenceMarginal e (Matrix.vecMulVec φ (star φ)) =
    referenceMarginal e (Matrix.vecMulVec (rawResponse (some L) [] raw ψ) (star (rawResponse (some L) [] raw ψ))) at h
  rw [hL] at h
  exact h

/-- Run the actual routed tag interpreter and the appended copy schedule.
Each summand carries the literal interpreter report to the verifier and
uses the matching direct Bell/SWAP branch as the MBQC input. -/
theorem rspPublicRoutedSchedule_tagContinuation {g : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (params : PublicSource) (hK : 11 ≤ params.circuit.k) (hCompiler : RoutedTagCompilerCorrect f)
    (N : ℕ) (log : RSPAttemptLog) (hCount : log.attempts = N)
    (hKeep : r*r ≤ log.retained.length) (hb : ∀ p ∈ log.retained, p.attempt < log.attempts)
    (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
    (copies : List MBQCDimensions) (hCopies : mbqcVertexCount copies ≤ r*r)
    (next : Transcript → Str) (accept : Transcript → Bool) (tr : Transcript)
    (hNext : next tr = rspVerifierTagMessage r log) (k : ℕ) :
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params r N hK
    let hData := rspPublicRoutedSchedule_data_fit B M params r N hK copies hCopies
    let Q := routedSourceMBQCProver A d copies hData
    let keep : RSPTagVertex r ↪ Fin d.attempts := (rspTagChosenAttempts r log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let literal := CanonicalMBQC.honestLiteralTag A d (show d.attempts*d.tag.stride+r*r ≤ d.tag.pipeline.data from le_rfl) keep
    let scratch := mbqcVertexCount copies*7
    ∀ (ψ : QState (d.tag.width A)), TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr (appendZeroState ψ scratch) =
      ∑ a : Qubits (d.tag.step A).outW.length, runFrom (party next accept) Q (some [true]) (2*N+1) k
        (tr ++ [(next tr,List.ofFn a)]) (appendZeroState (rawResponse (some literal) [] (List.ofFn a) ψ) scratch) := by
  intro A d hData Q keep literal scratch ψ hReady
  let n := d.tag.width A
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let real := d.tag.step A
  let remapped := remapStep lift real
  let front := (d.sourceSteps A ++ [real]).map (remapStep lift)
  let data := routedComputationBase A d
  let fit := routedComputationBase_fits A d copies hData
  let tail := placedMBQCSteps (n := n+scratch) data n copies fit (Nat.le_refl _)
  have hFront : front.length = 2*N+1 := by
    unfold front
    rw [List.length_map]
    change (d.sourceSteps A ++ [real]).length = _
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  have hLookup : Q.steps[2*N]? = some remapped := by
    let core : List (RoundStep (n+scratch)) := front ++ (tail.1 ++ tail.2)
    change core[2*N]? = _
    have hAt : (d.sourceSteps A ++ [real])[2*N]? = some real := by
      have hLen : (d.sourceSteps A).length = 2*N := d.sourceSteps_length A
      rw [← hLen,List.getElem?_append_right le_rfl,Nat.sub_self]
      rfl
    unfold core
    rw [List.getElem?_append_left (by omega)]
    unfold front
    rw [List.getElem?_map]
    change ((d.sourceSteps A ++ [real])[2*N]?).map (remapStep lift) = _
    rw [hAt]
    rfl
  let remainingMass (raw : Str) (χ : QState (n+scratch)) :=
    runFrom (party next accept) Q (some [true]) (2*N+1) k (tr ++ [(next tr,raw)]) χ
  have hCoin (z : ℝ) : (∑ _ : Qubits 0, z) = z := by simp
  change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match Q.steps[2*N]? with
    | none => remainingMass [] (appendZeroState ψ scratch)
    | some s => ∑ a : Qubits s.outW.length, remainingMass (List.ofFn a)
        (project s.outW a (runLayered s.circ (loadX s.inW (padEnc (next tr)) (appendZeroState ψ scratch))))) = _
  simp only [hLookup,pow_zero,inv_one,one_mul,hCoin]
  let term (a : Qubits remapped.outW.length) := remainingMass (List.ofFn a) (response (some remapped) (next tr) (appendZeroState ψ scratch) a)
  change (∑ a, term a) = _
  rw [← (outcomeRemap lift real).sum_comp term]
  apply Finset.sum_congr rfl
  intro a _
  change remainingMass (List.ofFn (outcomeRemap lift real a)) (response (some remapped) (next tr) (appendZeroState ψ scratch)
      (outcomeRemap lift real a)) = remainingMass (List.ofFn a) (appendZeroState (rawResponse (some literal) [] (List.ofFn a) ψ) scratch)
  rw [outcomeRemap_word lift real a,show response (some remapped) (next tr) (appendZeroState ψ scratch)
      (outcomeRemap lift real a) = appendZeroState (response (some real) (next tr) ψ a) scratch from
        remapStep_reply_appendZero scratch real (next tr) a ψ]
  have hReal := rawResponse_reply (some real) (next tr) a ψ
  change rawResponse (some real) (next tr) (List.ofFn a) ψ = _ at hReal
  rw [← hReal]
  let φ := rawResponse (some real) (rspVerifierTagMessage r log) (List.ofFn a) ψ
  let χ := rawResponse (some literal) [] (List.ofFn a) ψ
  have hResponse : rawResponse (some real) (next tr) (List.ofFn a) ψ = φ := by rw [hNext]
  rw [hResponse]
  have h := rspPublicRoutedSchedule_tag_marginal M B params hK hCompiler N log hCount hKeep hb hn ψ hReady (List.ofFn a)
  have hPlacement := routedComputation_dataWire A d copies hData
  have hTail := placedAfterTag_equalDataMarginal (dataWire (d.tag.pipeline.layout A)) data copies
    (wireOffset (d.attempts*d.tag.stride) hData) fit hPlacement φ χ h front next accept k (tr ++ [(next tr,List.ofFn a)])
  unfold remainingMass
  rw [← hFront]
  exact hTail

end

end QSampVerif.HNTest.NativeMeasurement

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval

/-- The literal verifier sends the full prescribed source word through its
public transport cap, for every early transcript including the tag round. -/
theorem rspFront_sourceMessage_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (tr : Transcript) (packetSize data gates reports : ℕ)
    (hFit : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) packetSize reports ≤ V.msgBound x)
    (hValid : p.Valid) (hSetup : setup (V.view x tape tr) = p.encode)
    (hEarly : tr.length < 2*rspAttemptCount p.calibration p.modes.length p.defect+1)
    (hSpec : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape tr))) :
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      rspVerifierNext S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x)) := by
  have hWord := (hSpec hValid).1 hEarly hSetup
  rw [hWord,List.take_of_length_le]
  exact (rspVerifierNext_fits p.modes (sourceFirstDecoder p.evalCode) tape _ hFit).trans hCap

/-- Before the Bell tag, the actual clipped verifier message depends only on
the private tape and the public round index. -/
theorem rspFront_indexedMessage_eq (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) (plans : List MBQCCopyPlan)
    (tr : Transcript) (packetSize data gates reports : ℕ)
    (hFit : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) packetSize reports ≤ V.msgBound x)
    (hValid : p.Valid) (hSetup : setup (V.view x tape tr) = p.encode)
    (hEarly : tr.length < 2*rspAttemptCount p.calibration p.modes.length p.defect)
    (hSpec : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape tr
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape tr))) :
    (V.next (V.view x tape tr)).take (V.msgBound x) =
      rspIndexedMessage S p.security p.depth p.bits p.calibration p.defect p.modes tape tr.length := by
  rw [rspFront_sourceMessage_eq S setup V x tape keyTape maskTape p plans tr packetSize data gates reports
    hFit hCap hValid hSetup (by omega) hSpec]
  simpa only [List.length_map] using rspVerifierNext_eq_indexedMessage S p.security p.depth p.bits p.calibration
    p.defect p.side p.modes (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x))
      (by simpa only [List.length_map] using hEarly)

end QSampVerif.HNTest

end


