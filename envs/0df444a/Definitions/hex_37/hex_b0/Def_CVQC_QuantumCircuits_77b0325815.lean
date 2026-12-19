-- Prove2me | Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
-- name    : CVQC_QuantumCircuits_77b0325815
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:03:30.731558+00:00
-- url     : https://prove2.me/theorems/37b00358-abff-50a4-ae46-4a264078f712
-- title:
--   Marked Extraction
-- statement:
--   - **Marked Extraction.** The marked experiment extracts the complete retained chart into fresh registers before either projecting it or reconstructing its labels.
--   - **Marked Chronological.** The measured outcome is saved before the reconstruction reuses the chart's first report wire. The counter remains in separate persistent wires.
--   - **Marked Continuation Dispatch.** The continuation reads independently sampled fair bits and the original requested axes, which may differ from the measured forced axes.
--   - **Marked Reentry.** Move the reconstructed answer out of the extractor before returning its quantum state to the original prover coordinates. The extractor ancillas stay live after the inverse.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMarkedExtraction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedExtraction.lean), [Lem_QSampVerif_NativeMarkedChronological](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedChronological.lean), [Lem_QSampVerif_NativeMarkedContinuationDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedContinuationDispatch.lean), [Lem_QSampVerif_NativeMarkedReentry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedReentry.lean), [Lem_QSampVerif_NativeMarkedChartReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedChartReply.lean), [Lem_QSampVerif_NativeMarkedFamilySecondReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedFamilySecondReport.lean), [Lem_QSampVerif_NativeRetainedSecondInstrument](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRetainedSecondInstrument.lean), [Lem_QSampVerif_NativeSharedPreparationPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPreparationPrefix.lean), [Lem_QSampVerif_NativeSharedProtocolCore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedProtocolCore.lean), [Lem_QSampVerif_NativeSharedCorePlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedCorePlacement.lean), [Lem_QSampVerif_NativeMarkedRealRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedRealRound.lean), [Lem_QSampVerif_NativeMarkedOperatorReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedOperatorReplay.lean), [Lem_QSampVerif_NativeMarkedFamilyRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedFamilyRecords.lean), [Lem_QSampVerif_NativeMarkedFamilySideMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedFamilySideMass.lean), [Lem_QSampVerif_NativeMarkedConditionalMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedConditionalMass.lean), [Lem_QSampVerif_NativeSharedReplyWords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedReplyWords.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedExtraction.lean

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

import Definitions.hex_b5.hex_44.Def_CVQC_StatePreparation_6fca279fef
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_01.hex_af.Def_CVQC_StatePreparation_e71d9faf9f
import Definitions.hex_6e.hex_5c.Def_CVQC_StatePreparation_1cf1d0a1de
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_71.hex_c8.Def_CVQC_StatePreparation_dc967fda0b


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedExtraction


set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli NativeMarkedOutcome
open scoped Matrix

/-- The marked experiment extracts the complete retained chart into fresh
registers before either projecting it or reconstructing its labels. -/
def nativeMarkedExtraction {n : ℕ} (B : RoundStep n) (anchor : Fin 9) : Layered (regularTagWidth n) :=
  nativeDephasingReadoutWord B anchor 2 false
    (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit)

theorem nativeMarkedExtraction_apply {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (ψ : QState n) :
    runLayered (nativeMarkedExtraction B anchor) (Steane.onRegister (regularTagInputWire n) ψ) =
      retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ) := by
  rw [nativeMarkedExtraction, run_nativeDephasingReadoutWord_source]
  simp only [retainedSignedDataChart, LinearMap.comp_apply, nativeCircuitLinear_apply]
  rfl

private theorem cvqcPrivate1_replace_same_register {m k : ℕ} (e : Fin k ↪ Fin m) (x : Qubits m) (y z : Qubits k) :
    Steane.replaceBits e (Steane.replaceBits e x y) z = Steane.replaceBits e x z := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ h, Steane.replaceBits_outside _ _ _ _ h,
      Steane.replaceBits_outside _ _ _ _ h]

theorem nativeMarkedExtraction_fiber {n m : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (data : Fin (regularTagWidth n) ↪ Fin m) (ψ : QState m) (x : Qubits m) (φ : QState n)
    (hInput : ∀ z, ψ (Steane.replaceBits data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (y : Qubits (regularTagWidth n)) :
    runLayered (Steane.embedCircuit data (nativeMarkedExtraction B anchor)) ψ (Steane.replaceBits data x y) =
      retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ) y := by
  rw [Steane.runEmbedded_apply, show (Steane.replaceBits data x y) ∘ data = y from
    funext (Steane.replaceBits_inside data x y)]
  have hFib : (fun z => ψ (Steane.replaceBits data (Steane.replaceBits data x y) z)) =
      Steane.onRegister (regularTagInputWire n) φ := by
    funext z
    rw [cvqcPrivate1_replace_same_register]
    exact hInput z
  rw [hFib]
  exact congrFun (nativeMarkedExtraction_apply B anchor φ) y

theorem markedExtraction_keeps_dispatchScratch {n m : ℕ} (D : DefectRecordLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (hClean : ∀ x, D.dirtySpace x → ψ x = 0) :
    ∀ x, D.dirtySpace x →
      runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction B anchor)) ψ x = 0 := by
  intro x hx
  have hs (j : Fin 42) (z : Qubits (regularTagWidth n)) :
      Steane.replaceBits D.data x z (D.scratch j) = x (D.scratch j) :=
    Steane.replaceBits_outside _ _ _ _ (D.scratchOff j)
  have hZero : (fun z => ψ (Steane.replaceBits D.data x z)) = 0 := by
    funext z
    have hd : D.dirtySpace (Steane.replaceBits D.data x z) := by
      simpa only [DefectRecordLayout.dirtySpace, hs] using hx
    exact hClean _ hd
  have hRun := Steane.runEmbedded_apply D.data (nativeMarkedExtraction B anchor) ψ x
  rw [hZero] at hRun
  have hz : runLayered (nativeMarkedExtraction B anchor) 0 = 0 := by
    rw [← nativeCircuitLinear_apply, map_zero]
  exact hRun.trans (congrFun hz (x ∘ D.data))

/-- On any initialized input fiber, extraction followed by the actual
marked measurement and abort record has the exact good or bad Kraus
amplitude, while an inactive mark preserves the full extracted state. -/
theorem nativeMarkedExtraction_measurement_slice {n m : ℕ}
    (B : RoundStep n) (anchor : Fin 9) (D : DefectRecordLayout n m) (R : NativeMarkedOutcome.Layout m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, D.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬D.dirtySpace x)
    (hDecoded : x (D.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (D.record (.inr i)) = defectRecordBit decoded (.inr i))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits D.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) :
    let flag := retainedDefectWire n
    let y := x ∘ D.data
    let retained := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
    runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction B anchor) ++ markedMeasurementCircuit D R settings) ψ
      (resultBasis R (Function.update x (D.data flag) b)) =
        if x (D.record (.inl 0)) then
          let good := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 retained (List.finRange 9)
          (if b then good else retained - good) (Function.update y flag false)
        else if b then 0 else retained (Function.update y flag false) := by
  let extract := Steane.embedCircuit D.data (nativeMarkedExtraction B anchor)
  let out := runLayered extract ψ
  let retained := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
  have hFib (z : Qubits (regularTagWidth n)) : out (Steane.replaceBits D.data x z) = retained z :=
    nativeMarkedExtraction_fiber B anchor D.data ψ x φ hInput z
  have hClean (z : Qubits (regularTagWidth n)) (j : Fin regularTagCount)
      (h : z (cleanWire (n + 1) regularTagCount j) = true) : out (Steane.replaceBits D.data x z) = 0 :=
    (hFib z).trans (retainedSignedDataChart_clean _ z j h)
  have hOut := markedExtraction_keeps_dispatchScratch D B anchor ψ hψ
  have hEval := markedMeasurementCircuit_slice D R settings hDistinct decoded hDecodedMember
    out hOut x hx hDecoded hClean b
  have hSame : (fun z => out (Steane.replaceBits D.data x z)) = retained := funext hFib
  change runLayered (extract ++ markedMeasurementCircuit D R settings) ψ
    (resultBasis R (Function.update x (D.data (retainedDefectWire n)) b)) = _
  rw [show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append ..]
  rw [hSame] at hEval
  exact hEval

/-- Move the measured G/B bit to a fresh private history wire and restore
the retained chart's marker to zero before the continuation. -/
def releaseMarkedOutcome {m : ℕ} (marker history : Fin m) (h : marker ≠ history) : Layered m :=
  [[.cnot marker history h], [.cnot history marker h.symm]]

theorem releaseMarkedOutcome_apply {m : ℕ} (marker history : Fin m) (h : marker ≠ history)
    (ψ : QState m) (x : Qubits m) (hFresh : x history = false) :
    let y := Function.update (Function.update x history (x marker)) marker false
    runLayered (releaseMarkedOutcome marker history h) ψ y = ψ x := by
  dsimp only
  let y := Function.update (Function.update x history (x marker)) marker false
  change ψ (Function.update
    (Function.update y marker (xor (y marker) (y history))) history
    (xor ((Function.update y marker (xor (y marker) (y history))) history)
      ((Function.update y marker (xor (y marker) (y history))) marker))) = ψ x
  simp only [y, Function.update_self, Function.update_of_ne h.symm,
    Bool.false_xor, Bool.xor_self]
  apply congrArg ψ
  funext j
  by_cases hM : j = marker
  · subst j
    simp [Function.update_of_ne h]
  · by_cases hH : j = history
    · subst j
      simp [hFresh]
    · simp [Function.update_of_ne hM, Function.update_of_ne hH]

/-- The physical dispatcher compares against the same old decrypted label
as the source defect operator, including the forced-axis family. -/
theorem rspMarkedFirstLabel_eq_sourceRecord {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (axes : Fin 9 → Axis) (f : SourceDefectFamily)
    (reference : Question 9) (decode : RSPFirstDecoder) (seed : RSPAttemptCoins S κ L bits)
    (a : Qubits first.outW.length) :
    let measured := markedPreparationAxes (markedPreparationChoice (.paired f)) axes
    let raw : SourceRecord S κ L first := (seed.keygen, seed.encrypt, a)
    rspMarkedFirstLabel decode (.prepare axes) reference (.paired f) seed (List.ofFn a) =
      oldSourceLabel S κ L first measured decode raw := by
  let measured := markedPreparationAxes (markedPreparationChoice (.paired f)) axes
  have hQuestion : rspMarkedFirstQuestion (.prepare axes) reference (.paired f) = preparationQuestion 9 measured :=
    markedPreparationQuestion_paired reference axes f
  have hPacket : rspMarkedFirstPacket (.prepare axes) reference (.paired f) seed =
      rspAttemptFirstPacket (.prepare measured) seed := by
    simp only [rspMarkedFirstPacket, rspAttemptFirstPacket, hQuestion, RSPAttemptRequest.first]
  change _ = oldSourceLabel S κ L first measured decode (seed.keygen, seed.encrypt, a)
  calc
    _ = rspAttemptDecode decode (.prepare measured) seed (List.ofFn a) := by
      simp only [rspMarkedFirstLabel, rspAttemptDecode, hQuestion, hPacket, RSPAttemptRequest.first]
    _ = _ := rspAttemptDecode_eq_original decode (.prepare measured) seed a

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedChronological


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativeMarkedOutcome
open scoped Matrix

/-- The measured outcome is saved before the reconstruction reuses the
chart's first report wire. The counter remains in separate persistent wires. -/
structure MarkedKeepLayout (n m : ℕ) where
  defect : DefectRecordLayout n m
  outcome : NativeMarkedOutcome.Layout m
  history : Fin m
  outcomeGood : outcome .good = defect.data (retainedDefectWire n)
  outcomeOff : ∀ w, w ≠ .good → outcome w ∉ Set.range defect.data
  historyOffData : history ∉ Set.range defect.data
  historyOffOutcome : ∀ w, history ≠ outcome w
  historyOffRecord : ∀ i, history ≠ defect.record i
  historyOffScratch : ∀ i, history ≠ defect.scratch i
  defectRecordKept : ∀ x i, resultBasis outcome x (defect.record i) = x (defect.record i)
  defectScratchKept : ∀ x i, resultBasis outcome x (defect.scratch i) = x (defect.scratch i)

namespace MarkedKeepLayout

private def cvqcPrivate2_marker {n m : ℕ} (L : MarkedKeepLayout n m) : Fin m :=
  L.defect.data (retainedDefectWire n)

theorem marker_eq {n m : ℕ} (L : MarkedKeepLayout n m) :
    L.cvqcPrivate2_marker = L.defect.data (retainedDefectWire n) := rfl

private theorem cvqcPrivate2_marker_ne_history {n m : ℕ} (L : MarkedKeepLayout n m) : L.cvqcPrivate2_marker ≠ L.history :=
  fun h => L.historyOffData ⟨_, h⟩

/-- Execute signed extraction, the binary measurement with private counters,
and the label/memory continuation in their physical order. -/
def circuit {n m : ℕ} (L : MarkedKeepLayout n m) (B : RoundStep n) (anchor : Fin 9)
    (settings : List DefectSetting) (continuation : Layered (regularTagWidth n)) : Layered m :=
  (Steane.embedCircuit L.defect.data (nativeMarkedExtraction B anchor) ++
    markedMeasurementCircuit L.defect L.outcome settings) ++
  releaseMarkedOutcome L.cvqcPrivate2_marker L.history L.cvqcPrivate2_marker_ne_history ++
  Steane.embedCircuit L.defect.data continuation

/-- This basis carries the old report and outcomes outside the chart. The
remaining chart coordinates can be overwritten by the next quantum word. -/
noncomputable def reportedBasis {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool) : Qubits m :=
  Function.update (resultBasis L.outcome (Function.update x L.cvqcPrivate2_marker b)) L.history b

theorem reportedBasis_off {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool) (j : Fin m)
    (hData : j ∉ Set.range L.defect.data) (hHistory : j ≠ L.history)
    (hFailure : j ≠ L.outcome .failure) (hWrong : j ≠ L.outcome .wrong)
    (hNow : j ≠ L.outcome .abortNow) (hNext : j ≠ L.outcome .abortNext) : L.reportedBasis x b j = x j := by
  rw [reportedBasis,Function.update_of_ne hHistory,resultBasis_off_record _ _ _ hFailure hWrong hNow hNext]
  exact Function.update_of_ne (fun h => hData ⟨retainedDefectWire n,h.symm⟩) b x

theorem reportedBasis_congr_off_data {n m : ℕ} (L : MarkedKeepLayout n m) (x y : Qubits m) (b : Bool)
    (hSame : ∀ j, j ∉ Set.range L.defect.data → x j = y j) (j : Fin m) (hData : j ∉ Set.range L.defect.data) :
    L.reportedBasis x b j = L.reportedBasis y b j := by
  let u := Function.update x L.cvqcPrivate2_marker b
  let v := Function.update y L.cvqcPrivate2_marker b
  have hOff (k : Fin m) (hk : k ∉ Set.range L.defect.data) : k ≠ L.cvqcPrivate2_marker :=
    fun he => hk ⟨retainedDefectWire n,he.symm⟩
  have hAgree (w : NativeMarkedOutcome.Wire) : u (L.outcome w) = v (L.outcome w) := by
    by_cases hw : w = .good
    · subst w
      have hGood : L.outcome .good = L.cvqcPrivate2_marker := L.outcomeGood
      simp only [u,v,hGood,Function.update_self]
    · have hk := L.outcomeOff w hw
      simp only [u,v,Function.update_of_ne (hOff _ hk),hSame _ hk]
  change Function.update (resultBasis L.outcome u) L.history b j =
    Function.update (resultBasis L.outcome v) L.history b j
  by_cases hHistory : j = L.history
  · rw [hHistory,Function.update_self,Function.update_self]
  · rw [Function.update_of_ne hHistory,Function.update_of_ne hHistory]
    by_cases hW : j ∈ Set.range (fun w => L.outcome w)
    · obtain ⟨w,rfl⟩ := hW
      exact resultBasis_agree L.outcome u v hAgree w
    · have hNo (w : NativeMarkedOutcome.Wire) : j ≠ L.outcome w := fun he => hW ⟨w,he.symm⟩
      rw [resultBasis_off_record _ _ _ (hNo _) (hNo _) (hNo _) (hNo _),
        resultBasis_off_record _ _ _ (hNo _) (hNo _) (hNo _) (hNo _)]
      simp only [u,v,Function.update_of_ne (hOff j hData),hSame j hData]

/-- The stored outcome, counted failure, and abort read together with the
continuation, even when reconstruction reuses the old outcome wire. -/
theorem reportedBasis_counter {n m rounds K d : ℕ} {F : Type*}
    (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool) (old : SourceCounters rounds K d)
    (marked expectedBad : Bool) (family : Option F)
    (hChosen : x (L.outcome .expectedBad) = expectedBad) (hAbort : x (L.outcome .priorAbort) = old.aborted)
    (hActive : x (L.outcome .active) = (match sourceSubstitution old.marks.val d marked family with
      | .paired _ => true
      | _ => false))
    (hMissing : x (L.outcome .missing) = (match sourceSubstitution old.marks.val d marked family with
      | .abort => true
      | _ => false))
    (hFailure : x (L.outcome .failure) = false) (hWrong : x (L.outcome .wrong) = false)
    (hNow : x (L.outcome .abortNow) = false) (hNext : x (L.outcome .abortNext) = false)
    (z : Qubits (regularTagWidth n)) :
    let report : SourceMarkedReport F := .keep marked family (!b) expectedBad
    let y := Steane.replaceBits L.defect.data (L.reportedBasis x b) z
    y L.history = b ∧ y (L.outcome .failure) = report.countedFailure old ∧
      y (L.outcome .abortNext) = (report.advance old).aborted := by
  have h := markedMeasurementCircuit_counter L.defect L.outcome x b old marked expectedBad family L.outcomeGood
    hChosen hAbort hActive hMissing hFailure hWrong hNow hNext
  dsimp only at h ⊢
  rw [Steane.replaceBits_outside _ _ _ _ L.historyOffData,
    Steane.replaceBits_outside _ _ _ _ (L.outcomeOff .failure (by decide)),
    Steane.replaceBits_outside _ _ _ _ (L.outcomeOff .abortNext (by decide))]
  simp only [reportedBasis, Function.update_self, Function.update_of_ne (L.historyOffOutcome .failure).symm,
    Function.update_of_ne (L.historyOffOutcome .abortNext).symm]
  exact ⟨True.intro, h⟩

noncomputable def signedBranch {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (φ : QState n) : QState (regularTagWidth n) :=
  let retained := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
  let projected := applySiteEffects (retainedDefectLayout n decoded.2).rotation decoded.1 decoded.2 retained (List.finRange 9)
  fun z => if z (retainedDefectWire n) then 0 else
    if active then (if good then projected else retained - projected) z else if good then 0 else retained z

private theorem cvqcPrivate2_run_release {m : ℕ} (marker history : Fin m) (h : marker ≠ history)
    (ψ : QState m) (x : Qubits m) :
    runLayered (releaseMarkedOutcome marker history h) ψ x =
      ψ (Function.update (Function.update x marker (xor (x marker) (x history))) history (x marker)) := by
  change ψ (Function.update
    (Function.update x marker (xor (x marker) (x history))) history
    (xor ((Function.update x marker (xor (x marker) (x history))) history)
      ((Function.update x marker (xor (x marker) (x history))) marker))) = _
  simp only [Function.update_self, Function.update_of_ne h.symm]
  rw [Bool.xor_comm (x marker), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem cvqcPrivate2_resultBasis_marker {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) :
    resultBasis L.outcome x L.cvqcPrivate2_marker = x L.cvqcPrivate2_marker := by
  change resultBasis L.outcome x (L.defect.data (retainedDefectWire n)) = x (L.defect.data (retainedDefectWire n))
  rw [show L.defect.data (retainedDefectWire n) = L.outcome .good from L.outcomeGood.symm]
  exact resultBasis_off_record _ _ (L.outcome .good) (L.outcome.injective.ne (by decide))
    (L.outcome.injective.ne (by decide)) (L.outcome.injective.ne (by decide)) (L.outcome.injective.ne (by decide))

private theorem cvqcPrivate2_resultBasis_history {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) :
    resultBasis L.outcome x L.history = x L.history :=
  resultBasis_off_record _ _ _ (L.historyOffOutcome _) (L.historyOffOutcome _)
    (L.historyOffOutcome _) (L.historyOffOutcome _)

/-- Each occupied reported basis state comes from one pre-counter
amplitude, so the copied sign, failure and absorbing abort agree. -/
theorem releasedOutcome_occupied {n m : ℕ} (L : MarkedKeepLayout n m) (ψ : QState m)
    (hBlank : ∀ x, ψ x ≠ 0 → x L.history = false ∧ x (L.outcome .failure) = false ∧
      x (L.outcome .wrong) = false ∧ x (L.outcome .abortNow) = false ∧ x (L.outcome .abortNext) = false)
    (y : Qubits m)
    (hy : runLayered (NativeMarkedOutcome.circuit L.outcome ++ releaseMarkedOutcome L.cvqcPrivate2_marker L.history L.cvqcPrivate2_marker_ne_history) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ y L.history = x (L.outcome .good) ∧
      y (L.outcome .failure) = (x (L.outcome .active) && !(x (L.outcome .good))) ∧
      y (L.outcome .abortNext) = (x (L.outcome .priorAbort) ||
        ((x (L.outcome .active) && (x (L.outcome .good) == x (L.outcome .expectedBad))) || x (L.outcome .missing))) ∧
      (∀ j, j ≠ L.cvqcPrivate2_marker → j ≠ L.history → j ≠ L.outcome .failure → j ≠ L.outcome .wrong →
        j ≠ L.outcome .abortNow → j ≠ L.outcome .abortNext → y j = x j) ∧
      ∀ j, j ∉ Set.range L.defect.data → y j = L.reportedBasis x (y L.history) j := by
  let z := Function.update (Function.update y L.cvqcPrivate2_marker (xor (y L.cvqcPrivate2_marker) (y L.history))) L.history (y L.cvqcPrivate2_marker)
  obtain ⟨x,hBack⟩ := resultBasis_surjective L.outcome z
  have hx : ψ x ≠ 0 := by
    rw [show runLayered (NativeMarkedOutcome.circuit L.outcome ++
        releaseMarkedOutcome L.cvqcPrivate2_marker L.history L.cvqcPrivate2_marker_ne_history) ψ =
      runLayered (releaseMarkedOutcome L.cvqcPrivate2_marker L.history L.cvqcPrivate2_marker_ne_history)
        (runLayered (NativeMarkedOutcome.circuit L.outcome) ψ) from List.foldl_append ..,
      cvqcPrivate2_run_release] at hy
    change runLayered (NativeMarkedOutcome.circuit L.outcome) ψ z ≠ 0 at hy
    rwa [← hBack,NativeMarkedOutcome.circuit_apply] at hy
  obtain ⟨hHistory,hFailure,hWrong,hNow,hNext⟩ := hBlank x hx
  have hMarker : y L.cvqcPrivate2_marker = false := by
    calc
      y L.cvqcPrivate2_marker = z L.history := by simp only [z,Function.update_self]
      _ = x L.history := (congrFun hBack L.history).symm.trans (L.cvqcPrivate2_resultBasis_history x)
      _ = false := hHistory
  have hSign : y L.history = x (L.outcome .good) := by
    calc
      y L.history = z L.cvqcPrivate2_marker := by simp only [z,Function.update_of_ne L.cvqcPrivate2_marker_ne_history,Function.update_self,hMarker,Bool.false_xor]
      _ = x L.cvqcPrivate2_marker := (congrFun hBack L.cvqcPrivate2_marker).symm.trans (L.cvqcPrivate2_resultBasis_marker x)
      _ = x (L.outcome .good) := congrArg x L.outcomeGood.symm
  have hOutside (j : Fin m) (hMark : j ≠ L.cvqcPrivate2_marker) (hHist : j ≠ L.history) : z j = y j := by
    simp only [z,Function.update_of_ne hMark,Function.update_of_ne hHist]
  have hReport := resultBasis_read L.outcome x hFailure hWrong hNow hNext
  have hOff (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : L.outcome w ≠ L.cvqcPrivate2_marker := by
    change L.outcome w ≠ L.defect.data (retainedDefectWire n)
    rw [← L.outcomeGood]
    exact L.outcome.injective.ne hw
  have hRead (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : y (L.outcome w) = resultBasis L.outcome x (L.outcome w) :=
    (hOutside _ (hOff w hw) (L.historyOffOutcome w).symm).symm.trans (congrFun hBack _).symm
  refine ⟨x,hx,hSign,(hRead .failure (by decide)).trans hReport.1,(hRead .abortNext (by decide)).trans hReport.2,?_,?_⟩
  · intro j hM hH hF hW hN hA
    exact (hOutside j hM hH).symm.trans ((congrFun hBack j).symm.trans
      (resultBasis_off_record L.outcome x j hF hW hN hA))
  · intro j hData
    have hEq : x L.cvqcPrivate2_marker = y L.history := (congrArg x L.outcomeGood).symm.trans hSign.symm
    have hId : Function.update x L.cvqcPrivate2_marker (y L.history) = x := by rw [← hEq,Function.update_eq_self]
    rw [reportedBasis,hId]
    by_cases hH : j = L.history
    · rw [hH,Function.update_self]
    · rw [Function.update_of_ne hH]
      exact (hOutside j (fun he => hData ⟨retainedDefectWire n,he.symm⟩) hH).symm.trans (congrFun hBack j).symm

private theorem cvqcPrivate2_beforeRelease {n m : ℕ} (L : MarkedKeepLayout n m) (x : Qubits m) (b : Bool)
    (z : Qubits (regularTagWidth n)) (hz : z (retainedDefectWire n) = false) :
    let y := Steane.replaceBits L.defect.data (L.reportedBasis x b) z
    Function.update (Function.update y L.cvqcPrivate2_marker (xor (y L.cvqcPrivate2_marker) (y L.history))) L.history (y L.cvqcPrivate2_marker) =
      resultBasis L.outcome (Function.update (Steane.replaceBits L.defect.data
        (Function.update x L.history false) z) L.cvqcPrivate2_marker b) := by
  dsimp only
  let y := Steane.replaceBits L.defect.data (L.reportedBasis x b) z
  let u := Function.update (Steane.replaceBits L.defect.data (Function.update x L.history false) z) L.cvqcPrivate2_marker b
  let v := Function.update x L.cvqcPrivate2_marker b
  have hyMarker : y L.cvqcPrivate2_marker = false := (Steane.replaceBits_inside _ _ _ _).trans hz
  have hyHistory : y L.history = b :=
    (Steane.replaceBits_outside _ _ _ _ L.historyOffData).trans (Function.update_self _ _ _)
  change Function.update (Function.update y L.cvqcPrivate2_marker (xor (y L.cvqcPrivate2_marker) (y L.history))) L.history (y L.cvqcPrivate2_marker) = _
  rw [hyMarker, hyHistory, Bool.false_xor]
  have hAgree (w : NativeMarkedOutcome.Wire) : u (L.outcome w) = v (L.outcome w) := by
    by_cases hw : w = .good
    · subst w
      rw [L.outcomeGood]
      simp [u, v, cvqcPrivate2_marker]
    · have hwMarker : L.outcome w ≠ L.cvqcPrivate2_marker := fun h => L.outcomeOff w hw ⟨_, h.symm⟩
      simp only [u, v, Function.update_of_ne hwMarker,
        Steane.replaceBits_outside _ _ _ _ (L.outcomeOff w hw), Function.update_of_ne (L.historyOffOutcome w).symm]
  change Function.update (Function.update y L.cvqcPrivate2_marker b) L.history false = resultBasis L.outcome u
  funext j
  by_cases hjH : j = L.history
  · subst j
    simp only [Function.update_self, cvqcPrivate2_resultBasis_history, u, Function.update_of_ne L.cvqcPrivate2_marker_ne_history.symm,
      Steane.replaceBits_outside _ _ _ _ L.historyOffData]
  · rw [Function.update_of_ne hjH]
    by_cases hR : j ∈ Set.range L.outcome
    · obtain ⟨w, rfl⟩ := hR
      by_cases hw : w = .good
      · subst w
        rw [L.outcomeGood]
        change Function.update y L.cvqcPrivate2_marker b L.cvqcPrivate2_marker = resultBasis L.outcome u L.cvqcPrivate2_marker
        simp only [Function.update_self, cvqcPrivate2_resultBasis_marker, u]
      · have hwMarker : L.outcome w ≠ L.cvqcPrivate2_marker := fun h => L.outcomeOff w hw ⟨_, h.symm⟩
        rw [Function.update_of_ne hwMarker, resultBasis_agree _ _ _ hAgree w]
        dsimp only [y]
        simp only [Steane.replaceBits_outside _ _ _ _ (L.outcomeOff w hw), reportedBasis, Function.update_of_ne hjH, v]
    · have hjMarker : j ≠ L.cvqcPrivate2_marker := fun hh => hR ⟨.good, L.outcomeGood.trans hh.symm⟩
      have hOff (w : NativeMarkedOutcome.Wire) : j ≠ L.outcome w := fun h => hR ⟨w, h.symm⟩
      rw [Function.update_of_ne hjMarker, resultBasis_off_record _ _ _ (hOff _) (hOff _) (hOff _) (hOff _)]
      change y j = u j
      rw [show u j = Steane.replaceBits L.defect.data (Function.update x L.history false) z j from
        by simp only [u, Function.update_of_ne hjMarker]]
      by_cases hd : j ∈ Set.range L.defect.data
      · obtain ⟨i, rfl⟩ := hd
        exact (Steane.replaceBits_inside _ _ _ _).trans (Steane.replaceBits_inside _ _ _ _).symm
      · simp only [y, reportedBasis, Steane.replaceBits_outside _ _ _ _ hd, Function.update_of_ne hjH,
          resultBasis_off_record _ _ _ (hOff _) (hOff _) (hOff _) (hOff _), Function.update_of_ne hjMarker]

theorem applySiteEffects_zero {m : ℕ} (L : RotationLayout m) (axes : Fin 9 → Axis)
    (v : Qubits 9) (l : List (Fin 9)) : applySiteEffects L axes v 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [applySiteEffects, ih]
    funext x
    simp [siteMix, apply1]

theorem signedBranch_zero {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) : signedBranch B anchor decoded active good (0 : QState n) = 0 := by
  funext z
  simp only [signedBranch,Matrix.mulVec_zero,map_zero,applySiteEffects_zero,Pi.zero_apply,sub_self,ite_self]

private theorem cvqcPrivate2_read_update_off {m : ℕ} (x : Qubits m) {j k : Fin m} (h : j ≠ k) (b : Bool) :
    Function.update x k b j = x j := Function.update_of_ne h b x

private theorem cvqcPrivate2_defectSpace_eq {n m : ℕ} (D : DefectRecordLayout n m) (x y : Qubits m)
    (h : ∀ i, x (D.scratch i) = y (D.scratch i)) : D.dirtySpace x ↔ D.dirtySpace y := by
  simp only [DefectRecordLayout.dirtySpace, h]

private theorem cvqcPrivate2_replace_again {n m : ℕ} (e : Fin n ↪ Fin m) (x : Qubits m) (y z : Qubits n) :
    Steane.replaceBits e (Steane.replaceBits e x y) z = Steane.replaceBits e x z := by
  funext j
  by_cases h : j ∈ Set.range e
  · obtain ⟨i, rfl⟩ := h
    rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
  · simp only [Steane.replaceBits_outside _ _ _ _ h]

private theorem cvqcPrivate2_run_append {m : ℕ} (a b : Layered m) (ψ : QState m) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

/-- On a complete output history fiber, the native kept-call instrument
runs the outer continuation on the literal signed Kraus amplitude. -/
theorem circuit_fiber {n m : ℕ} (L : MarkedKeepLayout n m) (B : RoundStep n) (anchor : Fin 9)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, L.defect.dirtySpace x → ψ x = 0)
    (hHistory : ∀ x, x L.history = true → ψ x = 0)
    (x : Qubits m) (hx : ¬L.defect.dirtySpace x) (hFresh : x L.history = false)
    (hDecoded : x (L.defect.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.defect.record (.inr i)) = defectRecordBit decoded (.inr i))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits L.defect.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (continuation : Layered (regularTagWidth n)) (z : Qubits (regularTagWidth n)) :
    runLayered (L.circuit B anchor settings continuation) ψ (Steane.replaceBits L.defect.data (L.reportedBasis x b) z) =
      runLayered continuation (signedBranch B anchor decoded (x (L.defect.record (.inl 0))) b φ) z := by
  let D := L.defect
  let e := D.data
  let measured := Steane.embedCircuit e (nativeMarkedExtraction B anchor) ++ markedMeasurementCircuit D L.outcome settings
  let before := runLayered measured ψ
  let after := runLayered (releaseMarkedOutcome L.cvqcPrivate2_marker L.history L.cvqcPrivate2_marker_ne_history) before
  have hFiber (y : Qubits (regularTagWidth n)) :
      after (Steane.replaceBits e (L.reportedBasis x b) y) =
        signedBranch B anchor decoded (x (D.record (.inl 0))) b φ y := by
    let a := Steane.replaceBits e (L.reportedBasis x b) y
    let undo := Function.update (Function.update a L.cvqcPrivate2_marker (xor (a L.cvqcPrivate2_marker) (a L.history))) L.history (a L.cvqcPrivate2_marker)
    have haMarker : a L.cvqcPrivate2_marker = y (retainedDefectWire n) := Steane.replaceBits_inside _ _ _ _
    change runLayered (releaseMarkedOutcome L.cvqcPrivate2_marker L.history L.cvqcPrivate2_marker_ne_history) before a = _
    rw [cvqcPrivate2_run_release]
    change before undo = _
    cases hy : y (retainedDefectWire n)
    · have hReset : Function.update x L.history false = x := Function.update_eq_self_iff.mpr hFresh.symm
      rw [show undo = _ from L.cvqcPrivate2_beforeRelease x b y hy, hReset]
      let r := Steane.replaceBits e x y
      have hrScratch (i) : r (D.scratch i) = x (D.scratch i) :=
        Steane.replaceBits_outside _ _ _ _ (D.scratchOff i)
      have hrRecord (i) : r (D.record i) = x (D.record i) :=
        Steane.replaceBits_outside _ _ _ _ (D.recordOff i)
      have hrClean : ¬D.dirtySpace r := fun h => hx ((cvqcPrivate2_defectSpace_eq D r x hrScratch).mp h)
      have hrDecode : r (D.record (.inl 0)) = true → ∀ i, r (D.record (.inr i)) = defectRecordBit decoded (.inr i) := by
        simpa only [hrRecord] using hDecoded
      have hrInput (w : Qubits (regularTagWidth n)) :
          ψ (Steane.replaceBits e r w) = Steane.onRegister (regularTagInputWire n) φ w := by
        dsimp only [r]
        rw [cvqcPrivate2_replace_again]
        exact hInput w
      have hEval := nativeMarkedExtraction_measurement_slice B anchor D L.outcome settings hDistinct decoded hDecodedMember
        ψ hψ r hrClean hrDecode φ hrInput b
      have hrChart : r ∘ D.data = y := funext (fun i => Steane.replaceBits_inside _ _ _ i)
      have hRestore : Function.update y (retainedDefectWire n) false = y := Function.update_eq_self_iff.mpr hy.symm
      dsimp only at hEval
      rw [hrChart, hRestore] at hEval
      simpa only [before, measured, D, e, hrRecord, signedBranch, hy, Bool.false_eq_true, if_false,
        r, cvqcPrivate2_marker] using hEval
    · obtain ⟨u, hu⟩ := resultBasis_surjective L.outcome undo
      have huHistory : u L.history = true := by
        rw [← L.cvqcPrivate2_resultBasis_history u, hu]
        exact (Function.update_self _ _ _).trans (haMarker.trans hy)
      have huScratch (i) : u (D.scratch i) = x (D.scratch i) := by
        have hMarker : D.scratch i ≠ L.cvqcPrivate2_marker := fun h => D.scratchOff i ⟨_, h.symm⟩
        rw [← L.defectScratchKept u i, hu]
        change undo (D.scratch i) = _
        have hHist : D.scratch i ≠ L.history := (L.historyOffScratch i).symm
        dsimp only [undo]
        rw [cvqcPrivate2_read_update_off _ hHist, cvqcPrivate2_read_update_off _ hMarker]
        change Steane.replaceBits D.data (L.reportedBasis x b) y (D.scratch i) = _
        rw [Steane.replaceBits_outside _ _ _ _ (D.scratchOff i), reportedBasis, cvqcPrivate2_read_update_off _ hHist,
          L.defectScratchKept, cvqcPrivate2_read_update_off _ hMarker]
      have huRecord (i) : u (D.record i) = x (D.record i) := by
        have hMarker : D.record i ≠ L.cvqcPrivate2_marker := fun h => D.recordOff i ⟨_, h.symm⟩
        rw [← L.defectRecordKept u i, hu]
        change undo (D.record i) = _
        have hHist : D.record i ≠ L.history := (L.historyOffRecord i).symm
        dsimp only [undo]
        rw [cvqcPrivate2_read_update_off _ hHist, cvqcPrivate2_read_update_off _ hMarker]
        change Steane.replaceBits D.data (L.reportedBasis x b) y (D.record i) = _
        rw [Steane.replaceBits_outside _ _ _ _ (D.recordOff i), reportedBasis, cvqcPrivate2_read_update_off _ hHist,
          L.defectRecordKept, cvqcPrivate2_read_update_off _ hMarker]
      have huClean : ¬D.dirtySpace u := fun h => hx ((cvqcPrivate2_defectSpace_eq D u x huScratch).mp h)
      have huDecode : u (D.record (.inl 0)) = true → ∀ i, u (D.record (.inr i)) = defectRecordBit decoded (.inr i) := by
        simpa only [huRecord] using hDecoded
      have huInput (w : Qubits (regularTagWidth n)) :
          ψ (Steane.replaceBits e u w) = Steane.onRegister (regularTagInputWire n) 0 w := by
        rw [hHistory _ ((Steane.replaceBits_outside _ _ _ _ L.historyOffData).trans huHistory)]
        simp [Steane.onRegister]
      have hEval := nativeMarkedExtraction_measurement_slice B anchor D L.outcome settings hDistinct decoded hDecodedMember
        ψ hψ u huClean huDecode 0 huInput (u L.cvqcPrivate2_marker)
      rw [← hu]
      change before (resultBasis L.outcome u) = _
      have hBefore : before (resultBasis L.outcome u) = 0 := by
        simp only [Matrix.mulVec_zero, map_zero, applySiteEffects_zero, sub_zero] at hEval
        rw [show Function.update u (D.data (retainedDefectWire n)) (u L.cvqcPrivate2_marker) = u from
          Function.update_eq_self _ _] at hEval
        rw [show before (resultBasis L.outcome u) =
          runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction B anchor) ++ markedMeasurementCircuit D L.outcome settings)
            ψ (resultBasis L.outcome u) from rfl, hEval]
        split <;> split <;> rfl
      simp only [hBefore, signedBranch, hy, if_true]
  change runLayered (measured ++ releaseMarkedOutcome L.cvqcPrivate2_marker L.history L.cvqcPrivate2_marker_ne_history ++
    Steane.embedCircuit e continuation) ψ (Steane.replaceBits e (L.reportedBasis x b) z) = _
  rw [cvqcPrivate2_run_append, cvqcPrivate2_run_append, Steane.runEmbedded_apply]
  rw [show Steane.replaceBits e (L.reportedBasis x b) z ∘ e = z from funext (fun i => Steane.replaceBits_inside _ _ _ i)]
  have hEq : (fun y => after (Steane.replaceBits e (Steane.replaceBits e (L.reportedBasis x b) z) y)) =
      signedBranch B anchor decoded (x (D.record (.inl 0))) b φ := by
    funext y
    rw [cvqcPrivate2_replace_again]
    exact hFiber y
  rw [hEq]

end MarkedKeepLayout

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedContinuationDispatch


set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePauliTag NativeLiteralMatch

/-- The continuation reads independently sampled fair bits and the
original requested axes, which may differ from the measured forced axes. -/
structure MarkedContinuationSetting where
  policy : SourceSubstitution SourceDefectFamily
  axes : Fin 9 → Axis
  tape : Qubits 19
  phase : Bool
  deriving DecidableEq

private def cvqcPrivate3_continuationPolicyEquiv : SourceSubstitution SourceDefectFamily ≃ Fin 3 ⊕ SourceDefectFamily where
  toFun
    | .ideal => .inl 0
    | .real => .inl 1
    | .abort => .inl 2
    | .paired f => .inr f
  invFun
    | .inl i => ![SourceSubstitution.ideal, .real, .abort] i
    | .inr f => .paired f
  left_inv p := by cases p <;> rfl
  right_inv p := by
    cases p with
    | inl i => fin_cases i <;> rfl
    | inr f => rfl

private def cvqcPrivate3_continuationSettingEquiv : MarkedContinuationSetting ≃
    (Fin 3 ⊕ SourceDefectFamily) × (Fin 9 → Axis) × Qubits 19 × Bool where
  toFun t := (cvqcPrivate3_continuationPolicyEquiv t.policy, t.axes, t.tape, t.phase)
  invFun t := ⟨cvqcPrivate3_continuationPolicyEquiv.symm t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv := fun ⟨p, a, t, b⟩ => congrArg (fun p' => MarkedContinuationSetting.mk p' a t b)
    (cvqcPrivate3_continuationPolicyEquiv.symm_apply_apply p)
  right_inv := fun ⟨p, a, t, b⟩ => congrArg (fun p' => (p', a, t, b))
    (cvqcPrivate3_continuationPolicyEquiv.apply_symm_apply p)

private def cvqcPrivate3_continuationFamilyEquiv : SourceDefectFamily ≃ Fin 120 :=
  ((Equiv.prodCongr
    (((finSuccEquiv' (0 : Fin 20)).symm.prodCongr finTwoEquiv.symm).trans finProdFinEquiv)
    (Equiv.refl (Fin 3))).trans finProdFinEquiv)

private def cvqcPrivate3_markedContinuationSettingIndex : MarkedContinuationSetting ≃ Fin (123 * 5^9 * 2^20) :=
  let policy := (Equiv.sumCongr (Equiv.refl (Fin 3)) cvqcPrivate3_continuationFamilyEquiv).trans finSumFinEquiv
  let tape := (Equiv.prodCongr (bitsEquivFin 19) finTwoEquiv.symm).trans finProdFinEquiv
  let request := (Equiv.prodCongr (finFunctionFinEquiv : (Fin 9 → Axis) ≃ Fin (5^9)) tape).trans finProdFinEquiv
  cvqcPrivate3_continuationSettingEquiv.trans ((Equiv.prodCongr policy request).trans finProdFinEquiv)

def markedContinuationSettings : List MarkedContinuationSetting :=
  (List.finRange (123 * 5^9 * 2^20)).map cvqcPrivate3_markedContinuationSettingIndex.symm

theorem markedContinuationSettings_nodup : markedContinuationSettings.Nodup :=
  (List.nodup_finRange _).map cvqcPrivate3_markedContinuationSettingIndex.symm.injective

theorem mem_markedContinuationSettings (t : MarkedContinuationSetting) : t ∈ markedContinuationSettings :=
  List.mem_map.mpr ⟨cvqcPrivate3_markedContinuationSettingIndex t, List.mem_finRange _, Equiv.symm_apply_apply _ _⟩

theorem markedContinuationSettings_length : markedContinuationSettings.length = 123 * 5^9 * 2^20 := by
  rw [markedContinuationSettings, List.length_map, List.length_finRange]

/-- Three dedicated policy codes and a disjoint block for the original
family-bank ordering. The latter retains both the sign and side. -/
def markedContinuationPolicyIndex : SourceSubstitution SourceDefectFamily → Fin (2^7)
  | .ideal => 0
  | .real => 1
  | .abort => 2
  | .paired f => ⟨3 + (sourceDefectFamilyIndex (some f)).val, by
      have := (sourceDefectFamilyIndex (some f)).isLt
      omega⟩

private theorem cvqcPrivate3_markedContinuationPolicyIndex_injective : Function.Injective markedContinuationPolicyIndex := by
  intro a b h
  have hVal := congrArg Fin.val h
  have hTwo : (2 : Fin (2^7)).val = 2 := rfl
  cases a <;> cases b <;> simp only [markedContinuationPolicyIndex, Fin.val_zero, Fin.val_one, hTwo] at hVal
  all_goals first | rfl | (exfalso; omega) | skip
  have hFamily := sourceDefectFamilyIndex.injective (Fin.ext (Nat.add_left_cancel hVal))
  exact congrArg SourceSubstitution.paired (Option.some.inj hFamily)

def markedContinuationPolicyCode (p : SourceSubstitution SourceDefectFamily) : Qubits 7 :=
  (bitsEquivFin 7).symm (markedContinuationPolicyIndex p)

def markedContinuationRecordIndex : (Fin 7 ⊕ (Fin 27 ⊕ (Fin 19 ⊕ Fin 1))) ≃ Fin 54 :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

private def MarkedContinuationSetting.cvqcPrivate3_field (t : MarkedContinuationSetting) : Fin 7 ⊕ (Fin 27 ⊕ (Fin 19 ⊕ Fin 1)) → Bool
  | .inl j => markedContinuationPolicyCode t.policy j
  | .inr (.inl j) => let (site, bit) := markedDefectAxisIndex.symm j; (t.axes site).val.testBit bit.val
  | .inr (.inr (.inl j)) => t.tape j
  | .inr (.inr (.inr _)) => t.phase

def MarkedContinuationSetting.record (t : MarkedContinuationSetting) : Qubits 54 :=
  t.cvqcPrivate3_field ∘ markedContinuationRecordIndex.symm

theorem MarkedContinuationSetting.record_read (t : MarkedContinuationSetting) (i : Fin 7 ⊕ (Fin 27 ⊕ (Fin 19 ⊕ Fin 1))) :
    t.record (markedContinuationRecordIndex i) = t.cvqcPrivate3_field i := by
  simp only [record, Function.comp_apply, Equiv.symm_apply_apply]

theorem MarkedContinuationSetting.record_asList (t : MarkedContinuationSetting) :
    List.ofFn t.record =
      List.ofFn (markedContinuationPolicyCode t.policy) ++ markedDefectAxesCode t.axes ++ List.ofFn t.tape ++ [t.phase] := by
  let fields := Fin.append (markedContinuationPolicyCode t.policy)
    (Fin.append (fun j : Fin 27 => let (site, bit) := markedDefectAxisIndex.symm j; (t.axes site).val.testBit bit.val)
      (Fin.append t.tape (fun _ : Fin 1 => t.phase)))
  have hFields : t.record = fields := by
    funext i
    refine Fin.addCases (motive := fun j : Fin (7 + 47) => t.record j = fields j) ?_ ?_ i
    · intro j
      have hIndex : Fin.castAdd 47 j = markedContinuationRecordIndex (.inl j) := rfl
      rw [hIndex, t.record_read, ← hIndex]
      simp [fields, Fin.append, cvqcPrivate3_field]
    · intro j
      refine Fin.addCases (motive := fun k : Fin (27 + 20) =>
        t.record (Fin.natAdd 7 k) = fields (Fin.natAdd 7 k)) ?_ ?_ j
      · intro k
        have hIndex : Fin.natAdd 7 (Fin.castAdd 20 k) = markedContinuationRecordIndex (.inr (.inl k)) := rfl
        rw [hIndex, t.record_read, ← hIndex]
        simp [fields, Fin.append, cvqcPrivate3_field]
      · intro k
        refine Fin.addCases (motive := fun l : Fin (19 + 1) =>
          t.record (Fin.natAdd 7 (Fin.natAdd 27 l)) = fields (Fin.natAdd 7 (Fin.natAdd 27 l))) ?_ ?_ k
        · intro l
          have hIndex : Fin.natAdd 7 (Fin.natAdd 27 (Fin.castAdd 1 l)) = markedContinuationRecordIndex (.inr (.inr (.inl l))) := rfl
          rw [hIndex, t.record_read, ← hIndex]
          simp [fields, Fin.append, cvqcPrivate3_field]
        · intro l
          have hIndex : Fin.natAdd 7 (Fin.natAdd 27 (Fin.natAdd 19 l)) = markedContinuationRecordIndex (.inr (.inr (.inr l))) := rfl
          rw [hIndex, t.record_read, ← hIndex]
          simp [fields, Fin.append, cvqcPrivate3_field]
  rw [hFields]
  change List.ofFn (n := 7 + (27 + (19 + 1))) fields = _
  simp only [fields, List.ofFn_fin_append, markedDefectAxesCode, List.append_assoc]
  rfl

theorem MarkedContinuationSetting.record_injective : Function.Injective MarkedContinuationSetting.record := by
  intro a b h
  have hField (i) : a.cvqcPrivate3_field i = b.cvqcPrivate3_field i := by
    rw [← a.record_read i, ← b.record_read i, h]
  have hPolicy : a.policy = b.policy := by
    apply cvqcPrivate3_markedContinuationPolicyIndex_injective
    apply (bitsEquivFin 7).symm.injective
    funext j
    exact hField (.inl j)
  have hAxes : a.axes = b.axes := by
    have hDefect : defectRecordBit (a.axes, fun _ => false) = defectRecordBit (b.axes, fun _ => false) := by
      funext i
      rcases i with _ | (⟨site, j⟩ | _)
      · rfl
      · have hAxis := hField (.inr (.inl (markedDefectAxisIndex (site, j))))
        simpa only [cvqcPrivate3_field, Equiv.symm_apply_apply, defectRecordBit] using hAxis
      · rfl
    exact congrArg Prod.fst (defectRecordBit_injective hDefect)
  have hTape : a.tape = b.tape := funext (fun j => hField (.inr (.inr (.inl j))))
  have hPhase : a.phase = b.phase := hField (.inr (.inr (.inr 0)))
  cases a
  cases b
  congr

def MarkedContinuationSetting.word (n : ℕ) (t : MarkedContinuationSetting) : Layered (regularTagWidth n) :=
  nativeMarkedContinuationWord n t.policy t.axes t.tape t.phase

private theorem cvqcPrivate3_memory_size_le (n : ℕ) (p : SourceSubstitution SourceDefectFamily)
    (w : Qubits 19) (phase : Bool) : numInstr (nativeMarkedMemoryWord n p w phase) ≤ 135 := by
  have hTwirl (i : Fin 19) (b : Bool) : numInstr (nativeTwirlOuterTapeWord n i b w) ≤ 133 :=
    nativeTwirlOuterWord_size _ _ _ _
  cases p with
  | real | abort => exact Nat.zero_le _
  | paired f =>
    unfold nativeMarkedMemoryWord
    cases h : f.1.1 with
    | none => simp [h, numInstr]
    | some j =>
      simpa only [h, Option.elim_some] using (hTwirl j f.1.2).trans (show 133 ≤ 135 by decide)
  | ideal =>
    change numInstr (nativeTwirlOuterTapeWord n 18 false w ++ _) ≤ _
    rw [show ∀ a b : Layered (regularTagWidth n), numInstr (a ++ b) = numInstr a + numInstr b from
      fun a b => by simp [numInstr]]
    cases phase
    · exact (Nat.add_le_add_right (hTwirl 18 false) 0).trans (by decide)
    · exact Nat.add_le_add_right (hTwirl 18 false) 2

theorem MarkedContinuationSetting.word_size_le (n : ℕ) (t : MarkedContinuationSetting) :
    numInstr (t.word n) ≤ 48888 := by
  unfold MarkedContinuationSetting.word nativeMarkedContinuationWord
  rw [show ∀ a b : Layered (regularTagWidth n), numInstr (a ++ b) = numInstr a + numInstr b from
    fun a b => by simp [numInstr]]
  change _ ≤ 135 + 48753
  apply Nat.add_le_add (cvqcPrivate3_memory_size_le _ _ _ _)
  split
  · exact reconstructionCircuit_size_le _ _
  · exact Nat.zero_le _

/-- The four continuation variants are selected from an immutable private
record. The full table has size independent of the prover memory width. -/
def markedContinuationDispatch {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m) : Layered m :=
  NativeWordDispatch.circuit L markedContinuationSettings (fun t => (t.word n).flatten)

theorem markedContinuationDispatch_valid {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m) :
    ∀ l ∈ markedContinuationDispatch L, LayerOk l := NativeWordDispatch.circuit_valid _ _ _

theorem markedContinuationDispatch_size_le {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m)
    (recordBound : ℕ) (hRecord : ∀ t, (L.branch t).pattern.length ≤ recordBound) :
    numInstr (markedContinuationDispatch L) ≤
      (123 * 5^9 * 2^20 * 48888) * (2 * (2 + 35 * (126 * (recordBound + 1) + 92)) + 75) := by
  unfold markedContinuationDispatch
  rw [← markedContinuationSettings_length]
  apply NativeWordDispatch.circuit_numInstr_le _ _ _ 48888 recordBound
  · intro t _
    simpa only [numInstr, List.length_flatten] using t.word_size_le n
  · exact fun t _ => hRecord t

private theorem cvqcPrivate3_flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit, List.flatten_cons, List.map_append]

/-- Projecting a coherent selected-continuation circuit onto its immutable
selector record is exactly running that branch's native continuation. -/
theorem markedContinuationDispatch_apply {n m : ℕ}
    (L : NativeWordDispatch.Layout MarkedContinuationSetting (regularTagWidth n) m)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ t x, dirtySpace x ↔ dirty (L.branch t) x ∨ x (L.branch t).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (selected : MarkedContinuationSetting)
    (hMatch : ∀ t, patternMatches (L.branch t) x = decide (selected = t)) :
    runLayered (markedContinuationDispatch L) ψ x =
      runLayered (Steane.embedCircuit L.data (selected.word n)) ψ x := by
  rw [markedContinuationDispatch, NativeWordDispatch.circuit_apply L _ markedContinuationSettings_nodup
    _ dirtySpace (fun t _ y => hSpace t y) ψ hψ x hx (some selected)]
  · simp only [mem_markedContinuationSettings, if_true, runLayered_eq_runLayer_flatten, cvqcPrivate3_flatten_embed]
  · exact fun t _ => by simpa only [Option.some.injEq] using hMatch t

abbrev MarkedContinuationLayout (n m : ℕ) := NativeWordDispatch.RecordLayout (regularTagWidth n) m 54

def MarkedContinuationLayout.circuit {n m : ℕ} (L : MarkedContinuationLayout n m) : Layered m :=
  markedContinuationDispatch (L.dispatch MarkedContinuationSetting.record)

theorem MarkedContinuationLayout.circuit_apply {n m : ℕ} (L : MarkedContinuationLayout n m)
    (ψ : QState m) (hψ : ∀ x, L.dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬L.dirtySpace x)
    (selected : MarkedContinuationSetting) (hSelected : x ∘ L.record = selected.record) :
    runLayered L.circuit ψ x = runLayered (Steane.embedCircuit L.data (selected.word n)) ψ x := by
  apply markedContinuationDispatch_apply _ L.dirtySpace (fun t y => L.dirtySpace_case t.record y) ψ hψ x hx selected
  intro t
  apply Bool.eq_iff_iff.mpr
  change patternMatches (L.caseLayout t.record) x = true ↔ decide (selected = t) = true
  rw [L.caseLayout_match, hSelected, decide_eq_true_eq]
  exact MarkedContinuationSetting.record_injective.eq_iff

theorem MarkedContinuationLayout.circuit_valid {n m : ℕ} (L : MarkedContinuationLayout n m) :
    ∀ l ∈ L.circuit, LayerOk l := markedContinuationDispatch_valid _

theorem MarkedContinuationLayout.circuit_size_le {n m : ℕ} (L : MarkedContinuationLayout n m) :
    numInstr L.circuit ≤ (123 * 5^9 * 2^20 * 48888) * (2 * (2 + 35 * (126 * 55 + 92)) + 75) :=
  markedContinuationDispatch_size_le _ 54 (fun t => (L.caseLayout_pattern_length t.record).le)

/-- The chronological kept call followed by the actual selector on the
fresh private continuation record, at a fixed complete history fiber. -/
theorem MarkedKeepLayout.circuit_dispatch_fiber {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (hData : C.data = L.defect.data)
    (B : RoundStep n) (anchor : Fin 9) (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ settings)
    (ψ : QState m) (hψ : ∀ x, L.defect.dirtySpace x → ψ x = 0)
    (hHistory : ∀ x, x L.history = true → ψ x = 0)
    (x : Qubits m) (hx : ¬L.defect.dirtySpace x) (hFresh : x L.history = false)
    (hDecoded : x (L.defect.record (.inl 0)) = true → ∀ i : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (L.defect.record (.inr i)) = defectRecordBit decoded (.inr i))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits L.defect.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (z : Qubits (regularTagWidth n))
    (hCont : ∀ y, C.dirtySpace y → runLayered (L.circuit B anchor settings []) ψ y = 0)
    (hContClean : ¬C.dirtySpace (Steane.replaceBits L.defect.data (L.reportedBasis x b) z))
    (hSelected : Steane.replaceBits L.defect.data (L.reportedBasis x b) z ∘ C.record = selected.record) :
    runLayered (L.circuit B anchor settings [] ++ C.circuit) ψ
      (Steane.replaceBits L.defect.data (L.reportedBasis x b) z) =
      runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x (L.defect.record (.inl 0))) b φ) z := by
  rw [show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append .., C.circuit_apply _ hCont _ hContClean selected hSelected, hData]
  have app : L.circuit B anchor settings [] ++ Steane.embedCircuit L.defect.data (selected.word n) =
      L.circuit B anchor settings (selected.word n) := by
    simp [MarkedKeepLayout.circuit, Steane.embedCircuit, List.append_assoc]
  rw [← (show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append ..), app]
  exact L.circuit_fiber B anchor settings hDistinct decoded hDecodedMember ψ hψ hHistory x hx hFresh hDecoded φ hInput b _ z

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedReentry


set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix

/-- Move the reconstructed answer out of the extractor before returning
its quantum state to the original prover coordinates. The extractor
ancillas stay live after the inverse. -/
structure MarkedReentryLayout (n m : ℕ) where
  data : Fin (regularTagWidth n) ↪ Fin m
  answer : Fin 9 ↪ Fin m
  answerOff : ∀ j, answer j ∉ Set.range data

namespace MarkedReentryLayout

private def cvqcPrivate4_copyLayout {n m : ℕ} (L : MarkedReentryLayout n m) : NativeWireGather.Layout m 9 9 where
  input := (retainedLabelLayout n).report.trans L.data
  output := L.answer
  disjoint := fun i j h => L.answerOff j ⟨(retainedLabelLayout n).report i, h⟩
  route := some

private def cvqcPrivate4_clearLayout {n m : ℕ} (L : MarkedReentryLayout n m) : NativeWireGather.Layout m 9 9 where
  input := L.answer
  output := (retainedLabelLayout n).report.trans L.data
  disjoint := fun j i h => L.answerOff j ⟨(retainedLabelLayout n).report i, h.symm⟩
  route := some

def moveLabel {n m : ℕ} (L : MarkedReentryLayout n m) : Layered m :=
  NativeWireGather.circuit L.cvqcPrivate4_copyLayout ++ NativeWireGather.circuit L.cvqcPrivate4_clearLayout

theorem moveLabel_occupied {n m : ℕ} (L : MarkedReentryLayout n m) (ψ : QState m)
    (y : Qubits m) (hy : runLayered L.moveLabel ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ ∀ j, j ∉ Set.range L.data → j ∉ Set.range L.answer → y j = x j := by
  let z := NativeWireGather.gatherBasis L.cvqcPrivate4_clearLayout y
  let x := NativeWireGather.gatherBasis L.cvqcPrivate4_copyLayout z
  rw [moveLabel,show ∀ u v : Layered m, runLayered (u++v) ψ = runLayered v (runLayered u ψ) from
    fun _ _ => List.foldl_append ..,NativeWireGather.run_circuit,NativeWireGather.run_circuit] at hy
  refine ⟨x,hy,fun j hData hAnswer => ?_⟩
  have hOff : j ∉ Set.range L.cvqcPrivate4_clearLayout.output := fun ⟨k,hk⟩ => hData ⟨(retainedLabelLayout n).report k,hk⟩
  exact ((NativeWireGather.gatherBasis_outside L.cvqcPrivate4_copyLayout z j hAnswer).trans
    (NativeWireGather.gatherBasis_outside L.cvqcPrivate4_clearLayout y j hOff)).symm

/-- The protected label moves out before the inverse runs. Its old wires
must be zero because they were extractor workspace. -/
def circuit {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) : Layered m :=
  L.moveLabel ++ Steane.embedCircuit L.data (inverseNativeCircuit (nativeMarkedExtraction B anchor))

private noncomputable def cvqcPrivate4_onSlice {n : ℕ} (v : Qubits 9) (φ : QState (regularTagWidth n)) : QState (regularTagWidth n) :=
  fun y => if y ∘ (retainedLabelLayout n).report = v then φ y else 0

private theorem cvqcPrivate4_copy_fiber {n m : ℕ} (L : MarkedReentryLayout n m)
    (ψ : QState m) (hFresh : ∀ x, (∃ i, x (L.answer i) = true) → ψ x = 0)
    (x : Qubits m) (φ : QState (regularTagWidth n))
    (hφ : ∀ y, ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) y) = φ y)
    (v : Qubits 9) (y : Qubits (regularTagWidth n)) :
    runLayered (NativeWireGather.circuit L.cvqcPrivate4_copyLayout) ψ
      (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y) = cvqcPrivate4_onSlice v φ y := by
  let a := Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y
  let w := NativeWireGather.gatherBasis L.cvqcPrivate4_copyLayout a
  have hBit (j : Fin 9) : w (L.answer j) = xor (v j) (y ((retainedLabelLayout n).report j)) := by
    rw [show w (L.answer j) = _ from NativeWireGather.gatherBasis_output L.cvqcPrivate4_copyLayout a j]
    change xor (a (L.answer j)) (a (L.data ((retainedLabelLayout n).report j))) = _
    exact congrArg₂ xor
      ((Steane.replaceBits_outside _ _ _ _ (L.answerOff j)).trans (Steane.replaceBits_inside _ _ _ _))
      (Steane.replaceBits_inside _ _ _ _)
  change runLayered (NativeWireGather.circuit L.cvqcPrivate4_copyLayout) ψ a = _
  rw [NativeWireGather.run_circuit]
  change ψ w = _
  by_cases hEq : y ∘ (retainedLabelLayout n).report = v
  · rw [cvqcPrivate4_onSlice, if_pos hEq]
    rw [← hφ y]
    apply congrArg ψ
    funext j
    by_cases hj : j ∈ Set.range L.answer
    · obtain ⟨i, rfl⟩ := hj
      rw [hBit, show y ((retainedLabelLayout n).report i) = v i from congrFun hEq i, Bool.xor_self,
        Steane.replaceBits_outside _ _ _ _ (L.answerOff i), Steane.replaceBits_inside]
    · have hw : w j = a j := NativeWireGather.gatherBasis_outside L.cvqcPrivate4_copyLayout a j hj
      rw [hw]
      change Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y j = _
      by_cases hData : j ∈ Set.range L.data
      · obtain ⟨i, rfl⟩ := hData
        simp only [Steane.replaceBits_inside]
      · simp only [Steane.replaceBits_outside _ _ _ _ hData, Steane.replaceBits_outside _ _ _ _ hj]
  · rw [cvqcPrivate4_onSlice, if_neg hEq]
    apply hFresh
    by_contra hZero
    apply hEq
    funext j
    have hFalse : w (L.answer j) = false := by
      cases hb : w (L.answer j)
      · rfl
      · exact False.elim (hZero ⟨j, hb⟩)
    have hX : xor (v j) (y ((retainedLabelLayout n).report j)) = false := (hBit j).symm.trans hFalse
    cases ha : v j <;> cases hb : y ((retainedLabelLayout n).report j) <;> simp [ha, hb] at hX ⊢

private theorem cvqcPrivate4_clearBasis_fiber {n m : ℕ} (L : MarkedReentryLayout n m) (x : Qubits m) (v : Qubits 9)
    (y : Qubits (regularTagWidth n)) :
    let report := (retainedLabelLayout n).report
    let undo := Steane.replaceBits report y (fun i => xor (y (report i)) (v i))
    NativeWireGather.gatherBasis L.cvqcPrivate4_clearLayout (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y) =
      Steane.replaceBits L.data (Steane.replaceBits L.answer x v) undo := by
  let E := (retainedLabelLayout n).report
  let before := Steane.replaceBits L.answer x v
  let a := Steane.replaceBits L.data before y
  let undo := Steane.replaceBits E y (fun i => xor (y (E i)) (v i))
  change NativeWireGather.gatherBasis L.cvqcPrivate4_clearLayout a = Steane.replaceBits L.data before undo
  funext j
  by_cases hj : j ∈ Set.range L.cvqcPrivate4_clearLayout.output
  · obtain ⟨i, rfl⟩ := hj
    rw [NativeWireGather.gatherBasis_output]
    change xor (a (L.data (E i))) (a (L.answer i)) = Steane.replaceBits L.data before undo (L.data (E i))
    have hAnswer : a (L.answer i) = v i :=
      (Steane.replaceBits_outside _ _ _ _ (L.answerOff i)).trans (Steane.replaceBits_inside _ _ _ _)
    simp only [a, undo, hAnswer, Steane.replaceBits_inside]
  · rw [NativeWireGather.gatherBasis_outside _ _ _ hj]
    by_cases hd : j ∈ Set.range L.data
    · obtain ⟨i, rfl⟩ := hd
      have hReport : i ∉ Set.range E := fun ⟨k, hk⟩ => hj ⟨k, congrArg L.data hk⟩
      simp only [a, undo, Steane.replaceBits_inside, Steane.replaceBits_outside _ _ _ _ hReport]
    · simp only [a, Steane.replaceBits_outside _ _ _ _ hd]

/-- Within the answer fiber, moving the label resets the old report before
projecting the chart onto the copied answer. -/
theorem moveLabel_fiber {n m : ℕ} (L : MarkedReentryLayout n m)
    (ψ : QState m) (hFresh : ∀ x, (∃ i, x (L.answer i) = true) → ψ x = 0)
    (x : Qubits m) (φ : QState (regularTagWidth n))
    (hφ : ∀ y, ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) y) = φ y)
    (v : Qubits 9) (y : Qubits (regularTagWidth n)) :
    runLayered L.moveLabel ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y) =
      if y ∘ (retainedLabelLayout n).report = (fun _ => false) then reportSlice (retainedLabelLayout n) v φ y else 0 := by
  rw [moveLabel, show ∀ a c : Layered m, runLayered (a ++ c) ψ = runLayered c (runLayered a ψ) from
    fun _ _ => List.foldl_append .., NativeWireGather.run_circuit, L.cvqcPrivate4_clearBasis_fiber]
  let E := (retainedLabelLayout n).report
  let undo := Steane.replaceBits E y (fun i => xor (y (E i)) (v i))
  rw [L.cvqcPrivate4_copy_fiber ψ hFresh x φ hφ v undo]
  have hRun : undo ∘ E = v ↔ y ∘ E = fun _ => false := by
    constructor
    · intro h
      funext i
      have hi := congrFun h i
      change Steane.replaceBits E y (fun j => xor (y (E j)) (v j)) (E i) = v i at hi
      rw [Steane.replaceBits_inside] at hi
      change y (E i) = false
      cases hy : y (E i) <;> cases hv : v i <;> simp [hy, hv] at hi ⊢
    · intro h
      funext i
      change Steane.replaceBits E y (fun j => xor (y (E j)) (v j)) (E i) = v i
      rw [Steane.replaceBits_inside, show y (E i) = false from congrFun h i, Bool.false_xor]
  change (if undo ∘ E = v then φ undo else 0) = if y ∘ E = (fun _ => false) then _ else 0
  by_cases hClear : y ∘ E = (fun _ => false)
  · rw [if_pos (hRun.mpr hClear), if_pos hClear]
    have hRead : (fun i => xor (y (E i)) (v i)) = v := by
      funext i
      rw [show y (E i) = false from congrFun hClear i, Bool.false_xor]
    exact congrArg (fun z => φ (Steane.replaceBits E y z)) hRead
  · rw [if_neg (fun h => hClear (hRun.mp h)), if_neg hClear]

/-- On the protected reconstructed-answer fiber the reentry circuit runs
the inverse on the projected chart with the report register cleared. -/
theorem circuit_fiber {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9)
    (ψ : QState m) (hFresh : ∀ x, (∃ i, x (L.answer i) = true) → ψ x = 0)
    (x : Qubits m) (φ : QState (regularTagWidth n))
    (hφ : ∀ y, ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x (fun _ => false)) y) = φ y)
    (v : Qubits 9) (z : Qubits (regularTagWidth n)) :
    runLayered (L.circuit B anchor) ψ (Steane.replaceBits L.data (Steane.replaceBits L.answer x v) z) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then reportSlice (retainedLabelLayout n) v φ y else 0) z := by
  let a := Steane.replaceBits L.data (Steane.replaceBits L.answer x v) z
  rw [circuit, show ∀ c d : Layered m, runLayered (c ++ d) ψ = runLayered d (runLayered c ψ) from
    fun _ _ => List.foldl_append .., Steane.runEmbedded_apply]
  have hRead : a ∘ L.data = z := funext (Steane.replaceBits_inside _ _ _)
  have hFiber : (fun y => runLayered L.moveLabel ψ (Steane.replaceBits L.data a y)) =
      (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then reportSlice (retainedLabelLayout n) v φ y else 0) := by
    funext y
    have hReplace : Steane.replaceBits L.data a y = Steane.replaceBits L.data (Steane.replaceBits L.answer x v) y := by
      funext j
      by_cases hj : j ∈ Set.range L.data
      · obtain ⟨i, rfl⟩ := hj
        simp only [Steane.replaceBits_inside]
      · simp only [a, Steane.replaceBits_outside _ _ _ _ hj]
    rw [hReplace]
    exact L.moveLabel_fiber ψ hFresh x φ hφ v y
  change runLayered _ (fun y => runLayered L.moveLabel ψ (Steane.replaceBits L.data a y))
    (a ∘ L.data) = _
  rw [hRead, hFiber]

theorem circuit_valid {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    ∀ l ∈ L.circuit B anchor, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · rcases List.mem_append.mp h with h | h
    · exact NativeWireGather.circuit_valid _ _ h
    · exact NativeWireGather.circuit_valid _ _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (inverseNativeCircuit_layerOk _) l h

theorem circuit_size_le {n m : ℕ} (L : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    numInstr (L.circuit B anchor) ≤ 18 + 7 * numInstr (nativeMarkedExtraction B anchor) := by
  have hAppend (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [circuit, moveLabel, hAppend, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _))
    (inverseNativeCircuit_numInstr_le _)

end MarkedReentryLayout

/-- The inactive real continuation can return to the original wires with
exactly the original post-first-answer amplitude and blank extractor ancillas. -/
theorem run_nativeMarkedExtraction_reentry_real {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (ψ : QState n) :
    runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
      (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)) =
      Steane.onRegister (regularTagInputWire n) ψ := by
  rw [← nativeMarkedExtraction_apply, inverseNativeCircuit_run]


end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedChartReply


set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript ExtendedPauli
open scoped Matrix
open NativePacket (coreWire packetWire withPacket withPacket_embed)

/-- The next original prover response on the live core, with arbitrary
remaining extractor or history coordinates as spectators. -/
noncomputable def nativeChartResponse {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n) (message : Str)
    (ψ : QState m) (raw : Qubits B.outW.length) : QState m :=
  fun x => response (some B) message (fun y => ψ (Steane.replaceBits core x y)) raw (x ∘ core)

theorem nativeChartResponse_apply {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n) (message : Str)
    (ψ : QState m) (raw : Qubits B.outW.length) (x : Qubits m) :
    nativeChartResponse core B message ψ raw x =
      if ∀ j : Fin B.outW.length, x (core (B.outW.get j)) = raw j then
        runLayered (Steane.embedCircuit core (B.nativeResponse message)) ψ x else 0 := by
  rw [Steane.runEmbedded_apply, B.nativeResponse_run]
  simp only [nativeChartResponse, response, project, B.responseMatrix_mulVec]
  rfl

/-- Forgetting the second raw reply preserves the entire incoming Born
weight, including arbitrary chart spectators. -/
theorem nativeChartResponse_sum_bornWeight {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n)
    (message : Str) (ψ : QState m) :
    (∑ raw : Qubits B.outW.length, bornWeight (nativeChartResponse core B message ψ raw)) = bornWeight ψ := by
  classical
  let φ := runLayered (Steane.embedCircuit core (B.nativeResponse message)) ψ
  have hf (x : Qubits m) (raw : Qubits B.outW.length) :
      (∀ j, x (core (B.outW.get j)) = raw j) ↔ (fun j => x (core (B.outW.get j))) = raw :=
    ⟨funext, fun h j => congrFun h j⟩
  calc
    _ = bornWeight φ := by
      unfold bornWeight
      simp_rw [nativeChartResponse_apply, hf, ← show ∀ x : Qubits m,
        φ x = runLayered (Steane.embedCircuit core (B.nativeResponse message)) ψ x from fun _ => rfl]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (fun j => x (core (B.outW.get j)))]
      · simp
      · intro u _ hu
        rw [if_neg (Ne.symm hu), norm_zero, zero_pow (by decide : 2 ≠ 0)]
      · simp
    _ = _ := runLayered_preserves_born_weight _ _

/-- The original prover operation and measured wires extend to a chart
with arbitrary entangled spectators, each copied raw reply retaining exactly
its own Kraus branch. -/
theorem nativeChartResponse_fiber {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n) (message : Str)
    (ψ : QState m) (x : Qubits (m + B.outW.length)) :
    let packetCore := coreWire m B.outW.length
    let word := Steane.embedCircuit packetCore (Steane.embedCircuit core (B.nativeResponse message)) ++ copyReport core B.outW
    runLayered word (withPacket ψ (fun _ => false)) x =
      nativeChartResponse core B message ψ (x ∘ packetWire m B.outW.length) (x ∘ packetCore) := by
  dsimp only
  rw [show ∀ (u v : Layered (m + B.outW.length)) φ,
    runLayered (u ++ v) φ = runLayered v (runLayered u φ) from fun _ _ _ => List.foldl_append ..,
    withPacket_embed, copyReport_withPacket, nativeChartResponse_apply]

private noncomputable def cvqcPrivate5_xorReport {m k : ℕ} (e : Fin k ↪ Fin m) (v : Qubits k) : Equiv.Perm (Qubits m) :=
  let flip := fun x : Qubits m => Steane.replaceBits e x (fun i => xor (x (e i)) (v i))
  have hFlip : Function.Involutive flip := by
    intro x
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j, rfl⟩ := hi
      dsimp only [flip]
      rw [Steane.replaceBits_inside, Steane.replaceBits_inside]
      cases x (e j) <;> cases v j <;> rfl
    · exact (Steane.replaceBits_outside _ _ _ _ hi).trans (Steane.replaceBits_outside _ _ _ _ hi)
  hFlip.toPerm flip

/-- Moving the measured label to protected history and clearing its old
wires preserves total Born weight when the new label is forgotten. -/
theorem clearReport_sum_bornWeight {m k : ℕ} (e : Fin k ↪ Fin m) (ψ : QState m) :
    (∑ v : Qubits k, bornWeight (fun x =>
      if x ∘ e = (fun _ => false) then ψ (Steane.replaceBits e x v) else 0)) = bornWeight ψ := by
  classical
  have hBranch (v : Qubits k) : bornWeight (fun x =>
      if x ∘ e = (fun _ => false) then ψ (Steane.replaceBits e x v) else 0) =
      ∑ y : Qubits m, if y ∘ e = v then ‖ψ y‖ ^ 2 else 0 := by
    unfold bornWeight
    let p := cvqcPrivate5_xorReport e v
    let g (x : Qubits m) : ℝ := ‖if x ∘ e = (fun _ => false) then ψ (Steane.replaceBits e x v) else 0‖ ^ 2
    change (∑ x, g x) = _
    rw [← Equiv.sum_comp p g]
    apply Finset.sum_congr rfl
    intro y _
    have hBit (i : Fin k) : p y (e i) = xor (y (e i)) (v i) := by
      change Steane.replaceBits e y (fun j => xor (y (e j)) (v j)) (e i) = _
      exact Steane.replaceBits_inside e y _ i
    have hCheck : p y ∘ e = (fun _ => false) ↔ y ∘ e = v := by
      constructor
      · intro h
        funext i
        have hi := congrFun h i
        change p y (e i) = false at hi
        rw [hBit] at hi
        change y (e i) = v i
        cases h₀ : y (e i) <;> cases h₁ : v i <;> simp [h₀, h₁] at hi ⊢
      · intro h
        funext i
        have hi : y (e i) = v i := congrFun h i
        change p y (e i) = false
        rw [hBit, hi]
        cases v i <;> rfl
    by_cases h : y ∘ e = v
    · have hBack : Steane.replaceBits e (p y) v = y := by
        funext i
        by_cases hi : i ∈ Set.range e
        · obtain ⟨j, rfl⟩ := hi
          exact (Steane.replaceBits_inside _ _ _ _).trans (congrFun h j).symm
        · rw [Steane.replaceBits_outside _ _ _ _ hi]
          change Steane.replaceBits e y (fun j => xor (y (e j)) (v j)) i = y i
          exact Steane.replaceBits_outside _ _ _ _ hi
      dsimp only [g]
      rw [if_pos (hCheck.mpr h), if_pos h, hBack]
    · simp only [g, if_neg h, if_neg (fun he => h (hCheck.mp he)), norm_zero, zero_pow (by decide : 2 ≠ 0)]
  simp_rw [hBranch]
  rw [Finset.sum_comm]
  unfold bornWeight
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.sum_eq_single (y ∘ e)]
  · simp
  · intro v _ hv
    exact if_neg hv.symm
  · simp

/-- The active marked measurement may leave the reentered core entangled
with the rest of the extractor. The actual second raw response is still
its ordinary Kraus action, in the original core coordinates. -/
theorem run_markedChart_reentry_reply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (v : Qubits 9) (φ : QState (regularTagWidth n))
    (x : Qubits (regularTagWidth n + B.outW.length)) :
    let L := retainedLabelLayout n
    let cleared := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L v φ y else 0
    let inverse := inverseNativeCircuit (nativeMarkedExtraction B anchor)
    let e := regularTagInputWire n
    let packetCore := coreWire (regularTagWidth n) B.outW.length
    let native := inverse ++ Steane.embedCircuit e (B.nativeResponse message)
    runLayered (Steane.embedCircuit packetCore native ++ copyReport e B.outW) (withPacket cleared (fun _ => false)) x =
      nativeChartResponse e B message (runLayered inverse cleared) (x ∘ packetWire (regularTagWidth n) B.outW.length)
        (x ∘ packetCore) := by
  let L := retainedLabelLayout n
  let cleared := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L v φ y else 0
  let inverse := inverseNativeCircuit (nativeMarkedExtraction B anchor)
  let e := regularTagInputWire n
  let packetCore := coreWire (regularTagWidth n) B.outW.length
  let next := Steane.embedCircuit e (B.nativeResponse message)
  dsimp only
  change runLayered (Steane.embedCircuit packetCore (inverse ++ next) ++ copyReport e B.outW)
    (withPacket cleared (fun _ => false)) x = _
  have hEmbed : Steane.embedCircuit packetCore (inverse ++ next) ++ copyReport e B.outW =
      Steane.embedCircuit packetCore inverse ++ (Steane.embedCircuit packetCore next ++ copyReport e B.outW) := by
    simp only [Steane.embedCircuit, List.map_append, List.append_assoc]
  rw [hEmbed, show ∀ (u v : Layered (regularTagWidth n + B.outW.length)) ψ,
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) from fun _ _ _ => List.foldl_append .., withPacket_embed]
  exact nativeChartResponse_fiber e B message (runLayered inverse cleared) x

/-- Combine the selected positive G/B branch with native continuation,
reentry, and the exact second report. This operation handles both active
and inactive marked controls. -/
noncomputable def nativeMarkedRoundBranch {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (selected : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (raw : Qubits B.outW.length) (ψ : QState n) : QState (regularTagWidth n) :=
  let L := retainedLabelLayout n
  let branch := MarkedKeepLayout.signedBranch B anchor decoded active good ψ
  let continued := runLayered (selected.word n) branch
  let cleared := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L label continued y else 0
  nativeChartResponse (regularTagInputWire n) B message
    (runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) cleared) raw

/-- The marked operator branch has the identical computational-basis
amplitude as the inverse chart and raw-bit copy in the physical round. -/
theorem nativeMarkedRoundBranch_fiber {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (selected : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (ψ : QState n) (x : Qubits (regularTagWidth n + B.outW.length)) :
    let chart := runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ)
    let L := retainedLabelLayout n
    let projected := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L label chart y else 0
    let e := regularTagInputWire n
    let core := coreWire (regularTagWidth n) B.outW.length
    let raw := x ∘ packetWire (regularTagWidth n) B.outW.length
    let native := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++ Steane.embedCircuit e (B.nativeResponse message)
    runLayered (Steane.embedCircuit core native ++ copyReport e B.outW) (withPacket projected (fun _ => false)) x =
      nativeMarkedRoundBranch B anchor decoded active good selected message label raw ψ (x ∘ core) :=
  run_markedChart_reentry_reply B anchor message label _ x

/-- The enumeration of all reconstructed answers and second replies
leaves the full positive G/B weight on the corresponding chronological
branch. In particular the final inverse and original prover response do
not change the counted failure marginal. -/
theorem nativeMarkedRoundBranch_sum_bornWeight {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (selected : MarkedContinuationSetting) (message : Str) (ψ : QState n) :
    (∑ label : Qubits 9, ∑ raw : Qubits B.outW.length,
      bornWeight (nativeMarkedRoundBranch B anchor decoded active good selected message label raw ψ)) =
      bornWeight (MarkedKeepLayout.signedBranch B anchor decoded active good ψ) := by
  let e := (retainedLabelLayout n).report
  let branch := MarkedKeepLayout.signedBranch B anchor decoded active good ψ
  let continued := runLayered (selected.word n) branch
  let cleared (v : Qubits 9) := fun x => if x ∘ e = (fun _ => false) then continued (Steane.replaceBits e x v) else 0
  calc
    _ = ∑ v : Qubits 9, bornWeight (cleared v) := by
      apply Finset.sum_congr rfl
      intro v _
      change (∑ raw, bornWeight (nativeChartResponse (regularTagInputWire n) B message
        (runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) (cleared v)) raw)) = _
      rw [nativeChartResponse_sum_bornWeight]
      exact runLayered_preserves_born_weight _ _
    _ = bornWeight continued := clearReport_sum_bornWeight e continued
    _ = _ := runLayered_preserves_born_weight _ _

/-- On the counted bad branch, forgetting all later reports recovers the
literal preparation-projector failure, before reentry or any subsequent
prover operation. -/
theorem nativeMarkedRoundBranch_bad_bornWeight {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (axes : Fin 9 → Axis) (lab : Str) (selected : MarkedContinuationSetting) (message : Str) (ψ : QState n) :
    (∑ label : Qubits 9, ∑ raw : Qubits B.outW.length,
      bornWeight (nativeMarkedRoundBranch B anchor (axes, preparationBits lab) true false selected message label raw ψ)) =
      bornWeight ((1 - canonicalPreparationProjector (Qubits n) axes lab) *ᵥ (sourceSignedDilation B anchor *ᵥ ψ)) := by
  rw [nativeMarkedRoundBranch_sum_bornWeight, ← physicalBadAmplitude_bornWeight]
  apply congrArg (bornWeight (α := Qubits (regularTagWidth n)))
  funext x
  let input := sourceSignedDilation B anchor *ᵥ ψ
  let ℒ := retainedDefectLayout n (preparationBits lab)
  let f := retainedSignedDataChart n input
  have hRun := retainedDefectCircuit_slice axes (preparationBits lab) f (retainedSignedDataChart_clean input) false x
  change (if x (retainedDefectWire n) then 0 else
    f x - applySiteEffects ℒ.rotation axes (preparationBits lab) f (List.finRange 9) x) =
      if x (retainedDefectWire n) then 0 else runLayered (defectCircuit ℒ axes) f x
  by_cases h : x (retainedDefectWire n) = true
  · simp [h]
  · have hFalse := Bool.eq_false_of_not_eq_true h
    have hRestored : Function.update x (retainedDefectWire n) false = x := Function.update_eq_self_iff.mpr hFalse.symm
    rw [hRestored] at hRun
    simp only [h]
    exact hRun.symm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedFamilySecondReport


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

/-- The coherent copied label has been selected. Its live report slots
are zeroed before returning to the original prover coordinates. -/
noncomputable def resetMarkedReport {n : ℕ} (v : Qubits 9) (ψ : QState (regularTagWidth n)) :
    QState (regularTagWidth n) :=
  fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
    reportSlice (retainedLabelLayout n) v ψ y else 0

/-- Selecting and clearing the copied label takes a pure cross term to its exact reset branch. -/
theorem markedReportReset_dyad {n : ℕ} (v : Qubits 9) (ψ φ : QState (regularTagWidth n)) :
    let e := retainedLayoutBasis n
    (markedAnswerRead (n := n) v (Matrix.vecMulVec ψ (star φ))).submatrix e e =
      Matrix.vecMulVec (resetMarkedReport v ψ) (star (resetMarkedReport v φ)) := by
  intro e
  let L := retainedLabelLayout n
  let wire (i : Fin 9) : RetainedMemoryWire n :=
    ⟨L.report i, fun ⟨j,h⟩ => L.reportOffData i j h.symm, L.reportOffFlag i⟩
  let on (p : Bool × RetainedMemory n) : ℂ := if ∀ i, p.2 (wire i) = false then 1 else 0
  let M := ((1 : Matrix (Qubits 9) (Qubits 9) ℂ) ⊗ₖ Matrix.diagonal on)
  have hM : M = Matrix.diagonal (fun p : RetainedBasis n => on p.2) := by
    ext ⟨x,u⟩ ⟨y,w⟩
    by_cases h : x = y <;> by_cases k : u = w <;>
      simp [M,h,k]
  have hWire (x : Qubits (regularTagWidth n)) (i : Fin 9) : (e x).2.2 (wire i) = x (L.report i) := rfl
  have hZero (x : Qubits (regularTagWidth n)) :
      (∀ i, (e x).2.2 (wire i) = false) ↔ x ∘ L.report = (fun _ => false) := by
    simp only [hWire]
    exact ⟨funext,fun h i => congrFun h i⟩
  change (M * retainedReportDensity v (Matrix.vecMulVec ψ (star φ)) * M).submatrix e e = _
  rw [hM]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,on,hZero,retainedReportDensity,Matrix.vecMulVec_apply,
    Pi.star_apply,resetMarkedReport,reportSlice]
  by_cases hx : x ∘ L.report = (fun _ => false) <;> by_cases hy : y ∘ L.report = (fun _ => false) <;>
    simp [L,hx,hy,e]

private noncomputable def cvqcPrivate6_chartReadLinear {m : ℕ} (on : Qubits m → Prop) [DecidablePred on] :
    QState m →ₗ[ℂ] QState m where
  toFun ψ x := if on x then ψ x else 0
  map_add' ψ φ := by
    funext x
    by_cases hx : on x <;> simp [hx]
  map_smul' c ψ := by
    funext x
    by_cases hx : on x <;> simp [hx]

private theorem cvqcPrivate6_chartReadLinear_apply {m : ℕ} (on : Qubits m → Prop) [DecidablePred on]
    (ψ : QState m) (x : Qubits m) : cvqcPrivate6_chartReadLinear on ψ x = if on x then ψ x else 0 := rfl

/-- The second reply acts on the reentered original core with the
whole retained chart as live reference. The actual raw reply is a
projected output of the original second prover stage. -/
noncomputable def nativeMarkedSecondLinear {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (raw : Qubits B.outW.length) :
    QState (regularTagWidth n) →ₗ[ℂ] QState (regularTagWidth n) :=
  let word := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++
    Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message)
  let matchesReport (x : Qubits (regularTagWidth n)) :=
    ∀ j : Fin B.outW.length, x (regularTagInputWire n (B.outW.get j)) = raw j
  (cvqcPrivate6_chartReadLinear matchesReport).comp (nativeCircuitLinear word)

theorem nativeMarkedSecondLinear_apply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (raw : Qubits B.outW.length) (ψ : QState (regularTagWidth n)) :
    nativeMarkedSecondLinear B anchor message raw ψ =
      nativeChartResponse (regularTagInputWire n) B message (runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) ψ) raw := by
  funext x
  let inverse := inverseNativeCircuit (nativeMarkedExtraction B anchor)
  let next := Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message)
  have hAppend : runLayered (inverse ++ next) ψ = runLayered next (runLayered inverse ψ) := List.foldl_append ..
  simp only [nativeMarkedSecondLinear,LinearMap.comp_apply,cvqcPrivate6_chartReadLinear_apply,nativeCircuitLinear_apply,
    nativeChartResponse_apply,hAppend,inverse,next]

/-- After selecting a measured reconstructed label, the original
second raw reply is the same linear continuation of the signed
retained operator on both sides. No first report or quantum reference
is measured again by this operator. -/
theorem nativeMarkedRoundBranch_cross_second {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active left right : Bool) (selected : MarkedContinuationSetting)
    (message : Str) (label : Qubits 9) (raw : Qubits B.outW.length) (ψ φ : QState n) :
    let lv := MarkedKeepLayout.signedBranch B anchor decoded active left ψ
    let rv := MarkedKeepLayout.signedBranch B anchor decoded active right φ
    let X := nativeWordChannel (selected.word n) (Matrix.vecMulVec lv (star rv))
    let e := retainedLayoutBasis n
    let T := (nativeMarkedSecondLinear B anchor message raw).toMatrix'
    Matrix.vecMulVec
      (nativeMarkedRoundBranch B anchor decoded active left selected message label raw ψ)
      (star (nativeMarkedRoundBranch B anchor decoded active right selected message label raw φ)) =
      T * ((markedAnswerRead label X).submatrix e e) * Tᴴ := by
  intro lv rv X e T
  have hRunL : nativeMarkedRoundBranch B anchor decoded active left selected message label raw ψ =
      T *ᵥ resetMarkedReport label (runLayered (selected.word n) lv) := by
    unfold T
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeMarkedSecondLinear_apply]
    rfl
  have hRunR : nativeMarkedRoundBranch B anchor decoded active right selected message label raw φ =
      T *ᵥ resetMarkedReport label (runLayered (selected.word n) rv) := by
    unfold T
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeMarkedSecondLinear_apply]
    rfl
  unfold X
  rw [nativeWordChannel_dyad,markedReportReset_dyad,hRunL,hRunR,
    Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRetainedSecondInstrument


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

def reentryResponseStep {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str) :
    RoundStep (regularTagWidth n) :=
  ⟨[], inverseNativeCircuit (nativeMarkedExtraction B anchor) ++
      Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message),
    B.outW.map (regularTagInputWire n)⟩

def reentryResponseReport {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str) :
    Qubits B.outW.length ≃ Qubits (reentryResponseStep B anchor message).outW.length :=
  Equiv.arrowCongr (finCongr (List.length_map (regularTagInputWire n)).symm) (Equiv.refl Bool)

theorem nativeMarkedSecondLinear_eq_answerOperator {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (message : Str) (raw : Qubits B.outW.length) :
    (nativeMarkedSecondLinear B anchor message raw).toMatrix' =
      answerOperator (reentryResponseStep B anchor message) [] (reentryResponseReport B anchor message raw) := by
  have hVec (ψ : QState (regularTagWidth n)) :
      (nativeMarkedSecondLinear B anchor message raw).toMatrix' *ᵥ ψ =
        (answerOperator (reentryResponseStep B anchor message) [] (reentryResponseReport B anchor message raw)) *ᵥ ψ := by
    rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix',nativeMarkedSecondLinear_apply,answerOperator_apply]
    funext x
    rw [nativeChartResponse_apply]
    have hLoad : loadX ([] : List (Fin (regularTagWidth n))) (padEnc []) ψ = ψ := by
      funext y
      change ψ (fun _ => xor (y _) false) = ψ y
      simp only [Bool.xor_false]
    let undo := inverseNativeCircuit (nativeMarkedExtraction B anchor)
    let send := Steane.embedCircuit (regularTagInputWire n) (B.nativeResponse message)
    have hCirc : runLayered (undo ++ send) ψ = runLayered send (runLayered undo ψ) := List.foldl_append ..
    simp only [reentryResponseStep,hLoad,project,← hCirc,undo,send,
      List.get_eq_getElem,List.getElem_map]
    apply if_congr _ rfl rfl
    constructor
    · intro h j
      exact h (Fin.cast (List.length_map (regularTagInputWire n)) j)
    · intro h j
      exact h (Fin.cast (List.length_map (regularTagInputWire n)).symm j)
  ext x y
  have h := congrFun (hVec (Pi.single y 1)) x
  simpa only [Matrix.mulVec_single_one,Matrix.col_apply] using h

/-- Reentry and the reserved second raw reply form a normalized
instrument on the retained chart for arbitrary incoming data. -/
theorem nativeMarkedSecondLinear_krausFamily {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str) :
    IsKrausFamily (fun raw => (nativeMarkedSecondLinear B anchor message raw).toMatrix') := by
  unfold IsKrausFamily
  simp only [nativeMarkedSecondLinear_eq_answerOperator]
  let K := answerOperator (reentryResponseStep B anchor message) []
  exact (Equiv.sum_comp (reentryResponseReport B anchor message) (fun a => (K a)ᴴ * K a)).trans
    (answerOperator_gram _ _)

/-- An original reply on the core extends unchanged to its initialized
extraction work register, including its measured report coordinates. -/
theorem nativeChartResponse_onRegister {n m : ℕ} (core : Fin n ↪ Fin m) (B : RoundStep n)
    (message : Str) (ψ : QState n) (raw : Qubits B.outW.length) :
    nativeChartResponse core B message (Steane.onRegister core ψ) raw =
      Steane.onRegister core (response (some B) message ψ raw) := by
  funext x
  have hOutside (y : Qubits n) : Steane.outsideZero core (Steane.replaceBits core x y) ↔ Steane.outsideZero core x := by
    constructor
    · intro h i hi
      rw [← Steane.replaceBits_outside core x y i hi]
      exact h i hi
    · intro h i hi
      rw [Steane.replaceBits_outside core x y i hi]
      exact h i hi
  have hInside (y : Qubits n) : Steane.replaceBits core x y ∘ core = y :=
    funext (Steane.replaceBits_inside core x y)
  simp only [nativeChartResponse,Steane.onRegister,hOutside,hInside]
  by_cases hx : Steane.outsideZero core x
  · simp only [if_pos hx]
  · simp only [if_neg hx]
    change response (some B) message 0 raw (x ∘ core) = 0
    have hZero : loadX B.inW (padEnc message) (0 : QState n) = 0 := rfl
    simp only [response,hZero,project]
    have hWord := congrFun (Steane.runLayered_zero B.circ) (x ∘ core)
    change runLayered B.circ (0 : QState n) (x ∘ core) = 0 at hWord
    rw [hWord,ite_self]

/-- A real untouched preparation's extraction and reentry cancel,
leaving exactly the original second reply on the prover's wires. -/
theorem nativeMarkedSecondLinear_real {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (message : Str)
    (raw : Qubits B.outW.length) (ψ : QState n) :
    nativeMarkedSecondLinear B anchor message raw
      (retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ)) =
      Steane.onRegister (regularTagInputWire n) (response (some B) message ψ raw) := by
  rw [nativeMarkedSecondLinear_apply,run_nativeMarkedExtraction_reentry_real,nativeChartResponse_onRegister]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPreparationPrefix


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer HNTest.NativeMeasurement NativeEvalProgram
open scoped Classical

noncomputable section

/-- The original adaptive prefix branches carry the same transcript
and unnormalized core state when later native workspaces are appended. -/
theorem runFrom_adaptivePrefix_appendZero (P : Prover) (scratch : ℕ)
    (steps : List (RoundStep (P.n+scratch))) (next : Transcript → Str) (decision : Transcript → Option Str)
    (z : Option Str) (start count remaining : ℕ)
    (hProgram : ∀ j, start ≤ j → j < start+count →
      steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)))
    (history : Transcript) (ψ : QState P.n) :
    let Q : Prover := ⟨P.n+scratch,steps⟩
    runFrom (adaptiveParty next decision) Q z start (count+remaining) history (appendZeroState ψ scratch) =
      ∑ a : Path P start count,
        let leaf := adaptivePath P next start count a history ψ
        runFrom (adaptiveParty next decision) Q z (start+count) remaining leaf.1 (appendZeroState leaf.2 scratch) := by
  intro Q
  let hWidth := Nat.le_add_right P.n scratch
  let e := Fin.castLEEmb hWidth
  have hLift (s : RoundStep P.n) (msg : Str) (a : Qubits s.outW.length) (u : QState P.n) :
      response (some (widenPipelinePrefixStep hWidth s)) msg (appendZeroState u scratch) (outcomeRemap e s a) =
      appendZeroState (response (some s) msg u a) scratch := by
    let raw := List.ofFn (outcomeRemap e s a)
    have hW := rawResponse_reply (some (widenPipelinePrefixStep hWidth s)) msg (outcomeRemap e s a) (appendZeroState u scratch)
    have hP := rawResponse_reply (some (remapStep e s)) msg (outcomeRemap e s a) (appendZeroState u scratch)
    calc
      _ = rawResponse (some (widenPipelinePrefixStep hWidth s)) msg raw (appendZeroState u scratch) := hW.symm
      _ = rawResponse (some (remapStep e s)) msg raw (appendZeroState u scratch) := rawResponse_widenPipelinePrefixStep ..
      _ = response (some (remapStep e s)) msg (appendZeroState u scratch) (outcomeRemap e s a) := hP
      _ = _ := remapStep_reply_appendZero scratch s msg a u
  induction count generalizing start history ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (adaptiveParty next decision) Q z start remaining history (appendZeroState ψ scratch)
    simp
  | succ k ih =>
    have hProg : Q.steps[start]? = P.steps[start]?.map (widenPipelinePrefixStep hWidth) := hProgram start le_rfl (by omega)
    let cont (raw : Str) (u : QState Q.n) := runFrom (adaptiveParty next decision) Q z (start+1) (k+remaining)
      (history++[(next history,raw)]) u
    have hStep : runFrom (adaptiveParty next decision) Q z start ((k+1)+remaining) history (appendZeroState ψ scratch) =
        ∑ a : Outcome P.steps[start]?,
          cont (reply P.steps[start]? a) (appendZeroState (response P.steps[start]? (next history) ψ a) scratch) := by
      rw [Nat.succ_add]
      change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match Q.steps[start]? with
        | none => cont [] (appendZeroState ψ scratch)
        | some s => ∑ a : Qubits s.outW.length, cont (List.ofFn a)
            (response (some s) (next history) (appendZeroState ψ scratch) a)) = _
      simp only [pow_zero,inv_one,one_mul,Fintype.sum_unique,hProg]
      generalize hs : P.steps[start]? = s
      cases s with
      | none =>
        change cont [] (appendZeroState ψ scratch) = ∑ _ : Unit, cont [] (appendZeroState ψ scratch)
        simp
      | some s =>
        let map : Qubits s.outW.length ≃ Qubits (widenPipelinePrefixStep hWidth s).outW.length := outcomeRemap e s
        let term (a : Qubits (widenPipelinePrefixStep hWidth s).outW.length) :=
          cont (List.ofFn a) (response (some (widenPipelinePrefixStep hWidth s)) (next history) (appendZeroState ψ scratch) a)
        change (∑ a, term a) = _
        rw [← map.sum_comp term]
        apply Finset.sum_congr rfl
        intro a _
        change cont (List.ofFn (map a))
          (response (some (widenPipelinePrefixStep hWidth s)) (next history) (appendZeroState ψ scratch) (map a)) = _
        rw [show List.ofFn (map a) = List.ofFn a from outcomeRemap_word e s a]
        exact congrArg (cont (List.ofFn a)) (hLift s (next history) a ψ)
    rw [hStep]
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start+1) k, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have h := ih (start+1) (fun j hj hk => hProgram j (by omega) (by omega))
      (history++[(next history,reply P.steps[start]? a)]) (response P.steps[start]? (next history) ψ a)
    simpa only [cont,adaptivePath,show start+1+k = start+(k+1) by omega] using h

/-- The widened prover and the original prover have the same outcome
law at the end of their common adaptive prefix. -/
theorem runParty_adaptivePrefix_appendZero (P : Prover) (scratch : ℕ) (steps : List (RoundStep (P.n+scratch)))
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) (count : ℕ)
    (hProgram : ∀ j < count, steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch))) :
    let Q : Prover := ⟨P.n+scratch,steps⟩
    runParty (adaptiveParty next decision) Q count z = runParty (adaptiveParty next decision) P count z := by
  intro Q
  unfold runParty
  have h := runFrom_adaptivePrefix_appendZero P scratch steps next decision z 0 count 0
    (fun j _ hj => hProgram j (by simpa only [Nat.zero_add] using hj)) [] (zeroState P.n)
  simp only [Nat.add_zero,Nat.zero_add,appendZeroState_zeroState] at h
  rw [h,runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next 0 count a [] (zeroState P.n)
  change bornWeight (appendZeroState leaf.2 scratch) * (if decision leaf.1 = z then 1 else 0) =
    if decision leaf.1 = z then bornWeight leaf.2 else 0
  rw [appendZeroState_bornWeight]
  by_cases hf : decision leaf.1 = z <;> simp [hf]

end

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeRoundSerializer HNTest.NativeMeasurement
open scoped Classical

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

theorem appendSharedPipeline_prefix_step (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds i : ℕ) (hi : i < P.steps.length) :
    let scratch := rounds*(d.width A-d.data)
    (appendSharedPipeline A P d hData rounds).steps[i]? =
      P.steps[i]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)) := by
  intro scratch
  let old := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch))
  let newer : List (RoundStep (P.n+scratch)) := List.ofFn fun j : Fin rounds => (sharedPipelineAt A P d hData rounds j).step A
  have hOld : i < old.length := by simpa only [old,List.length_map] using hi
  change (old++newer)[i]? = P.steps[i]?.map _
  rw [List.getElem?_append_left hOld]
  exact List.getElem?_map

/-- The concrete shared Eval prover receives each original preparation
branch in its original core, with all newly allocated intervals clear. -/
theorem runFrom_appendSharedPipeline_preparationPrefix (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds count remaining : ℕ) (hCount : count ≤ P.steps.length)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) :
    let Q := appendSharedPipeline A P d hData rounds
    let scratch := rounds*(d.width A-d.data)
    runParty (adaptiveParty next decision) Q (count+remaining) z =
      ∑ a : Path P 0 count,
        let leaf := adaptivePath P next 0 count a [] (zeroState P.n)
        runFrom (adaptiveParty next decision) Q z count remaining leaf.1 (appendZeroState leaf.2 scratch) := by
  intro Q scratch
  have h := runFrom_adaptivePrefix_appendZero P scratch Q.steps next decision z 0 count remaining
    (fun j _ hj => appendSharedPipeline_prefix_step A P d hData rounds j ((by simpa only [Nat.zero_add] using hj : j < count).trans_le hCount))
    [] (zeroState P.n)
  simp only [appendZeroState_zeroState,Nat.zero_add] at h
  exact h

/-- Evaluating only the original preparation decision gives the same
probability before and after the shared Eval prover is appended. -/
theorem runParty_appendSharedPipeline_preparation (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds count : ℕ) (hCount : count ≤ P.steps.length)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) :
    runParty (adaptiveParty next decision) (appendSharedPipeline A P d hData rounds) count z =
      runParty (adaptiveParty next decision) P count z := by
  exact runParty_adaptivePrefix_appendZero P _ (appendSharedPipeline A P d hData rounds).steps next decision z count
    (fun j hj => appendSharedPipeline_prefix_step A P d hData rounds j (hj.trans_le hCount))

/-- The accepted front of the final shared interpreter is the original
honest preparation experiment, on the same private tape. -/
theorem runParty_appendSharedPipeline_originalFront (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (front V : ClassicalVerifier) (x tape : Str) (hRounds : front.rounds x = P.steps.length)
    (hCap : V.msgBound x = front.msgBound x)
    (hNext : ∀ tr : Transcript, tr.length < front.rounds x →
      V.next (V.view x tape tr) = front.next (front.view x tape tr)) (z : Option Str) :
    let Q := appendSharedPipeline A P.appendDisclosure d hData rounds
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let finish := fun tr => front.output (front.view x tape tr)
    runParty (adaptiveParty next finish) Q (front.rounds x) z = runParty (front.party x tape) P (front.rounds x) z := by
  intro Q next finish
  let scratch := rounds*(d.width A-d.data)
  have hPrefix (j : ℕ) (hj : j < front.rounds x) :
      Q.steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)) := by
    have hJ : j < P.steps.length := hRounds ▸ hj
    have hOld : j < P.appendDisclosure.steps.length := by rw [Prover.appendDisclosure_rounds]; omega
    have h := appendSharedPipeline_prefix_step A P.appendDisclosure d hData rounds j hOld
    change Q.steps[j]? = P.appendDisclosure.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n scratch)) at h
    have he : P.appendDisclosure.steps[j]? = P.steps[j]? := List.getElem?_append_left hJ
    rw [he] at h
    exact h
  have hCore := runParty_adaptivePrefix_appendZero P scratch Q.steps next finish z (front.rounds x) hPrefix
  have hParty : runParty (adaptiveParty next finish) P (front.rounds x) z = runParty (front.party x tape) P (front.rounds x) z := by
    unfold runParty
    apply runFrom_congr_prefix P next (fun tr => (front.next (front.view x tape tr)).take (front.msgBound x)) finish finish
    · intro tail ht
      change tail.length < front.rounds x at ht
      simp only [List.nil_append]
      change (V.next (V.view x tape tail)).take (V.msgBound x) = _
      rw [hNext tail ht,hCap]
    · intros
      rfl
  exact hCore.trans hParty

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedProtocolCore


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement Steane
open scoped Classical

noncomputable section

/-- A complete padded report on the original prover core. All encoded
shared interpreter workspaces have been eliminated from this map. -/
def sharedEvalCoreStep {core gates reports : ℕ} (ψ : QState core)
    (record : SharedEvalRecord core gates reports) : QState core :=
  let e := Fin.castLEEmb record.dataFits
  fun x => if desiredReport record.circuit.outW (x ∘ e) = record.reply then
    runLayered (embedCircuit e record.circuit.circ) ψ x else 0

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate9_work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)

private abbrev cvqcPrivate9_sharedProver :=
  appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- In a direct physical Eval round, the original ordered report is
computed on the core and every appended interpreter interval factors out. -/
theorem sharedEvalDirectStep_appendZero (ψ : QState P.n)
    (r : Fin rounds × SharedEvalRecord P.n gates reports) :
    sharedEvalDirectStep M P gates reports rounds (appendZeroState ψ (cvqcPrivate9_work M P gates reports rounds)) r =
      appendZeroState (sharedEvalCoreStep ψ r.2) (cvqcPrivate9_work M P gates reports rounds) := by
  let q := cvqcPrivate9_work M P gates reports rounds
  let E := r.2.circuit
  let e : Fin E.N ↪ Fin P.n := Fin.castLEEmb r.2.dataFits
  let c : Fin P.n ↪ Fin (P.n+q) := Fin.castLEEmb (Nat.le_add_right P.n q)
  let g : Fin E.N ↪ Fin (P.n+q) := e.trans c
  funext x
  change Qubits (P.n+q) at x
  have hCore (u : Qubits E.N) : replaceBits g x u ∘ c = replaceBits e (x ∘ c) u := by
    funext j
    by_cases h : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := h
      exact (replaceBits_inside g x u i).trans (replaceBits_inside e (x ∘ c) u i).symm
    · have hOutside : c j ∉ Set.range g := by
        rintro ⟨i,hi⟩
        exact h ⟨i,c.injective hi⟩
      exact (replaceBits_outside g x u (c j) hOutside).trans (replaceBits_outside e (x ∘ c) u j h).symm
  have hWork (u : Qubits E.N) : replaceBits g x u ∘ Fin.natAdd P.n = x ∘ Fin.natAdd P.n := by
    funext j
    apply replaceBits_outside
    rintro ⟨i,hi⟩
    have he := congrArg Fin.val hi
    change (e i).val = P.n+j.val at he
    have h := (e i).isLt
    omega
  let a := zeroState q (x ∘ Fin.natAdd P.n)
  have hFiber : (fun u => appendZeroState ψ q (replaceBits g x u)) =
      a • (fun u => ψ (replaceBits e (x ∘ c) u)) := by
    funext u
    change ψ (replaceBits g x u ∘ c) * zeroState q (replaceBits g x u ∘ Fin.natAdd P.n) = _
    rw [hCore,hWork]
    exact mul_comm _ _
  change (if desiredReport E.outW (x ∘ g) = r.2.reply then runLayered (embedCircuit g E.circ) (appendZeroState ψ q) x else 0) =
    (if desiredReport E.outW ((x ∘ c) ∘ e) = r.2.reply then runLayered (embedCircuit e E.circ) ψ (x ∘ c) else 0)*a
  rw [runEmbedded_apply g E.circ (appendZeroState ψ q) x,runEmbedded_apply e E.circ ψ (x ∘ c),hFiber,runLayered_smul]
  change (if desiredReport E.outW (x ∘ g) = r.2.reply then
    a * runLayered E.circ (fun u => ψ (replaceBits e (x ∘ c) u)) (x ∘ g) else 0) = _
  by_cases h : desiredReport E.outW (x ∘ g) = r.2.reply
  · rw [if_pos h,if_pos (show desiredReport E.outW ((x ∘ c) ∘ e) = r.2.reply from h),mul_comm]
    rfl
  · rw [if_neg h,if_neg (show desiredReport E.outW ((x ∘ c) ∘ e) ≠ r.2.reply from h),zero_mul]

/-- A chronological physical continuation can be evaluated on the original
core without changing a single raw report or the accepted branch weight. -/
theorem sharedEvalDirect_fold_core (records : List (Fin rounds × SharedEvalRecord P.n gates reports)) (ψ : QState P.n) :
    bornWeight (records.foldl (sharedEvalDirectStep M P gates reports rounds)
      (appendZeroState ψ (cvqcPrivate9_work M P gates reports rounds))) =
      bornWeight (records.foldl (fun state r => sharedEvalCoreStep state r.2) ψ) := by
  induction records generalizing ψ with
  | nil => exact appendZeroState_bornWeight _ _
  | cons r rs ih =>
    rw [List.foldl_cons,List.foldl_cons,sharedEvalDirectStep_appendZero]
    exact ih _

theorem sharedEval_initialWorkspace (ψ : QState P.n) (i : Fin rounds) :
    (sharedEvalPlacement M P gates reports rounds i).WorkspaceZero M.toTM2ComputableAux
      (appendZeroState ψ (cvqcPrivate9_work M P gates reports rounds)) := by
  let q := cvqcPrivate9_work M P gates reports rounds
  intro x hx j hj _
  change Qubits (P.n+q) at x
  change Fin (P.n+q) at j
  change appendZeroState ψ q x ≠ 0 at hx
  have hFirst : P.n ≤ j.val := by
    change P.n+i.val*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n) ≤ j.val at hj
    omega
  let t : Fin q := ⟨j.val-P.n,by have h := j.isLt; change j.val < P.n+q at h; omega⟩
  have hJ : Fin.natAdd P.n t = j := Fin.ext (by change P.n+(j.val-P.n) = j.val; omega)
  have hZero : x ∘ Fin.natAdd P.n = fun _ => false := by
    by_contra h
    apply hx
    change ψ (x ∘ Fin.castAdd q) * (if x ∘ Fin.natAdd P.n = (fun _ : Fin q => false) then 1 else 0) = 0
    rw [if_neg h,mul_zero]
  have hAt : x (Fin.natAdd P.n t) = false := congrFun hZero t
  rw [hJ] at hAt
  exact hAt

/-- After any fixed original preparation history, evaluate the actual
shared continuation on an arbitrary vector with fresh interpreter work.
Each accepted path uses its checked commands on the original core. -/
theorem runFrom_sharedEvalCorePaths_with (next : Transcript → Str) (decide : Transcript → Option Str)
    (symbol : Str) (history : Transcript) (certified : Transcript → ℕ → SharedEvalCommand P.n gates → Prop)
    (hCertified : ∀ a : Path (cvqcPrivate9_sharedProver M P gates reports rounds) P.steps.length rounds,
      let rows := adaptiveRecords (cvqcPrivate9_sharedProver M P gates reports rounds) next P.steps.length rounds a history
      let last := history ++ rows.map Prod.snd
      decide last = some symbol → ∀ i : Fin rounds,
        ∃ cmd : SharedEvalCommand P.n gates,
          next (last.take (history.length+i.val)) = evalProgram P.n gates reports cmd.circuit cmd.dataFits ∧
          certified last i.val cmd)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let Q := cvqcPrivate9_sharedProver M P gates reports rounds
    let rows (a : Path Q P.steps.length rounds) := adaptiveRecords Q next P.steps.length rounds a history
    let last a := history ++ (rows a).map Prod.snd
    ∃ records : Path Q P.steps.length rounds → List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ a, decide (last a) = some symbol →
        rows a = (records a).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records a).Pairwise (fun a b => a.1 < b.1) ∧
        ∀ r ∈ records a, certified (last a) r.1.val r.2.toCommand) ∧
      ∀ ψ : QState P.n,
        runFrom (adaptiveParty next decide) Q (some symbol) P.steps.length rounds history
            (appendZeroState ψ (cvqcPrivate9_work M P gates reports rounds)) =
          ∑ a : Path Q P.steps.length rounds,
            if decide (last a) = some symbol then
              bornWeight ((records a).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) ψ) else 0 := by
  intro Q rows last
  have hRecord (a : Path Q P.steps.length rounds) :
      ∃ records : List (Fin rounds × SharedEvalRecord P.n gates reports), decide (last a) = some symbol →
        rows a = records.map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        records.Pairwise (fun a b => a.1 < b.1) ∧ ∀ r ∈ records, certified (last a) r.1.val r.2.toCommand := by
    by_cases h : decide (last a) = some symbol
    · choose command hMessage hCert using hCertified a h
      have hRows (i : Fin rounds) :
          let row := (rows a)[i.val]'(by rw [show (rows a).length = rounds from adaptiveRecords_length ..]; exact i.isLt)
          row.2.1 = evalProgram P.n gates reports (command i).circuit (command i).dataFits := by
        intro row
        have hAt : (rows a)[i.val]? = some row := List.getElem?_eq_getElem _
        exact ((adaptiveRecords_at Q next P.steps.length rounds a history i.val row hAt).2.1).trans (hMessage i)
      obtain ⟨records,hRows,hOrder,hInfo⟩ := sharedEvalRecordsOfAdaptivePath_with M P gates reports rounds next 0 rounds
        (by simp) a history command hRows (certified (last a)) (by simpa only [Nat.zero_add] using hCert)
      exact ⟨records,fun _ => ⟨hRows,hOrder,hInfo⟩⟩
    · exact ⟨[],fun he => (h he).elim⟩
  choose records hRecords using hRecord
  refine ⟨records,hRecords,?_⟩
  intro ψ
  let full := appendZeroState ψ (cvqcPrivate9_work M P gates reports rounds)
  have hLast (a : Path Q P.steps.length rounds) :
      (adaptivePath Q next P.steps.length rounds a history full).1 = last a :=
    congrArg Prod.fst (adaptivePath_eq_replay Q next P.steps.length rounds a history full)
  rw [sharedEvalAdaptiveAcceptedOutput_eq M P gates reports rounds next decide symbol P.steps.length rounds history full records
    (fun a h => by
      rw [hLast a] at h
      obtain ⟨hRow,hOrder,_⟩ := hRecords a h
      exact ⟨hRow,hOrder,fun r _ => sharedEval_initialWorkspace M P gates reports rounds ψ r.1⟩) hDecoder]
  apply Finset.sum_congr rfl
  intro a _
  change (if decide (adaptivePath Q next P.steps.length rounds a history full).1 = some symbol then
    bornWeight ((records a).foldl (sharedEvalDirectStep M P gates reports rounds) full) else 0) = _
  rw [hLast]
  by_cases h : decide (last a) = some symbol
  · rw [if_pos h,if_pos h]
    exact sharedEvalDirect_fold_core M P gates reports rounds (records a) ψ
  · rw [if_neg h,if_neg h]

/-- The literal honest histogram uses preparation branches on the original
prover, followed by padded direct circuits on that same core. The native
interpreter's workspace and quantum measurement copies contribute no extra
weight to any accepted trajectory. -/
theorem outDist_eq_sharedEvalCorePaths_with (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports certified)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let Q := cvqcPrivate9_sharedProver M P gates reports rounds
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let rows tape a (b : Path Q P.steps.length rounds) := adaptiveRecords Q (next tape) P.steps.length rounds b (init tape a).1
    let terminal tape a b := (init tape a).1 ++ (rows tape a b).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → Path Q P.steps.length rounds →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a b, decide tape (terminal tape a b) = some symbol →
        rows tape a b = (records tape a b).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        ∀ r ∈ records tape a b, certified (List.ofFn tape) (terminal tape a b) (P.steps.length+r.1.val) r.2.toCommand) ∧
      outDist V Q lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ b : Path Q P.steps.length rounds,
          if decide tape (terminal tape a b) = some symbol then
            bornWeight ((records tape a b).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x Q next decide init rows terminal
  let q := cvqcPrivate9_work M P gates reports rounds
  have hInit (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) : (init tape a).1.length = P.steps.length := by
    have h := adaptivePath_eq_replay P (next tape) 0 P.steps.length a [] (zeroState P.n)
    change (init tape a).1.length = _
    rw [show init tape a = _ from h,List.nil_append,List.length_map,adaptiveRecords_length]
  have hCertified (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) (b : Path Q P.steps.length rounds)
      (hOut : decide tape (terminal tape a b) = some symbol) (i : Fin rounds) :
      ∃ cmd : SharedEvalCommand P.n gates,
        next tape ((terminal tape a b).take ((init tape a).1.length+i.val)) =
          evalProgram P.n gates reports cmd.circuit cmd.dataFits ∧
        certified (List.ofFn tape) (terminal tape a b) (P.steps.length+i.val) cmd := by
      have hLength : (terminal tape a b).length = V.rounds x := by
        change ((init tape a).1++(rows tape a b).map Prod.snd).length = _
        rw [List.length_append,List.length_map,hInit,show (rows tape a b).length = rounds from adaptiveRecords_length ..,
          show V.rounds x = P.steps.length+rounds from hRounds]
      have hAccept : (V.output (V.view x (List.ofFn tape) (terminal tape a b))).isSome = true := by
        change (decide tape (terminal tape a b)).isSome = true
        rw [hOut]
        rfl
      have hi : P.steps.length+i.val < (terminal tape a b).length := by
        rw [hLength,show V.rounds x = P.steps.length+rounds from hRounds]
        exact Nat.add_lt_add_left i.isLt _
      obtain ⟨cmd,_,he,hc⟩ := hSpec (List.ofFn tape) (terminal tape a b) (P.steps.length+i.val)
        hLength (Nat.le_add_right ..) hi hAccept
      rw [hInit]
      exact ⟨cmd,he,hc⟩
  have hTail (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) :
      ∃ records : Path Q P.steps.length rounds → List (Fin rounds × SharedEvalRecord P.n gates reports),
        (∀ b, decide tape (terminal tape a b) = some symbol →
          rows tape a b = (records b).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
          ∀ r ∈ records b, certified (List.ofFn tape) (terminal tape a b) (P.steps.length+r.1.val) r.2.toCommand) ∧
        runFrom (adaptiveParty (next tape) (decide tape)) Q (some symbol) P.steps.length rounds (init tape a).1
            (appendZeroState (init tape a).2 q) =
          ∑ b : Path Q P.steps.length rounds,
            if decide tape (terminal tape a b) = some symbol then
              bornWeight ((records b).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
    obtain ⟨records,hRecords,hMass⟩ := runFrom_sharedEvalCorePaths_with M P gates reports rounds (next tape) (decide tape) symbol
      (init tape a).1 (fun tr k => certified (List.ofFn tape) tr (P.steps.length+k)) (hCertified tape a) hDecoder
    exact ⟨records,fun b h => ⟨(hRecords b h).1,(hRecords b h).2.2⟩,hMass (init tape a).2⟩
  choose records hRecords hMass using hTail
  refine ⟨records,hRecords,?_⟩
  unfold outDist
  rw [hRounds]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  let d := sharedEvalBounds M P.n gates reports
  change runParty (adaptiveParty (next tape) (decide tape)) Q (P.steps.length+rounds) (some symbol) = _
  rw [runFrom_appendSharedPipeline_preparationPrefix M.toTM2ComputableAux P d rfl rounds P.steps.length rounds le_rfl]
  apply Finset.sum_congr rfl
  intro a _
  exact hMass tape a

/-- Evaluate the actual honest output on the original core. -/
theorem outDist_eq_sharedEvalCorePaths (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let Q := cvqcPrivate9_sharedProver M P gates reports rounds
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let rows tape a (b : Path Q P.steps.length rounds) := adaptiveRecords Q (next tape) P.steps.length rounds b (init tape a).1
    let terminal tape a b := (init tape a).1 ++ (rows tape a b).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → Path Q P.steps.length rounds →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a b, decide tape (terminal tape a b) = some symbol →
        rows tape a b = (records tape a b).map (sharedEvalLiteralRecord M P gates reports rounds)) ∧
      outDist V Q lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ b : Path Q P.steps.length rounds,
          if decide tape (terminal tape a b) = some symbol then
            bornWeight ((records tape a b).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x Q next decide init rows terminal
  obtain ⟨records,hRecords,hMass⟩ := outDist_eq_sharedEvalCorePaths_with M P gates reports rounds V lam C symbol
    hRounds _ hSpec.toWith hDecoder
  exact ⟨records,fun tape a b h => (hRecords tape a b h).1,hMass⟩

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedCorePlacement


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement NativeRoundSerializer Steane
open scoped Classical

noncomputable section

/-- A physical command with a compact circuit on the allocated active wires. -/
def SharedEvalCommand.PlacedOn {n m gates : ℕ} (e : Fin n ↪ Fin m) (large : SharedEvalCommand m gates) : Prop :=
  ∃ small : SharedEvalCommand n gates,
    let place := (Fin.castLEEmb small.dataFits).trans e
    large.circuit = fullEval (embedCircuit place small.circuit.circ) (small.circuit.outW.map place)

/-- Match a physically placed command and its exact report to the command
on the active computation wires. The remaining core can be entangled. -/
def SharedEvalRecord.Placed {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : SharedEvalRecord n localGates reports) (large : SharedEvalRecord m gates reports) : Prop :=
  let localWires := Fin.castLEEmb small.dataFits
  let physicalWires := Fin.castLEEmb large.dataFits
  embedCircuit physicalWires large.circuit.circ = embedCircuit e (embedCircuit localWires small.circuit.circ) ∧
    large.circuit.outW.map physicalWires = (small.circuit.outW.map localWires).map e ∧ large.reply = small.reply

/-- Placing a local Eval circuit retains the complete padded report word. -/
theorem SharedEvalRecord.placed_of_embed {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : SharedEvalRecord n localGates reports) (large : SharedEvalRecord m gates reports)
    (hCircuit : large.circuit = fullEval (embedCircuit ((Fin.castLEEmb small.dataFits).trans e) small.circuit.circ)
      (small.circuit.outW.map ((Fin.castLEEmb small.dataFits).trans e)))
    (hReply : large.reply = small.reply) : small.Placed e large := by
  obtain ⟨E,hData,hGates,a⟩ := large
  dsimp only at hCircuit hReply
  subst E
  have hId : Fin.castLEEmb hData = Function.Embedding.refl (Fin m) := rfl
  unfold SharedEvalRecord.Placed
  dsimp only
  rw [hId]
  refine ⟨?_,?_,hReply⟩
  · simp only [embedCircuit,List.map_map,Function.comp_def]
    apply List.map_congr_left
    intro layer _
    apply List.map_congr_left
    intro instr _
    cases instr <;> rfl
  · rw [List.map_map,List.map_map]
    rfl

theorem SharedEvalRecord.placed_of_command {n m gates reports : ℕ} (e : Fin n ↪ Fin m)
    (large : SharedEvalRecord m gates reports) (h : large.toCommand.PlacedOn e) :
    ∃ small : SharedEvalRecord n gates reports, small.Placed e large := by
  obtain ⟨cmd,hCmd⟩ := h
  let small : SharedEvalRecord n gates reports := ⟨cmd.circuit,cmd.dataFits,cmd.gatesFit,large.reply⟩
  exact ⟨small,small.placed_of_embed e large hCmd rfl⟩

private theorem cvqcPrivate10_desiredReport_map {n m reports : ℕ} (w : List (Fin n)) (e : Fin n ↪ Fin m) (x : Qubits m) :
    desiredReport (reports := reports) (w.map e) x = desiredReport w (x ∘ e) := by
  funext i
  simp only [desiredReport,List.getElem?_map,Option.map_map]

/-- A physical report applies the same reduced operator to each untouched
spectator fiber, including on arbitrary entangled input. -/
theorem SharedEvalRecord.Placed.step_fiber {n m gates localGates reports : ℕ} {e : Fin n ↪ Fin m}
    {small : SharedEvalRecord n localGates reports} {large : SharedEvalRecord m gates reports}
    (hPlace : small.Placed e large) (ψ : QState m) (outside : {j : Fin m // j ∉ Set.range e} → Bool) :
    let chart := wireSubsetBasisEquiv e
    (fun x => sharedEvalCoreStep ψ large (chart.symm (x,outside))) =
      sharedEvalCoreStep (fun x => ψ (chart.symm (x,outside))) small := by
  intro chart
  obtain ⟨hCircuit,hOutput,hReply⟩ := hPlace
  let p := Fin.castLEEmb small.dataFits
  let q := Fin.castLEEmb large.dataFits
  funext x
  let y := chart.symm (x,outside)
  have hData : y ∘ e = x := congrArg Prod.fst (chart.apply_symm_apply (x,outside))
  have hWork (a : Qubits n) : replaceBits e y a = chart.symm (a,outside) := by
    apply chart.injective
    rw [chart.apply_symm_apply]
    apply Prod.ext
    · funext j
      exact replaceBits_inside e y a j
    · funext j
      exact (replaceBits_outside e y a j.val j.property).trans
        (congrFun (congrArg Prod.snd (chart.apply_symm_apply (x,outside))) j)
  change (if desiredReport large.circuit.outW (y ∘ q) = large.reply then
    runLayered (embedCircuit q large.circuit.circ) ψ y else 0) =
    if desiredReport small.circuit.outW (x ∘ p) = small.reply then
      runLayered (embedCircuit p small.circuit.circ) (fun z => ψ (chart.symm (z,outside))) x else 0
  have hRaw : desiredReport (reports := reports) large.circuit.outW (y ∘ q) =
      desiredReport small.circuit.outW (x ∘ p) := by
    rw [← cvqcPrivate10_desiredReport_map large.circuit.outW q y,hOutput,cvqcPrivate10_desiredReport_map, hData,cvqcPrivate10_desiredReport_map]
  rw [hCircuit,hRaw,hReply,runEmbedded_apply,hData,show (fun a => ψ (replaceBits e y a)) = _ from funext (fun a => congrArg ψ (hWork a))]

/-- Summing over spectators recovers exactly the full path Born weight.
The same physical record order is used on every reduced fiber. -/
theorem sharedEvalCoreFold_placed_weight {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ : QState m) :
    let chart := wireSubsetBasisEquiv e
    bornWeight (large.foldl sharedEvalCoreStep ψ) =
      ∑ outside : {j : Fin m // j ∉ Set.range e} → Bool,
        bornWeight (small.foldl sharedEvalCoreStep (fun x => ψ (chart.symm (x,outside)))) := by
  intro chart
  have hFiber (outside : {j : Fin m // j ∉ Set.range e} → Bool) :
      (fun x => large.foldl sharedEvalCoreStep ψ (chart.symm (x,outside))) =
        small.foldl sharedEvalCoreStep (fun x => ψ (chart.symm (x,outside))) := by
    induction hPlaced generalizing ψ with
    | nil => rfl
    | cons h _ ih => rw [List.foldl_cons,List.foldl_cons,ih, h.step_fiber]
  let mass (p : Qubits n × ({j : Fin m // j ∉ Set.range e} → Bool)) :=
    ‖large.foldl sharedEvalCoreStep ψ (chart.symm p)‖ ^ 2
  calc
    _ = ∑ p, mass p := (chart.symm.sum_comp (fun x => ‖large.foldl sharedEvalCoreStep ψ x‖ ^ 2)).symm
    _ = ∑ s : {j : Fin m // j ∉ Set.range e} → Bool, ∑ x : Qubits n, mass (x,s) := by
      rw [Fintype.sum_prod_type,Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      change bornWeight (fun x => large.foldl sharedEvalCoreStep ψ (chart.symm (x,s))) = _
      rw [hFiber s]

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedRealRound


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 750000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli NativeFixedTranscript
open NativePacket (coreWire packetWire withPacket withPacket_embed)
open scoped Matrix

private theorem cvqcPrivate11_clear_unused_report {m : ℕ} (L : LabelLayout m) (φ : QState m)
    (hZero : ∀ y j, y (L.report j) = true → φ y = 0) :
    (fun y => if y ∘ L.report = (fun _ => false) then reportSlice L (fun _ => false) φ y else 0) = φ := by
  funext y
  by_cases h : y ∘ L.report = (fun _ => false)
  · rw [if_pos h, reportSlice, ← h, Steane.replaceBits_restrict]
  · rw [if_neg h]
    have hBit : ∃ j, y (L.report j) = true := by
      by_contra hn
      apply h
      funext j
      cases hj : y (L.report j)
      · exact hj
      · exact (hn ⟨j, hj⟩).elim
    obtain ⟨j, hj⟩ := hBit
    exact (hZero y j hj).symm

private theorem cvqcPrivate11_report_clean_of_signed {n : ℕ} (u : MinusBasis 9 (Qubits n) → ℂ)
    (y : Qubits (regularTagWidth n)) (j : Fin 9) (h : y ((retainedLabelLayout n).report j) = true) :
    retainedSignedDataChart n u y = 0 := by
  let k : Fin regularTagCount := Fin.castLE (by decide : 10 ≤ regularTagCount) j.succ
  exact retainedSignedDataChart_clean u y k h

/-- The inactive physical measurement admits the blank recorded outcome
and leaves the full signed input chart on that fiber. -/
theorem signedBranch_inactive_blank {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (ψ : QState n) :
    MarkedKeepLayout.signedBranch B anchor decoded false false ψ =
      retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ ψ) := by
  let u := sourceSignedDilation B anchor *ᵥ ψ
  funext y
  by_cases h : y (retainedDefectWire n) = true
  · have hZero : retainedSignedDataChart n u y = 0 := retainedSignedDataChart_clean u y 1 h
    simp only [MarkedKeepLayout.signedBranch, h, if_true]
    exact hZero.symm
  · simp only [MarkedKeepLayout.signedBranch, h, if_false, Bool.false_eq_true]

theorem MarkedContinuationSetting.word_eq_nil_of_real (n : ℕ) (R : MarkedContinuationSetting)
    (h : R.policy = .real) : R.word n = [] := by
  simp [MarkedContinuationSetting.word, nativeMarkedContinuationWord, nativeMarkedMemoryWord, markedReconstructsLabel, h]

/-- A real or test branch passes through the native chart, records its
blank private outcomes, and restores the original prover input before its
next native operation. -/
theorem run_realMarkedRound_reentry {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (R : MarkedContinuationSetting) (h : R.policy = .real)
    (next : Layered n) (ψ : QState n) :
    let L := retainedLabelLayout n
    let after := runLayered (R.word n) (MarkedKeepLayout.signedBranch B anchor decoded false false ψ)
    let projected := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L (fun _ => false) after y else 0
    runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor) ++
      Steane.embedCircuit (regularTagInputWire n) next) projected =
      Steane.onRegister (regularTagInputWire n) (runLayered next ψ) := by
  dsimp only
  rw [R.word_eq_nil_of_real n h, show ∀ φ : QState (regularTagWidth n), runLayered [] φ = φ from fun _ => rfl,
    signedBranch_inactive_blank]
  rw [cvqcPrivate11_clear_unused_report (retainedLabelLayout n) _ (cvqcPrivate11_report_clean_of_signed (sourceSignedDilation B anchor *ᵥ ψ))]
  rw [show ∀ (a c : Layered (regularTagWidth n)) φ, runLayered (a ++ c) φ = runLayered c (runLayered a φ) from
    fun _ _ _ => List.foldl_append .., run_nativeMarkedExtraction_reentry_real]
  exact Steane.run_onRegister ..

/-- The real/test branch of a literal two-round attempt returns to the
original prover and records the original second reply, including any
extra raw bits retained outside the verifier's clip. -/
theorem run_realMarkedRound_reply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (R : MarkedContinuationSetting) (h : R.policy = .real)
    (msg : Str) (ψ : QState n) (x : Qubits (regularTagWidth n + B.outW.length)) :
    let L := retainedLabelLayout n
    let after := runLayered (R.word n) (MarkedKeepLayout.signedBranch B anchor decoded false false ψ)
    let projected := fun y => if y ∘ L.report = (fun _ => false) then reportSlice L (fun _ => false) after y else 0
    let e := regularTagInputWire n
    let core := coreWire (regularTagWidth n) B.outW.length
    let raw := x ∘ packetWire (regularTagWidth n) B.outW.length
    let native := inverseNativeCircuit (nativeMarkedExtraction B anchor) ++ Steane.embedCircuit e (B.nativeResponse msg)
    runLayered (Steane.embedCircuit core native ++ copyReport e B.outW)
      (withPacket projected (fun _ => false)) x =
      Steane.onRegister e (response (some B) msg ψ raw) (x ∘ core) := by
  dsimp only
  rw [show ∀ (a b : Layered (regularTagWidth n + B.outW.length)) φ,
      runLayered (a ++ b) φ = runLayered b (runLayered a φ) from fun _ _ _ => List.foldl_append ..,
    withPacket_embed, run_realMarkedRound_reentry B anchor decoded R h, Steane.withPacket_zero_onRegister,
    Steane.onRegister_comp, copyReport_fiber, B.nativeResponse_run, B.responseMatrix_mulVec]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedOperatorReplay


set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 600000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice ExtendedPauli
open scoped Matrix

/-- The literal recorded amplitudes used by the marked compiler are the
same rectangular Kraus side operators used by the defect expansion. -/
theorem signedBranch_eq_nativeDefectSide {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (good : Bool) (r : SourceRecord S κ L first) (input : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first question input r
    (fun p => MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good ψ
      ((retainedLayoutBasis n).symm p)) = nativeDefectSideOperator S κ L first next anchor axes decode good r *ᵥ input := by
  let lab := oldSourceLabel S κ L first axes decode r
  let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
  let u := sourceSignedDilation next anchor *ᵥ ψ
  let raw := retainedSignedDataChart n u
  let C := defectCircuit (retainedDefectLayout n (preparationBits lab)) axes
  change (fun p => MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good ψ
    ((retainedLayoutBasis n).symm p)) = _
  rw [← nativeDefectSideOperator_physical]
  funext p
  let x := (retainedLayoutBasis n).symm p
  change MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good ψ x =
    if x (retainedDefectWire n) then 0 else runLayered C raw (Function.update x (retainedDefectWire n) good)
  have hRun := retainedDefectCircuit_slice axes (preparationBits lab) raw (retainedSignedDataChart_clean u) good x
  by_cases hx : x (retainedDefectWire n) = true
  · simp only [MarkedKeepLayout.signedBranch, hx, if_true]
  · have hFalse : x (retainedDefectWire n) = false := Bool.eq_false_of_not_eq_true hx
    have hRestored : Function.update x (retainedDefectWire n) false = x := Function.update_eq_self_iff.mpr hFalse.symm
    simp only [MarkedKeepLayout.signedBranch, hx, if_true]
    exact ((congrArg _ hRestored).symm.trans hRun.symm)

/-- Both sides of each bilinear defect term retain the same exact raw
first-answer record, with independent incoming amplitudes. -/
theorem signedBranch_crossTerm {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (left right : Bool) (r : SourceRecord S κ L first) (input reference : QState n) :
    let lab := oldSourceLabel S κ L first axes decode r
    let question := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let branch (good : Bool) (ψ : QState n) := fun p =>
      MarkedKeepLayout.signedBranch next anchor (axes, preparationBits lab) true good
        (compiledCHSHFirstState S κ L (Question.frameWidth 9) first question ψ r) ((retainedLayoutBasis n).symm p)
    Matrix.vecMulVec (branch left input) (star (branch right reference)) =
      nativeDefectSideOperator S κ L first next anchor axes decode left r * Matrix.vecMulVec input (star reference) *
        (nativeDefectSideOperator S κ L first next anchor axes decode right r)ᴴ := by
  dsimp only
  rw [signedBranch_eq_nativeDefectSide S κ L first next anchor axes decode left r input,
    signedBranch_eq_nativeDefectSide S κ L first next anchor axes decode right r reference,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedFamilyRecords


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice
open scoped Matrix Classical

/-- One physical common-record G/B cross term in the native quantum
coordinates before the selected reconstruction and second reply. -/
noncomputable def nativeMarkedRawCross {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) : RetainedDensity n :=
  let e := retainedLayoutBasis n
  let sides := sourceDefectPair pair
  let M := (nativeDefectSideOperator S κ L first next anchor axes decode sides.1 r).submatrix e id
  let N := (nativeDefectSideOperator S κ L first next anchor axes decode sides.2 r).submatrix e id
  M*ρ*Nᴴ

private theorem cvqcPrivate13_retained_cross_coordinates {A B C : Type*} [Fintype A] (e : C ≃ B)
    (M N : Matrix B A ℂ) (ρ : Matrix A A ℂ) :
    (M*ρ*Nᴴ).submatrix e e = M.submatrix e id * ρ * (N.submatrix e id)ᴴ := by
  rw [Matrix.submatrix_mul _ _ e id e Function.bijective_id,
    Matrix.submatrix_mul M ρ e id id Function.bijective_id,Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]

/-- Both sides are the physical marker branch at the same original raw
encrypted response, even when their good/bad selections differ. -/
theorem nativeMarkedRawCross_actual {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (ψ φ : QState n) :
    let lab := preparationBits (oldSourceLabel S κ L first axes decode r)
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let branch (good : Bool) (v : QState n) := MarkedKeepLayout.signedBranch next anchor (axes,lab) true good
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first q v r)
    nativeMarkedRawCross S κ L first next anchor axes decode r pair (Matrix.vecMulVec ψ (star φ)) =
      Matrix.vecMulVec (branch (sourceDefectPair pair).1 ψ) (star (branch (sourceDefectPair pair).2 φ)) := by
  intro lab q branch
  let e := retainedLayoutBasis n
  let leftOp := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r
  let rightOp := nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r
  let X := Matrix.vecMulVec ψ (star φ)
  have h := signedBranch_crossTerm S κ L first next anchor axes decode
    (sourceDefectPair pair).1 (sourceDefectPair pair).2 r ψ φ
  have h' := congrArg (fun M : Matrix (RetainedBasis n) (RetainedBasis n) ℂ => M.submatrix e e) h
  change (Matrix.vecMulVec (branch (sourceDefectPair pair).1 ψ ∘ e.symm)
    (star (branch (sourceDefectPair pair).2 φ ∘ e.symm))).submatrix e e = (leftOp*X*rightOpᴴ).submatrix e e at h'
  rw [cvqcPrivate13_retained_cross_coordinates] at h'
  refine h'.symm.trans ?_
  ext a b
  simp only [Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,Function.comp_apply,Equiv.symm_apply_apply]

private theorem cvqcPrivate13_rawSide_zero_row {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (side : Bool)
    (r : SourceRecord S κ L first) (x : Qubits (regularTagWidth n)) (y : Qubits n)
    (j : Fin regularTagCount) (hx : x (cleanWire (n+1) regularTagCount j) = true) :
    nativeDefectSideOperator S κ L first next anchor axes decode side r (retainedLayoutBasis n x) y = 0 := by
  let K := nativeDefectSideOperator S κ L first next anchor axes decode side r
  let e := retainedLayoutBasis n
  let cad := canonicalPreparationProjector (Qubits n) axes (oldSourceLabel S κ L first axes decode r)
  let u := sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9)
    first ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) (Pi.single y 1) r
  have hK : K *ᵥ Pi.single y 1 =
      if side then retainedLayoutState n (cad *ᵥ u) else retainedLayoutState n u - retainedLayoutState n (cad *ᵥ u) := by
    unfold K
    rw [nativeDefectSideOperator,← Matrix.mulVec_mulVec,retainedRecordOperator_mulVec]
    cases side <;>
      simp only [Bool.false_eq_true,if_false,if_true,Matrix.sub_mulVec,Matrix.one_mulVec,
        cad,u,retainedLayoutState_projector]
  rw [Matrix.mulVec_single_one] at hK
  have hG : retainedLayoutState n (cad *ᵥ u) (e x) = 0 := by
    change retainedSignedDataChart n (cad *ᵥ u) (e.symm (e x)) = 0
    rw [Equiv.symm_apply_apply]
    exact retainedSignedDataChart_clean _ x j hx
  have hR : retainedLayoutState n u (e x) = 0 := by
    change retainedSignedDataChart n u (e.symm (e x)) = 0
    rw [Equiv.symm_apply_apply]
    exact retainedSignedDataChart_clean _ x j hx
  change K.col y (e x) = 0
  rw [hK]
  cases side <;> simp only [Bool.false_eq_true,if_false,if_true,Pi.sub_apply,hG,hR,sub_self]

theorem nativeMarkedRawCross_clean {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    RetainedCleanDensity (nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ) := by
  intro x y j h
  unfold nativeMarkedRawCross
  rcases h with hx | hy
  · have h0 (a : Qubits n) := cvqcPrivate13_rawSide_zero_row S κ L first next anchor axes decode (sourceDefectPair pair).1 r x a j hx
    simp only [Matrix.mul_apply,Matrix.submatrix_apply,id_eq,h0,zero_mul,Finset.sum_const_zero]
  · have h0 (a : Qubits n) := cvqcPrivate13_rawSide_zero_row S κ L first next anchor axes decode (sourceDefectPair pair).2 r y a j hy
    simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.submatrix_apply,id_eq,h0,star_zero,mul_zero,
      Finset.sum_const_zero]

theorem nativeSourceFilteredPair_eq_markedRawCross {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair v =
      ∑ r ∈ records, if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        retainedLayoutMatrix (nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ) else 0 := by
  unfold nativeSourceFilteredPair
  apply Finset.sum_congr rfl
  intro r _
  split
  · rw [nativeMarkedRawCross,← cvqcPrivate13_retained_cross_coordinates]
    simp only [retainedLayoutMatrix,Matrix.submatrix_submatrix,Equiv.self_comp_symm,Matrix.submatrix_id_id]
  · rfl

theorem nativeSourceFilteredPair_forget_markedRawCross {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    forgetRetainedLabel n (nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair) =
      ∑ r ∈ records, nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ := by
  let X (r : SourceRecord S κ L first) := nativeMarkedRawCross S κ L first next anchor axes decode r pair ρ
  let e := retainedLayoutBasis n
  change (∑ v : Qubits 9, nativeSourceFilteredPair S κ L first next anchor axes decode records ρ pair v).submatrix e e =
    ∑ r ∈ records, X r
  simp_rw [nativeSourceFilteredPair_eq_markedRawCross]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,if_true]
  ext a b
  simp only [X,e,Matrix.sum_apply,Matrix.submatrix_apply,retainedLayoutMatrix,Equiv.symm_apply_apply]

/-- The exact marked-family readout on a selected original public
record. A forced family has its own independent eight-axis draw and
twirl tape. Its outer answer still uses the requested axes. -/
noncomputable def nativeMarkedFamilyRecordValue {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (f : SourceDefectFamily)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) : Matrix (RetainedBasis n) (RetainedBasis n) ℂ :=
  let read (U : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) :=
    let X := nativeMarkedRawCross S κ L first next anchor U decode r f.2 ρ
    let C := nativeMarkedContinuationWord n (.paired f) axes w false
    if markedReconstructsLabel (.paired f) then markedAnswerRead v (nativeWordChannel C X)
    else if v = preparationBits (oldSourceLabel S κ L first U decode r) then
      markedAnswerRead (fun _ => false) (nativeWordChannel C X) else 0
  match f.1.1 with
  | none => ∑ r ∈ select (preparationQuestion 9 axes), read axes r (fun _ => false)
  | some i => ((5 : ℝ)^8)⁻¹ • ∑ tags : Fin 8 → Axis,
      let U := independentForcedAxes i tags
      ∑ r ∈ select (preparationQuestion 9 U), (1 / 2 : ℝ)^19 • ∑ w : Qubits 19, read U r w

/-- Every coefficient-weighted algebraic family in the original
selected-record expansion is the exact readout of the native marked
experiment's two common-record sides. The auxiliary axes here have the
paper's exact law before dyadic implementation. -/
theorem nativeSourceFilteredFamily_eq_markedRecords {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (f : SourceDefectFamily)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (v : Qubits 9) :
    nativeSourceFilteredFamily S κ L first next anchor axes decode select ρ f v =
      nativeMarkedFamilyRecordValue S κ L first next anchor axes decode select f ρ v := by
  rcases f with ⟨⟨j,b⟩,p⟩
  cases j with
  | none =>
    let f : SourceDefectFamily := ((none,b),p)
    let records := select (preparationQuestion 9 axes)
    let X (r : SourceRecord S κ L first) := nativeMarkedRawCross S κ L first next anchor axes decode r p ρ
    have h (r : SourceRecord S κ L first) := nativeMarkedUnforced_read axes f rfl (fun _ => false) false
      (preparationBits (oldSourceLabel S κ L first axes decode r)) v (X r)
      (nativeMarkedRawCross_clean S κ L first next anchor axes decode r p ρ)
    cases b
    · change nativeSourceFilteredPair S κ L first next anchor axes decode records ρ p v = _
      rw [nativeSourceFilteredPair_eq_markedRawCross]
      apply Finset.sum_congr rfl
      intro r _
      exact (h r).symm
    · change measureRetainedLabel n axes
        (forgetRetainedLabel n (nativeSourceFilteredPair S κ L first next anchor axes decode records ρ p)) v = _
      rw [nativeSourceFilteredPair_forget_markedRawCross,map_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro r _
      exact (h r).symm
  | some i =>
    let f : SourceDefectFamily := ((some i,b),p)
    let D (U : SourceAxisRequest) (r : SourceRecord S κ L first) :=
      nativeMarkedRawCross S κ L first next anchor U decode r p ρ
    let C := defectOuterMap n axes i b
    let Y (U : SourceAxisRequest) := ∑ r ∈ select (preparationQuestion 9 U), C (D U r) v
    have hInside (W : SourceAxisRequest) : forgetRetainedLabel n
        (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) ρ p) =
        ∑ r ∈ select (forcedSourceQuestion i W), D (forcedSourceAxes i W) r :=
      nativeSourceFilteredPair_forget_markedRawCross S κ L first next anchor (forcedSourceAxes i W) decode _ p ρ
    have hOuter :
        C (sourceAxisMean (fun W => ∑ r ∈ select (forcedSourceQuestion i W), D (forcedSourceAxes i W) r)) v =
          sourceAxisMean (fun W => Y (forcedSourceAxes i W)) := by
      simp only [sourceAxisMean,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,Y,forcedSourceQuestion]
    have hMarked (U : SourceAxisRequest) (r : SourceRecord S κ L first) :
        C (D U r) v = (1 / 2 : ℝ)^19 • (∑ w : Qubits 19, markedAnswerRead v
          (nativeWordChannel (nativeMarkedContinuationWord n (.paired f) axes w false) (D U r))) :=
      (nativeMarkedForced_read_average axes f i rfl v (D U r)).symm
    change C (sourceAxisMean (fun W => forgetRetainedLabel n
      (nativeSourceFilteredPair S κ L first next anchor (forcedSourceAxes i W) decode (select (forcedSourceQuestion i W)) ρ p))) v = _
    simp_rw [hInside]
    rw [hOuter,sourceAxisMean_forced_eq_independent]
    simp only [Y,D,hMarked,nativeMarkedFamilyRecordValue,f,markedReconstructsLabel,Option.isSome_some,Bool.true_or,if_true]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedFamilySideMass


set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

theorem bornWeight_completeKraus {A B I : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq A]
    (K : I → Matrix B A ℂ) (hK : IsKrausFamily K) (ψ : A → ℂ) :
    (∑ i, bornWeight (K i *ᵥ ψ)) = bornWeight ψ := by
  let F : Matrix (I × B) A ℂ := Matrix.of fun p a => K p.1 p.2 a
  have hGram : Fᴴ * F = ∑ i, (K i)ᴴ * K i := by
    ext a b
    simp only [F,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply,Matrix.sum_apply,Fintype.sum_prod_type]
  have hOne : Fᴴ * F = 1 := hGram.trans hK
  have hMass := bornWeight_isometry F hOne ψ
  unfold bornWeight at hMass ⊢
  rw [Fintype.sum_prod_type] at hMass
  exact hMass

/-- Projecting a full selected positive side, reconstructing the label
and applying the actual second raw-reply operation is trace
non-increasing. This includes any history-dependent selection of the
outer word and second message. -/
theorem nativeMarkedSelectedSideMass_le {n : ℕ} (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder) (good : Bool)
    (records : Finset (SourceRecord S κ L first)) (input : QState n)
    (selected : SourceRecord S κ L first → MarkedContinuationSetting)
    (message : SourceRecord S κ L first → Str) :
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let respond (r : SourceRecord S κ L first) :=
      compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    let set (r : SourceRecord S κ L first) := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    (∑ r ∈ records, ∑ label : Qubits 9, ∑ raw : Qubits next.outW.length,
      bornWeight (nativeMarkedRoundBranch next anchor (set r) true good (selected r) (message r) label raw (respond r))) ≤
        bornWeight input := by
  intro q respond set
  let B (r : SourceRecord S κ L first) := MarkedKeepLayout.signedBranch next anchor (set r) true good (respond r)
  let F (r : SourceRecord S κ L first) (s : Bool) := nativeDefectSideOperator S κ L first next anchor axes decode s r
  have hBranch (r : SourceRecord S κ L first) :
      (∑ label : Qubits 9, ∑ raw : Qubits next.outW.length, bornWeight
        (nativeMarkedRoundBranch next anchor (set r) true good (selected r) (message r) label raw (respond r))) =
        bornWeight (F r good *ᵥ input) := by
    rw [nativeMarkedRoundBranch_sum_bornWeight]
    rw [← signedBranch_eq_nativeDefectSide S κ L first next anchor axes decode good r input]
    unfold bornWeight
    exact ((retainedLayoutBasis n).symm.sum_comp (fun x => ‖B r x‖^2)).symm
  have hFull := bornWeight_completeKraus (fun p : SourceRecord S κ L first × Bool => F p.1 p.2)
    (nativeDefectSideOperator_krausFamily S κ L first next anchor axes decode) input
  rw [Fintype.sum_prod_type] at hFull
  simp_rw [hBranch]
  calc
    _ ≤ ∑ r : SourceRecord S κ L first, bornWeight (F r good *ᵥ input) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ records)
      intro r _ _
      unfold bornWeight
      positivity
    _ ≤ (∑ r : SourceRecord S κ L first, ∑ s : Bool, bornWeight (F r s *ᵥ input)) := by
      apply Finset.sum_le_sum
      intro r _
      exact Finset.single_le_sum (f := fun s : Bool => bornWeight (F r s *ᵥ input))
        (by intro s _; unfold bornWeight; positivity) (Finset.mem_univ good)
    _ = _ := hFull

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedConditionalMass


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeIndependentPrefixes
open scoped Matrix Classical

/-- The counted bad mass includes every result of reconstruction and
of the original second reply, including a bad outcome which triggers
abort. The fresh key and ciphertext probabilities occur in the initial
raw-record amplitude. -/
noncomputable def nativeMarkedBadMass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : SourceRecord S κ L first → MarkedContinuationSetting) (message : SourceRecord S κ L first → Str)
    (input : QState n) : ℝ :=
  let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
  ∑ r : SourceRecord S κ L first, ∑ label : Qubits 9, ∑ raw : Qubits next.outW.length,
    bornWeight (nativeMarkedRoundBranch next anchor (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
      true false (selected r) (message r) label raw
      (compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r))

theorem nativeMarkedBadMass_eq_effect {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : SourceRecord S κ L first → MarkedContinuationSetting) (message : SourceRecord S κ L first → Str)
    (input : QState n) :
    nativeMarkedBadMass S κ L first next anchor axes decode selected message input =
      sourceEffectValue (physicalSourceBadEffect S κ L first next decode anchor axes) input := by
  rw [physicalSourceBadEffect_value]
  unfold nativeMarkedBadMass physicalSourceFailure
  apply Finset.sum_congr rfl
  intro r _
  rw [nativeMarkedRoundBranch_bad_bornWeight, physicalBadAmplitude_bornWeight]
  rfl

/-- On the physical counter event, the loss effect is exactly the sum of
those counted-bad probabilities over the live spectator fibers. This
uses the entire incoming entangled payload and its unnormalized mass. -/
theorem conditionalMarkedBadMass_eq_effect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hEvent : event ∉ Set.range payload) (ψ : QState d) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep k) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : PayloadSpectators payload → SourceRecord S κ L first → MarkedContinuationSetting)
    (message : PayloadSpectators payload → SourceRecord S κ L first → Str) :
    conditionalEffect payload event ψ (physicalSourceBadEffect S κ L first next decode anchor axes) =
      (∑ t : PayloadSpectators payload, if t ⟨event,hEvent⟩ then
        nativeMarkedBadMass S κ L first next anchor axes decode (selected t) (message t)
          (fun a => ψ ((wireSubsetBasisEquiv payload).symm (a,t))) else 0) / eventProbability event ψ := by
  unfold conditionalEffect
  rw [Complex.div_ofReal_re,acceptedEffect_eq_fiberSum payload event hEvent]
  simp only [nativeMarkedBadMass_eq_effect]

/-- The recorded test win is the original decrypted first answer and
literal raw second answer check on the physical two-round response. -/
noncomputable def nativeMarkedTestWinMass {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (decode : RSPFirstDecoder) (trial : Trial 9) (input : QState n) : ℝ :=
  ∑ p : NativeUnretainedAttemptRecord S κ L first second,
    let lab := compiledCHSHFirstLabel S κ L (Question.frameWidth 9) p.1 (trial.first.fixedCode (Question.frameWidth 9)) decode
    if trial.acceptsReport lab (List.ofFn p.2) then
      bornWeight ((nativeUnretainedAttempt S κ L first second (.test trial)).op p *ᵥ input) else 0

theorem nativeMarkedTestWinMass_eq_score {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first second : RoundStep n) (decode : RSPFirstDecoder) (trial : Trial 9) (hTrial : trial.first.jointSize ≤ 3)
    (input : QState n) :
    nativeMarkedTestWinMass S κ L first second decode trial input =
      (trial.questionSet (Question.frameWidth 9) decode).testScore S κ L first second input := by
  rw [fixedTrial_score_records]
  let q := trial.first.fixedCode (Question.frameWidth 9)
  let score (ℓ : ℕ) := ∑ r : CompiledCHSHRecord S κ L ℓ first.outW.length,
    selectedReportWeight second trial.second.code (trial.acceptsReport (decodedLabel S κ L ℓ r q decode))
      (compiledCHSHFirstState S κ L ℓ first q input r)
  change _ = score q.length
  have hWidth : q.length = Question.frameWidth 9 := sourceQuestion_frame_length trial.first hTrial
  rw [hWidth]
  change (∑ p : SourceRecord S κ L first × Qubits second.outW.length,
    if trial.acceptsReport (compiledCHSHFirstLabel S κ L (Question.frameWidth 9) p.1 q decode) (List.ofFn p.2) then
      bornWeight ((nativeUnretainedAttempt S κ L first second (.test trial)).op p *ᵥ input) else 0) = _
  rw [Fintype.sum_prod_type]
  unfold score
  apply Finset.sum_congr rfl
  intro r _
  unfold selectedReportWeight decodedLabel
  apply Finset.sum_congr rfl
  intro b _
  rw [nativeUnretainedAttempt_mulVec]
  rfl

/-- Uniform fresh test coins give the exact physical sampled win rate
under the same selected prefix event used for the counted-bad mass. -/
theorem conditionalMarkedTestWinMass_eq_effect {k d : ℕ} (payload : Fin k ↪ Fin d) (event : Fin d)
    (hEvent : event ∉ Set.range payload) (ψ : QState d) (S : QFHEScheme) (κ L bits : ℕ)
    (first second : RoundStep k) (decode : RSPFirstDecoder) :
    conditionalEffect payload event ψ (sampledSourceWinEffect S κ L bits first second decode) =
      (∑ t : PayloadSpectators payload, if t ⟨event,hEvent⟩ then ((2 : ℝ)^bits)⁻¹ * ∑ coin : Qubits bits,
        nativeMarkedTestWinMass S κ L first second decode (sourceTrial (sampleSourceCoins bits coin))
          (fun a => ψ ((wireSubsetBasisEquiv payload).symm (a,t))) else 0) / eventProbability event ψ := by
  unfold conditionalEffect
  rw [Complex.div_ofReal_re,acceptedEffect_eq_fiberSum payload event hEvent]
  have hFit (coin : Qubits bits) : (sourceTrial (sampleSourceCoins bits coin)).first.jointSize ≤ 3 :=
    (cliffordTrial_withinFrame (sampleSourceCoins bits coin)).1
  simp only [sampledSourceWinEffect_value,sampledCliffordScore,nativeMarkedTestWinMass_eq_score _ _ _ _ _ _ _ (hFit _)]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedReplyWords


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

private def cvqcPrivate16_reportWidth {n : ℕ} (s : Option (RoundStep n)) : ℕ :=
  (s.map fun r => r.outW.length).getD 0

private def cvqcPrivate16_outcomeWord {n : ℕ} (s : Option (RoundStep n)) : Outcome s ≃ Qubits (cvqcPrivate16_reportWidth s) := by
  cases s with
  | none =>
    change Unit ≃ Qubits 0
    exact ⟨fun _ i => Fin.elim0 i,fun _ => (),fun _ => rfl,fun _ => funext fun i => Fin.elim0 i⟩
  | some s => exact Equiv.refl _

private theorem cvqcPrivate16_outcomeWord_reply {n : ℕ} (s : Option (RoundStep n)) (a : Outcome s) :
    List.ofFn (cvqcPrivate16_outcomeWord s a) = reply s a := by
  cases s with
  | none => exact List.ofFn_zero
  | some s => rfl

/-- Reindex a scheduled interval by the original fixed-width reply words
in chronological order. This does not alter the verifier's feedback. -/
private def cvqcPrivate16_uniformReplyWords (P : Prover) (width : ℕ) : (start count : ℕ) →
    (∀ j, start ≤ j → j < start+count → cvqcPrivate16_reportWidth P.steps[j]? = width) →
    Path P start count ≃ (Fin count → Qubits width)
  | _, 0, _ => ⟨fun _ i => Fin.elim0 i,fun _ => (),fun _ => rfl,fun _ => funext fun i => Fin.elim0 i⟩
  | start, k+1, h =>
    let head := (cvqcPrivate16_outcomeWord P.steps[start]?).trans (Equiv.arrowCongr (finCongr (h start le_rfl (by omega))) (Equiv.refl Bool))
    let tail := cvqcPrivate16_uniformReplyWords P width (start+1) k (fun j hj hk => h j (by omega) (by omega))
    (head.prodCongr tail).trans (Fin.consEquiv (fun _ : Fin (k+1) => Qubits width))

/-- Each Cartesian coordinate is the actual raw response seen at that round. -/
private theorem cvqcPrivate16_adaptiveRecords_uniformReplyWords (P : Prover) (width : ℕ) (next : Transcript → Str)
    (start count : ℕ) (h : ∀ j, start ≤ j → j < start+count → cvqcPrivate16_reportWidth P.steps[j]? = width)
    (a : Path P start count) (history : Transcript) :
    (adaptiveRecords P next start count a history).map (fun r => r.2.2) =
      List.ofFn (fun i => List.ofFn (cvqcPrivate16_uniformReplyWords P width start count h a i)) := by
  induction count generalizing start history with
  | zero => rfl
  | succ k ih =>
    obtain ⟨a,b⟩ := a
    let s := P.steps[start]?
    let head := (cvqcPrivate16_outcomeWord s).trans (Equiv.arrowCongr (finCongr (h start le_rfl (by omega))) (Equiv.refl Bool))
    let ht (j : ℕ) (hj : start+1 ≤ j) (hk : j < start+1+k) := h j (by omega) (by omega)
    have hHead : List.ofFn (head a) = reply s a := by
      have he : cvqcPrivate16_reportWidth s = width := h start le_rfl (by omega)
      change List.ofFn (cvqcPrivate16_outcomeWord s a ∘ (finCongr he).symm) = reply s a
      rw [← cvqcPrivate16_outcomeWord_reply s a]
      apply List.ext_getElem
      · simp [he]
      · intro j hj hj'
        simp only [List.getElem_ofFn]
        rfl
    change reply s a :: (adaptiveRecords P next (start+1) k b (history++[(next history,reply s a)])).map
      (fun r => r.2.2) = List.ofFn (fun i : Fin (k+1) => List.ofFn (Fin.cons
        (α := fun _ : Fin (k+1) => Qubits width) (head a) (cvqcPrivate16_uniformReplyWords P width (start+1) k ht b) i))
    rw [List.ofFn_succ,Fin.cons_zero,hHead,ih (start+1) ht b]
    simp only [Fin.cons_succ]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate16_Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

private theorem cvqcPrivate16_placementReplyWidth (R : SharedPipelinePlacement M.toTM2ComputableAux) :
    (R.step M.toTM2ComputableAux).outW.length = R.bounds.reports := by
  change (List.map _ (List.ofFn _)).length = _
  rw [List.length_map,List.length_ofFn]

private theorem cvqcPrivate16_sharedEvalWidthAt (first count : ℕ) (hFit : first+count ≤ rounds) (j : ℕ)
    (hStart : P.steps.length+first ≤ j) (hEnd : j < P.steps.length+first+count) :
    (((cvqcPrivate16_Q M P gates reports rounds).steps[j]?).map (fun s => s.outW.length)).getD 0 = reports := by
  let i : Fin rounds := ⟨j-P.steps.length,by omega⟩
  have hi : j = P.steps.length+i.val := by dsimp only [i]; omega
  rw [hi,appendSharedPipeline_step_at M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds i]
  exact cvqcPrivate16_placementReplyWidth M (sharedEvalPlacement M P gates reports rounds i)

/-- The actual shared interpreter contributes one complete padded word
per round, in the exact order of the fixed suffix clock. -/
def sharedEvalReplyWords (first count : ℕ) (hFit : first+count ≤ rounds) :
    Path (cvqcPrivate16_Q M P gates reports rounds) (P.steps.length+first) count ≃ (Fin count → Qubits reports) :=
  cvqcPrivate16_uniformReplyWords (cvqcPrivate16_Q M P gates reports rounds) reports (P.steps.length+first) count
    (cvqcPrivate16_sharedEvalWidthAt M P gates reports rounds first count hFit)

theorem sharedEvalReplyWords_records (next : Transcript → Str) (first count : ℕ) (hFit : first+count ≤ rounds)
    (a : Path (cvqcPrivate16_Q M P gates reports rounds) (P.steps.length+first) count) (history : Transcript) :
    (adaptiveRecords (cvqcPrivate16_Q M P gates reports rounds) next (P.steps.length+first) count a history).map (fun r => r.2.2) =
      List.ofFn (fun i => List.ofFn (sharedEvalReplyWords M P gates reports rounds first count hFit a i)) :=
  cvqcPrivate16_adaptiveRecords_uniformReplyWords _ _ next _ _ _ a history

/-- The actual honest output sum can range over the public array of
padded reports. Each accepted record has those exact replies and applies
its checked native operator to the original preparation core. -/
theorem outDist_eq_sharedEvalCoreReplyWords_with (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports certified)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (cvqcPrivate16_Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, decide tape (terminal tape a raw) = some symbol →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i)) ∧
        ∀ r ∈ records tape a raw, certified (List.ofFn tape) (terminal tape a raw) (P.steps.length+r.1.val) r.2.toCommand) ∧
      outDist V (cvqcPrivate16_Q M P gates reports rounds) lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if decide tape (terminal tape a raw) = some symbol then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x next decide init path rows terminal
  let E := sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)
  obtain ⟨R,hRecords,hSum⟩ := outDist_eq_sharedEvalCorePaths_with M P gates reports rounds V lam C symbol hRounds certified hSpec hDecoder
  refine ⟨fun tape a raw => R tape a (path raw),?_,?_⟩
  · intro tape a raw hAccept
    obtain ⟨hEq,hCert⟩ := hRecords tape a (path raw) hAccept
    change rows tape a raw = (R tape a (path raw)).map (sharedEvalLiteralRecord M P gates reports rounds) at hEq
    refine ⟨hEq,?_,hCert⟩
    have hWords := sharedEvalReplyWords_records M P gates reports rounds (next tape) 0 rounds (by simp) (path raw) (init tape a).1
    change (rows tape a raw).map (fun r => r.2.2) = List.ofFn (fun i => List.ofFn (E (E.symm raw) i)) at hWords
    rw [hEq,List.map_map,E.apply_symm_apply] at hWords
    exact hWords
  · rw [hSum]
    congr 1
    apply Finset.sum_congr rfl
    intro tape _
    apply Finset.sum_congr rfl
    intro a _
    let value (b : Path (cvqcPrivate16_Q M P gates reports rounds) P.steps.length rounds) :=
      let tr := (init tape a).1++(adaptiveRecords (cvqcPrivate16_Q M P gates reports rounds) (next tape) P.steps.length rounds b (init tape a).1).map Prod.snd
      if decide tape tr = some symbol then bornWeight ((R tape a b).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0
    exact (E.symm.sum_comp value).symm

theorem outDist_eq_sharedEvalCoreReplyWords (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let decide (tape : Qubits (V.coinLen x)) tr := V.output (V.view x (List.ofFn tape) tr)
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (cvqcPrivate16_Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, decide tape (terminal tape a raw) = some symbol →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i))) ∧
      outDist V (cvqcPrivate16_Q M P gates reports rounds) lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if decide tape (terminal tape a raw) = some symbol then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0 := by
  intro x next decide init path rows terminal
  obtain ⟨records,hRecords,hMass⟩ := outDist_eq_sharedEvalCoreReplyWords_with M P gates reports rounds V lam C symbol
    hRounds _ hSpec.toWith hDecoder
  exact ⟨records,fun tape a raw h => ⟨(hRecords tape a raw h).1,(hRecords tape a raw h).2.1⟩,hMass⟩

end

end QSampVerif.NativeEvalProgram

end


