-- Prove2me | Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
-- name    : CVQC_QuantumCircuits_5604721827
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:13:06.202363+00:00
-- url     : https://prove2.me/theorems/a35bf33b-6efe-5245-bb2c-6ac26431f55a
-- title:
--   Kept Spectator Amplitude
-- statement:
--   - **Kept Spectator Amplitude.** The classical wires of one extracted branch, before the original reserved second reply.
--   - **Reply Spectator Amplitude.** A literal original reply reads its prepared message with the loading workspace and copied report initialized.
--   - **Arena Attempt Record.** The arena reads the exact original raw pair, the binary side and the reconstructed label from a branch's own immutable history.
--   - **Marked History Step.** An original recorded attempt has the literal first response, the selected signed extraction, and the literal second response on every refined history. The three history registers remain in the arena.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeKeptSpectatorAmplitude](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeKeptSpectatorAmplitude.lean), [Lem_QSampVerif_NativeReplySpectatorAmplitude](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeReplySpectatorAmplitude.lean), [Lem_QSampVerif_NativeArenaAttemptRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeArenaAttemptRecord.lean), [Lem_QSampVerif_NativeMarkedHistoryStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedHistoryStep.lean), [Lem_QSampVerif_NativePacketDirectResponse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketDirectResponse.lean), [Lem_QSampVerif_NativeFourDirectResourceNode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourDirectResourceNode.lean), [Lem_QSampVerif_NativeFourDirectResourceTwirl](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourDirectResourceTwirl.lean), [Lem_QSampVerif_NativeFourOriginalResourceNode](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalResourceNode.lean), [Lem_QSampVerif_NativeFourOriginalMixedResource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalMixedResource.lean), [Lem_QSampVerif_NativeFourOriginalMixedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalMixedOutput.lean), [Lem_QSampVerif_NativeFourOriginalLiveReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourOriginalLiveReference.lean), [Lem_QSampVerif_NativeFourLiveKraus](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourLiveKraus.lean), [Lem_QSampVerif_NativeFourLiveSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourLiveSchedule.lean), [Lem_QSampVerif_NativePacketUniformReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePacketUniformReference.lean), [Lem_QSampVerif_NativeFourMixedClearTree](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourMixedClearTree.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeKeptSpectatorAmplitude.lean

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

import Definitions.hex_d5.hex_93.Def_CVQC_QuantumCircuits_c3b20a4a46
import Definitions.hex_c8.hex_55.Def_CVQC_Compiler_1fc16aed13
import Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_8b.hex_82.Def_CVQC_Cryptography_2682625586
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_f7.hex_ed.Def_CVQC_QuantumCircuits_d1ce3bc019


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeKeptSpectatorAmplitude


set_option autoImplicit false
set_option maxRecDepth 8900
set_option maxHeartbeats 2000000

namespace QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

open QAlgorithms QAlgorithms.Complexity

/-- The classical wires of one extracted branch, before the original
reserved second reply. -/
noncomputable def markedKeptRecord {n : ℕ} (x : Qubits (width n)) (b : Bool) (label : Qubits 9) : Qubits (width n) :=
  Steane.replaceBits (reentry n).answer ((kept n).reportedBasis x b) label

theorem markedKeptRecord_label {n : ℕ} (x : Qubits (width n)) (b : Bool) (label : Qubits 9) :
    markedKeptRecord x b label ∘ (reentry n).answer = label :=
  funext (Steane.replaceBits_inside _ _ _)

theorem markedKeptRecord_sign {n : ℕ} (x : Qubits (width n)) (b : Bool) (label : Qubits 9) :
    markedKeptRecord x b label (kept n).history = b := by
  unfold markedKeptRecord
  rw [Steane.replaceBits_outside _ _ _ _ (fun ⟨j,hj⟩ => answer_ne_history n j hj)]
  exact Function.update_self _ _ _

theorem markedKeptRecord_congr {n : ℕ} (x z : Qubits (width n)) (b : Bool) (label : Qubits 9)
    (hSame : ∀ w, w ∉ Set.range (defect n).data → x w = z w) (w : Fin (width n))
    (hw : w ∉ Set.range (defect n).data) : markedKeptRecord x b label w = markedKeptRecord z b label w := by
  unfold markedKeptRecord
  by_cases ha : w ∈ Set.range (reentry n).answer
  · obtain ⟨j,rfl⟩ := ha
    rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
  · rw [Steane.replaceBits_outside _ _ _ _ ha,Steane.replaceBits_outside _ _ _ _ ha]
    exact (kept n).reportedBasis_congr_off_data x z b hSame w hw

/-- The occupied outputs have the exact counter and label record
outside the extraction chart. This includes every work coordinate. -/
theorem circuit_reported_occupied {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (ψ : QState (width n))
    (hReady : ∀ x, ψ x ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → x w = false)
    (y : Qubits (width n)) (hy : runLayered (circuit B anchor) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ ∀ w, w ∉ Set.range (defect n).data →
      y w = markedKeptRecord x (y (kept n).history) (y ∘ (reentry n).answer) w := by
  let K := kept n
  let C := continuation n
  let R := reentry n
  have hZero (x : Qubits (width n)) (hx : ψ x ≠ 0) (w : Fin (width n))
      (hData : w ∉ Set.range K.defect.data) (hFormat : w ∉ formatRecordWires n) : x w = false :=
    hReady x hx w (fun ⟨u,hu⟩ => hData ⟨regularTagInputWire n u,hu⟩) hFormat
  have hDirty (x : Qubits (width n)) (hd : K.defect.dirtySpace x) : ψ x = 0 := by
    by_contra hx
    have hs (j : Fin 42) : x (K.defect.scratch j) = false :=
      hZero x hx _ (K.defect.scratchOff j) (defectScratch_off_formatRecord n j)
    simp only [DefectRecordLayout.dirtySpace,hs,Bool.false_eq_true,false_or,exists_const] at hd
  have hBlank (x : Qubits (width n)) (hx : ψ x ≠ 0) : x K.history = false ∧
      x (K.outcome .failure) = false ∧ x (K.outcome .wrong) = false ∧
        x (K.outcome .abortNow) = false ∧ x (K.outcome .abortNext) = false :=
    ⟨hZero x hx K.history K.historyOffData (history_off_formatRecord n),
      hZero x hx (K.outcome .failure) (K.outcomeOff .failure (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inl rfl)),
      hZero x hx (K.outcome .wrong) (K.outcomeOff .wrong (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inl rfl))),
      hZero x hx (K.outcome .abortNow) (K.outcomeOff .abortNow (by decide))
        (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inl rfl)))),
      hZero x hx (K.outcome .abortNext) (K.outcomeOff .abortNext (by decide))
        (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  obtain ⟨x,hx,_,_,_,hRecorded⟩ := nativeMarkedKeepCompiler_reported_occupied K C R rfl rfl
    (continuationScratch_ne_history n) (continuationScratch_ne_outcome n)
    (answer_ne_history n) (answer_ne_outcome n) B anchor ψ hDirty hBlank
    (fun x hx j => hZero x hx _ (C.scratchOff j) (continuationScratch_off_formatRecord n j)) y hy
  refine ⟨x,hx,fun w hw => ?_⟩
  by_cases ha : w ∈ Set.range R.answer
  · obtain ⟨u,rfl⟩ := ha
    exact (Steane.replaceBits_inside R.answer _ (y ∘ R.answer) u).symm
  · exact (hRecorded w hw ha).trans (Steane.replaceBits_outside R.answer _ _ _ ha).symm

/-- Resolving the sign and answer on the local extraction circuit gives
the exact reentered Kraus amplitude and the deterministic classical record. -/
theorem circuit_spectatorAmplitude {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (x : Qubits (width n))
    (φ : QState n) (hReady : ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → x w = false)
    (hChart : ∀ j, j ∉ Set.range (regularTagInputWire n) → x ((defect n).data j) = false)
    (decoded : DefectSetting) (hDecoded : x ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      x ((defect n).record (.inr q)) = defectRecordBit decoded (.inr q))
    (selected : MarkedContinuationSetting) (hSelected : x ∘ (continuation n).record = selected.record)
    (y : Qubits (width n)) :
    let D := defect n
    let b := y (kept n).history
    let label := y ∘ (reentry n).answer
    let record := markedKeptRecord x b label
    runLayered (circuit B anchor) (Steane.spectatorAmplitude (proverCore n) x φ) y =
      if ∀ w, w ∉ Set.range D.data → y w = record w then
        nativeMarkedReentryBranch B anchor decoded (x (D.record (.inl 0))) b selected label φ (y ∘ D.data)
      else 0 := by
  intro D b label record
  classical
  let ψ := Steane.spectatorAmplitude (proverCore n) x φ
  have hFixed (u : Qubits (width n)) (hu : ψ u ≠ 0) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) :
      u w = x w := by
    by_contra h
    exact hu ((Steane.spectatorAmplitude_apply (proverCore n) x φ u).trans (if_neg (fun hs => h (hs w hw))))
  have hData (w : Fin (width n)) (hw : w ∉ Set.range D.data) : w ∉ Set.range (proverCore n) :=
    fun ⟨u,hu⟩ => hw ⟨regularTagInputWire n u,hu⟩
  have hPrepared (u : Qubits (width n)) (hu : ψ u ≠ 0) (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n))
      (hf : w ∉ formatRecordWires n) : u w = false := (hFixed u hu w hw).trans (hReady w hw hf)
  by_cases hReport : ∀ w, w ∉ Set.range D.data → y w = record w
  · rw [if_pos hReport]
    by_cases hp : φ = 0
    · subst φ
      rw [Steane.spectatorAmplitude_zero,nativeMarkedReentryBranch_zero]
      exact congrFun (Steane.runLayered_zero _) y
    · obtain ⟨v,hv⟩ : ∃ v, φ v ≠ 0 := by
        by_contra h
        exact hp (funext (fun v => not_ne_iff.mp (fun hv => h ⟨v,hv⟩)))
      let a := Steane.replaceBits (proverCore n) x v
      have ha : ψ a ≠ 0 := by
        have hRead : a ∘ proverCore n = v := funext (Steane.replaceBits_inside _ _ _)
        have hSame (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) : a w = x w := Steane.replaceBits_outside _ _ _ _ hw
        have hEval := (Steane.spectatorAmplitude_apply (proverCore n) x φ a).trans (if_pos hSame)
        exact fun h => hv ((hEval.trans (congrArg φ hRead)).symm.trans h)
      have hActive : a (D.record (.inl 0)) = x (D.record (.inl 0)) := hFixed a ha _ (hData _ (D.recordOff _))
      have hSetting (h : a (D.record (.inl 0)) = true) (q : (Fin 9 × Fin 3) ⊕ Fin 9) :
          a (D.record (.inr q)) = defectRecordBit decoded (.inr q) :=
        (hFixed a ha _ (hData _ (D.recordOff _))).trans (hDecoded (hActive.symm.trans h) q)
      have hWord : a ∘ (continuation n).record = selected.record :=
        (funext fun j => hFixed a ha _ (hData _ ((continuation n).recordOff j))).trans hSelected
      have hEmbed : Steane.spectatorAmplitude D.data x (Steane.onRegister (regularTagInputWire n) φ) = ψ :=
        Steane.spectatorAmplitude_onRegister (regularTagInputWire n) D.data x φ hChart
      have hInput (z : Qubits (regularTagWidth n)) :
          ψ (Steane.replaceBits D.data a z) = Steane.onRegister (regularTagInputWire n) φ z := by
        have hMatch (j : Fin (width n)) (hj : j ∉ Set.range D.data) : Steane.replaceBits D.data a z j = x j :=
          (Steane.replaceBits_outside _ _ _ _ hj).trans (hFixed a ha j (hData j hj))
        let input := Steane.onRegister (regularTagInputWire n) φ
        exact (congrFun hEmbed.symm _).trans
          ((Steane.spectatorAmplitude_apply D.data x input _).trans
            ((if_pos hMatch).trans (congrArg input (funext (Steane.replaceBits_inside _ _ _)))))
      have hY : Steane.replaceBits D.data (markedKeptRecord a b label) (y ∘ D.data) = y := by
        funext w
        by_cases hw : w ∈ Set.range D.data
        · obtain ⟨u,rfl⟩ := hw
          exact Steane.replaceBits_inside _ _ _ _
        · exact (Steane.replaceBits_outside _ _ _ _ hw).trans
            ((markedKeptRecord_congr a x b label (fun j hj => hFixed a ha j (hData j hj)) w hw).trans (hReport w hw).symm)
      have h := circuit_occupied_fiber B anchor ψ hPrepared a ha decoded (defectDispatchSettings_complete decoded)
        hSetting φ hInput b selected hWord label (y ∘ D.data)
      change runLayered (circuit B anchor) ψ (Steane.replaceBits D.data (markedKeptRecord a b label) (y ∘ D.data)) =
        nativeMarkedReentryBranch B anchor decoded (a (D.record (.inl 0))) b selected label φ (y ∘ D.data) at h
      rw [hY,hActive] at h
      exact h
  · rw [if_neg hReport]
    by_contra hy
    obtain ⟨u,hu,hs⟩ := circuit_reported_occupied B anchor ψ hPrepared y hy
    exact hReport (fun w hw => (hs w hw).trans
      (markedKeptRecord_congr u x b label (fun j hj => hFixed u hu j (hData j hj)) w hw))

/-- The literal placed extractor carries every earlier chart and
realizes the selected original branch on the enlarged live history. -/
theorem placedCircuit_spectatorAmplitude {n k rounds extra : ℕ} (i : Fin rounds) (B : RoundStep n) (anchor : Fin 9)
    (core : Fin n ↪ Fin k) (hMono : StrictMono core) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hCore : core.trans live = arenaCore n rounds extra) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hi : i ∉ used)
    (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)))
    (x : Qubits (arenaWidth n rounds extra)) (φ : QState k) :
    let e := attemptPlacement n rounds extra i
    let a := x ∘ e
    let D := defect n
    (∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → a w = false) →
    (∀ j, j ∉ Set.range (regularTagInputWire n) → a (D.data j) = false) →
    ∀ (decoded : DefectSetting), (a (D.record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      a (D.record (.inr q)) = defectRecordBit decoded (.inr q)) →
    ∀ (selected : MarkedContinuationSetting), a ∘ (continuation n).record = selected.record →
    ∀ y : Qubits (arenaWidth n rounds extra),
    let b := y (e (kept n).history)
    let label := y ∘ e ∘ (reentry n).answer
    let saved := Steane.replaceBits e x (markedKeptRecord a b label)
    runLayered (placedCircuit i B anchor) (Steane.spectatorAmplitude live x φ) y =
      Steane.spectatorAmplitude E.ambient saved
        (nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded (a (D.record (.inl 0))) b selected label φ) y := by
  intro e a D hReady hChart decoded hDecoded selected hSelected y b label saved
  classical
  let q := y ∘ e
  let z := y ∘ E.ambient
  let T := retainedChartPlacement core
  let outer := ∀ j, j ∉ Set.range live → j ∉ Set.range e → y j = x j
  let agrees := ∀ w, w ∉ Set.range D.data → q w = markedKeptRecord a b label w
  let same := ∀ j, j ∉ Set.range E.ambient → y j = saved j
  have hShare : (proverCore n).trans e = core.trans live :=
    (Function.Embedding.ext (attemptPlacement_core n rounds extra i)).trans hCore.symm
  have hSlot (w : Fin (width n)) (hw : w ∉ Set.range (proverCore n)) : e w ∉ Set.range live := by
    by_cases hd : w ∈ Set.range D.data
    · obtain ⟨u,rfl⟩ := hd
      exact nativeArenaChartSupport_fresh hLive i hi u (fun ⟨v,hv⟩ => hw ⟨v,congrArg D.data hv⟩)
    · exact nativeArenaChartSupport_record hLive i w hd
  have hSame : same ↔ outer ∧ agrees := by
    constructor
    · intro h
      constructor
      · intro j hj he
        have hs : j ∉ Set.range E.ambient := fun hj' => ((E.covers j).mp hj').elim hj
          (fun ⟨u,hu⟩ => he ⟨D.data u,hu⟩)
        exact (h j hs).trans (Steane.replaceBits_outside e _ _ _ he)
      · intro w hw
        have hs : e w ∉ Set.range E.ambient := fun hj => ((E.covers _).mp hj).elim
          (nativeArenaChartSupport_record hLive i w hw) (fun ⟨u,hu⟩ => hw ⟨u,e.injective hu⟩)
        exact (h _ hs).trans (Steane.replaceBits_inside e _ _ w)
    · rintro ⟨hOuter,hReport⟩ j hj
      by_cases he : j ∈ Set.range e
      · obtain ⟨w,rfl⟩ := he
        have hw : w ∉ Set.range D.data := fun ⟨u,hu⟩ => hj ((E.covers _).mpr (Or.inr ⟨u,congrArg e hu⟩))
        exact (hReport w hw).trans (Steane.replaceBits_inside e _ _ w).symm
      · exact (hOuter j (fun hl => hj ((E.covers _).mpr (Or.inl hl))) he).trans (Steane.replaceBits_outside e _ _ _ he).symm
  have hCarried : z ∘ regularTagInputWire k = y ∘ live :=
    congrArg (fun F : Fin k ↪ Fin (arenaWidth n rounds extra) => y ∘ F) E.carried
  have hSelectedRead : z ∘ T = q ∘ D.data :=
    congrArg (fun F : Fin (regularTagWidth n) ↪ Fin (arenaWidth n rounds extra) => y ∘ F) E.selected
  let slice : QState n := fun v => φ (Steane.replaceBits core (y ∘ live) v)
  let state : QState (width n) := fun v => Steane.spectatorAmplitude live x φ (Steane.replaceBits e y v)
  have hState : state = if outer then Steane.spectatorAmplitude (proverCore n) a slice else 0 :=
    Steane.spectatorAmplitude_localFiber live e core (proverCore n) hShare hSlot x y φ
  have hPlaced : runLayered (placedCircuit i B anchor) (Steane.spectatorAmplitude live x φ) y =
      runLayered (circuit B anchor) state q := Steane.runEmbedded_apply e _ _ y
  let act := a (D.record (.inl 0))
  let result := nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded act b selected label φ
  have hResult : result z = nativeMarkedReentryBranch B anchor decoded act b selected label slice (q ∘ D.data) := by
    have h := nativeMarkedReentryBranch_place core hMono B anchor decoded act b selected label φ z
    dsimp only at h
    exact h.trans (congrArg₂ (nativeMarkedReentryBranch B anchor decoded act b selected label)
      (funext fun v => congrArg φ (congrArg (fun a => Steane.replaceBits core a v) hCarried)) hSelectedRead)
  have hRhs : Steane.spectatorAmplitude E.ambient saved result y = (if outer ∧ agrees then result z else 0) :=
    (Steane.spectatorAmplitude_apply E.ambient saved result y).trans (if_congr hSame rfl rfl)
  refine hPlaced.trans (Eq.trans ?_ hRhs.symm)
  by_cases h : outer
  · have hUse := hState.trans (if_pos h)
    refine (congrArg (fun s => runLayered (circuit B anchor) s q) hUse).trans ?_
    have hLocal := circuit_spectatorAmplitude B anchor a slice hReady hChart decoded hDecoded selected hSelected q
    exact hLocal.trans (if_congr (and_iff_right h).symm hResult.symm rfl)
  · have hZero := hState.trans (if_neg h)
    exact (congrArg (fun s => runLayered (circuit B anchor) s q) hZero).trans
      ((congrFun (Steane.runLayered_zero _) q).trans (if_neg (fun h' => h h'.1)).symm)

/-- All signs and labels in the actual placed extraction have disjoint
classical records. Their coherent sum is the full extraction circuit. -/
theorem placedCircuit_spectatorAmplitude_sum {n k rounds extra : ℕ} (i : Fin rounds) (B : RoundStep n) (anchor : Fin 9)
    (core : Fin n ↪ Fin k) (hMono : StrictMono core) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hCore : core.trans live = arenaCore n rounds extra) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hi : i ∉ used)
    (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)))
    (x : Qubits (arenaWidth n rounds extra)) (φ : QState k) :
    let e := attemptPlacement n rounds extra i
    let a := x ∘ e
    let D := defect n
    (∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → a w = false) →
    (∀ j, j ∉ Set.range (regularTagInputWire n) → a (D.data j) = false) →
    ∀ (decoded : DefectSetting), (a (D.record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      a (D.record (.inr q)) = defectRecordBit decoded (.inr q)) →
    ∀ (selected : MarkedContinuationSetting), a ∘ (continuation n).record = selected.record →
    runLayered (placedCircuit i B anchor) (Steane.spectatorAmplitude live x φ) =
      ∑ p : Bool × Qubits 9,
        Steane.spectatorAmplitude E.ambient (Steane.replaceBits e x (markedKeptRecord a p.1 p.2))
          (nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded (a (D.record (.inl 0))) p.1 selected p.2 φ) := by
  intro e a D hReady hChart decoded hDecoded selected hSelected
  classical
  let K := kept n
  let R := reentry n
  have hSupport := E.support hLive
  have hSignOff : e K.history ∉ Set.range E.ambient := nativeArenaChartSupport_record hSupport i _ K.historyOffData
  have hAnswerOff (j : Fin 9) : e (R.answer j) ∉ Set.range E.ambient := nativeArenaChartSupport_record hSupport i _ (R.answerOff j)
  funext y
  let measured := (y (e K.history), y ∘ e ∘ R.answer)
  rw [Finset.sum_apply, Finset.sum_eq_single measured]
  · exact placedCircuit_spectatorAmplitude i B anchor core hMono live hCore used hLive hi E x φ
      hReady hChart decoded hDecoded selected hSelected y
  · intro p _ hp
    rw [Steane.spectatorAmplitude_apply]
    apply if_neg
    intro hs
    have hS : y (e K.history) = p.1 :=
      (hs _ hSignOff).trans ((Steane.replaceBits_inside e _ _ _).trans (markedKeptRecord_sign a p.1 p.2))
    have hA : y ∘ e ∘ R.answer = p.2 := by
      funext j
      exact (hs _ (hAnswerOff j)).trans ((Steane.replaceBits_inside e _ _ _).trans
        (congrFun (markedKeptRecord_label a p.1 p.2) j))
    exact hp (Prod.ext hS.symm hA.symm)
  · simp

end QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeReplySpectatorAmplitude


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMarkedKeepLayout
open scoped BigOperators Classical Matrix

/-- A literal original reply reads its prepared message with the
loading workspace and copied report initialized. -/
def Prepared {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ) (msg : Str)
    (x : Qubits (arenaWidth n rounds extra)) : Prop :=
  (∀ j, x (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false) ∧
    (∀ j, x (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false) ∧
    ∀ j, x (arenaTail n rounds extra (L.report j)) = false

/-- The literal reply carries an arbitrary live quantum chart, writes
its own raw packet, and leaves the prepared message workspace unchanged. -/
theorem circuit_spectatorAmplitude {n k extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (core : Fin n ↪ Fin k)
    (hCore : core.trans live = arenaCore n rounds extra)
    (hTapeOff : ∀ j, arenaTail n rounds extra (L.tape j) ∉ Set.range live)
    (hReportOff : ∀ j, arenaTail n rounds extra (L.report j) ∉ Set.range live)
    (msg : Str) (x : Qubits (arenaWidth n rounds extra)) (φ : QState k)
    (hInput : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false)
    (hScratch : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false)
    (hReport : ∀ j, x (arenaTail n rounds extra (L.report j)) = false)
    (y : Qubits (arenaWidth n rounds extra)) :
    let report := L.report.trans (arenaTail n rounds extra)
    let raw := y ∘ report
    runLayered (L.circuit rounds) (Steane.spectatorAmplitude live x φ) y =
      Steane.spectatorAmplitude live (Steane.replaceBits report x raw) (nativeChartResponse core s msg φ raw) y := by
  intro report raw
  let coreWire := arenaCore n rounds extra
  let ψ := Steane.spectatorAmplitude live x φ
  let reset := Steane.replaceBits report y (fun _ => false)
  let saved := Steane.replaceBits report x raw
  let off := {j : Fin (arenaWidth n rounds extra) // j ∉ Set.range live}
  let same : Prop := ∀ j : off, y j.val = saved j.val
  have hReady (z : Qubits (n+L.tapeWidth+s.outW.length)) :
      let q := Steane.replaceBits (L.placement rounds) y z
      ψ q ≠ 0 →
      (∀ j, q (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false) ∧
      (∀ j, q (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false) ∧ q ∘ report = (fun _ => false) := by
    intro q hq
    have hSame : ∀ j, j ∉ Set.range live → q j = x j := by
      by_contra h
      exact hq (by rw [show ψ q = _ from Steane.spectatorAmplitude_apply live x φ q,if_neg h])
    exact ⟨fun j => (hSame _ (hTapeOff _)).trans (hInput j),
      fun j => (hSame _ (hTapeOff _)).trans (hScratch j),
      funext fun j => (hSame _ (hReportOff _)).trans (hReport j)⟩
  let body (v : Qubits n) := Steane.replaceBits (L.placement rounds) y
    (runtimeReplyBasis v (y ∘ arenaTail n rounds extra ∘ L.tape) (fun _ : Fin s.outW.length => false))
  let state : QState n := fun v => ψ (body v)
  let outcome : Outcome (some s) := raw
  have hRun : runLayered (L.circuit rounds) ψ y = response (some s) msg state outcome (y ∘ coreWire) :=
    L.circuit_prepared_fiber rounds msg ψ y hReady
  have hBody (v : Qubits n) : body v = Steane.replaceBits coreWire reset v := L.replaceBits_placement_basis rounds y v _
  have hNoCore (j : Fin (arenaWidth n rounds extra)) (hj : j ∉ Set.range live) : j ∉ Set.range coreWire := by
    rintro ⟨u,hu⟩
    exact hj ⟨core u,(congrArg (fun e : Fin n ↪ Fin (arenaWidth n rounds extra) => e u) hCore).trans hu⟩
  have hMatches (v : Qubits n) : (∀ j, j ∉ Set.range live → body v j = x j) ↔ same := by
    constructor
    · intro h j
      by_cases hj : j.val ∈ Set.range report
      · obtain ⟨u,hu⟩ := hj
        change y j.val = Steane.replaceBits report x raw j.val
        rw [← hu,Steane.replaceBits_inside]
        rfl
      · have he := h j.val j.property
        rw [hBody,Steane.replaceBits_outside _ _ _ _ (hNoCore _ j.property)] at he
        exact (Steane.replaceBits_outside report y (fun _ => false) _ hj).symm.trans
          (he.trans (Steane.replaceBits_outside report x raw _ hj).symm)
    · intro h j hj
      rw [hBody,Steane.replaceBits_outside _ _ _ _ (hNoCore j hj)]
      by_cases hr : j ∈ Set.range report
      · obtain ⟨u,rfl⟩ := hr
        exact (Steane.replaceBits_inside report y (fun _ => false) u).trans (hReport u).symm
      · exact (Steane.replaceBits_outside report y (fun _ => false) _ hr).trans
          ((h ⟨j,hj⟩).trans (Steane.replaceBits_outside report x raw _ hr))
  have hRestrict : reset ∘ live = y ∘ live := by
    funext j
    change Steane.replaceBits report y (fun _ => false) (live j) = y (live j)
    apply Steane.replaceBits_outside
    rintro ⟨u,hu⟩
    exact hReportOff u ⟨j,hu.symm⟩
  have hBodyLive (v : Qubits n) : body v ∘ live = Steane.replaceBits core (y ∘ live) v := by
    have hNested := Steane.replaceBits_nested core live reset (reset ∘ live) v
    rw [hCore,Steane.replaceBits_restrict] at hNested
    rw [hBody,← hNested,hRestrict]
    exact funext (Steane.replaceBits_inside live reset _)
  have hState : state = if same then (fun v => φ (Steane.replaceBits core (y ∘ live) v)) else 0 := by
    by_cases hs : same
    · rw [if_pos hs]
      funext v
      change Steane.spectatorAmplitude live x φ (body v) = _
      rw [Steane.spectatorAmplitude_apply, if_pos ((hMatches v).mpr hs), hBodyLive]
    · rw [if_neg hs]
      funext v
      change Steane.spectatorAmplitude live x φ (body v) = 0
      exact (Steane.spectatorAmplitude_apply live x φ _).trans (if_neg (fun h => hs ((hMatches v).mp h)))
  have hY : (∀ j, j ∉ Set.range live → y j = saved j) ↔ same :=
    ⟨fun h j => h j.val j.property,fun h j hj => h ⟨j,hj⟩⟩
  have hCoreRead : (y ∘ live) ∘ core = y ∘ coreWire := by
    funext j
    exact congrArg y (congrArg (fun e : Fin n ↪ Fin (arenaWidth n rounds extra) => e j) hCore)
  let result := nativeChartResponse core s msg φ raw (y ∘ live)
  have hRhs : Steane.spectatorAmplitude live saved (nativeChartResponse core s msg φ raw) y =
      (if same then result else 0) :=
    (Steane.spectatorAmplitude_apply live saved _ y).trans (if_congr hY rfl rfl)
  refine hRun.trans (Eq.trans ?_ hRhs.symm)
  by_cases hs : same
  · let slice : QState n := fun v => φ (Steane.replaceBits core (y ∘ live) v)
    have hSlice : state = slice := hState.trans (if_pos hs)
    exact (congrArg (fun p => response (some s) msg p outcome (y ∘ coreWire)) hSlice).trans
      ((congrArg (response (some s) msg slice outcome) hCoreRead.symm).trans (if_pos hs).symm)
  · have hZero : state = 0 := hState.trans (if_neg hs)
    have hResponse : response (some s) msg (0 : QState n) outcome (y ∘ coreWire) = 0 := by
      change project s.outW raw (runLayered s.circ (loadX s.inW (padEnc msg) (0 : QState n))) (y ∘ coreWire) = 0
      rw [← s.responseMatrix_mulVec,Matrix.mulVec_zero]
      simp [project]
    exact (congrArg (fun p => response (some s) msg p outcome (y ∘ coreWire)) hZero).trans
      (hResponse.trans (if_neg hs).symm)

/-- Each raw result stays in its own immutable bank. The coherent sum
over those results carries exactly the projected original response. -/
theorem circuit_spectatorAmplitude_sum {n k extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (core : Fin n ↪ Fin k)
    (hCore : core.trans live = arenaCore n rounds extra)
    (hTapeOff : ∀ j, arenaTail n rounds extra (L.tape j) ∉ Set.range live)
    (hReportOff : ∀ j, arenaTail n rounds extra (L.report j) ∉ Set.range live)
    (msg : Str) (x : Qubits (arenaWidth n rounds extra)) (φ : QState k)
    (hInput : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.input j))) = (padEnc msg).getD j.val false)
    (hScratch : ∀ j, x (arenaTail n rounds extra (L.tape (L.bank.scratch j))) = false)
    (hReport : ∀ j, x (arenaTail n rounds extra (L.report j)) = false) :
    let report := L.report.trans (arenaTail n rounds extra)
    runLayered (L.circuit rounds) (Steane.spectatorAmplitude live x φ) =
      ∑ raw : Qubits s.outW.length,
        Steane.spectatorAmplitude live (Steane.replaceBits report x raw) (nativeChartResponse core s msg φ raw) := by
  intro report
  funext y
  exact (L.circuit_spectatorAmplitude rounds live core hCore hTapeOff hReportOff msg x φ hInput hScratch hReport y).trans
    (Steane.spectatorAmplitude_sum_record_apply live report hReportOff x y (nativeChartResponse core s msg φ)).symm

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeArenaAttemptRecord


set_option autoImplicit false
set_option maxRecDepth 6100
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

abbrev NativeArenaAttemptReport (first second : ℕ) := Qubits first × (Bool × Qubits 9) × Qubits second

def nativeArenaAttemptRead {n m first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m) (x : Qubits m) : NativeArenaAttemptReport first second :=
  (x ∘ read₀, (x (slot (kept n).history), x ∘ slot ∘ (reentry n).answer), x ∘ read₁)

noncomputable def nativeArenaAttemptOutput {n m second : ℕ} (slot : Fin (width n) ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (formatted : Qubits m) (p : Bool × Qubits 9) (v : Qubits second) : Qubits m :=
  Steane.replaceBits read₁ (Steane.replaceBits slot formatted (markedKeptRecord (formatted ∘ slot) p.1 p.2)) v

/-- The arena reads the exact original raw pair, the binary side and
the reconstructed label from a branch's own immutable history. -/
theorem nativeArenaAttemptRead_output {n m first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (hSlot₀ : ∀ j, read₀ j ∉ Set.range slot) (hSlot₁ : ∀ j, read₁ j ∉ Set.range slot)
    (hRaw : ∀ j, read₀ j ∉ Set.range read₁) (formatted : Qubits m)
    (report : NativeArenaAttemptReport first second) (hFirst : formatted ∘ read₀ = report.1) :
    nativeArenaAttemptRead slot read₀ read₁ (nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2) = report := by
  let x := nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2
  have hSlot (j : Fin (width n)) : slot j ∉ Set.range read₁ := fun ⟨u,hu⟩ => hSlot₁ u ⟨j,hu.symm⟩
  have hRead₀ : x ∘ read₀ = report.1 := by
    funext j
    exact (Steane.replaceBits_outside _ _ _ _ (hRaw j)).trans
      ((Steane.replaceBits_outside slot _ _ _ (hSlot₀ j)).trans (congrFun hFirst j))
  have hRead₁ : x ∘ read₁ = report.2.2 := funext (Steane.replaceBits_inside _ _ _)
  have hRecord : x ∘ slot = markedKeptRecord (formatted ∘ slot) report.2.1.1 report.2.1.2 := by
    funext j
    exact (Steane.replaceBits_outside read₁ _ _ _ (hSlot j)).trans (Steane.replaceBits_inside slot _ _ j)
  have hSign : x (slot (kept n).history) = report.2.1.1 :=
    (congrFun hRecord _).trans (markedKeptRecord_sign _ _ _)
  have hLabel : x ∘ slot ∘ (reentry n).answer = report.2.1.2 :=
    (congrArg (fun z => z ∘ (reentry n).answer) hRecord).trans (markedKeptRecord_label _ _ _)
  exact Prod.ext hRead₀ (Prod.ext (Prod.ext hSign hLabel) hRead₁)

theorem nativeArenaAttemptOutput_outside {n m second : ℕ} (slot : Fin (width n) ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (formatted : Qubits m) (p : Bool × Qubits 9) (v : Qubits second) (j : Fin m)
    (hSlot : j ∉ Set.range slot) (hRaw : j ∉ Set.range read₁) :
    nativeArenaAttemptOutput slot read₁ formatted p v j = formatted j :=
  (Steane.replaceBits_outside read₁ _ _ _ hRaw).trans (Steane.replaceBits_outside slot _ _ _ hSlot)

/-- The side against which this attempt is counted is the formatter's
original policy bit throughout extraction and the second reply. -/
theorem nativeArenaAttemptOutput_expectedBad {n m second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (read₁ : Fin second ↪ Fin m) (formatted : Qubits m) (p : Bool × Qubits 9) (v : Qubits second)
    (hRaw : slot (outcome n .expectedBad) ∉ Set.range read₁) :
    nativeArenaAttemptOutput slot read₁ formatted p v (slot (outcome n .expectedBad)) = formatted (slot (outcome n .expectedBad)) := by
  let K := kept n
  let w := outcome n .expectedBad
  have hAnswer : w ∉ Set.range (reentry n).answer := fun ⟨j,hj⟩ => answer_ne_outcome n j .expectedBad hj
  have hData : w ∉ Set.range K.defect.data := K.outcomeOff .expectedBad (by decide)
  have hNe (q : NativeMarkedOutcome.Wire) (hq : q ≠ .expectedBad) : w ≠ K.outcome q :=
    fun h => hq ((K.outcome.injective h).symm)
  calc
    _ = markedKeptRecord (formatted ∘ slot) p.1 p.2 w :=
      (Steane.replaceBits_outside read₁ _ _ _ hRaw).trans (Steane.replaceBits_inside slot _ _ w)
    _ = K.reportedBasis (formatted ∘ slot) p.1 w := Steane.replaceBits_outside _ _ _ _ hAnswer
    _ = _ := K.reportedBasis_off _ _ _ hData (K.historyOffOutcome .expectedBad).symm
      (hNe .failure (by decide)) (hNe .wrong (by decide)) (hNe .abortNow (by decide)) (hNe .abortNext (by decide))

/-- Apart from the current local slot and formatter workspace, only the
two copied raw report banks change in the recorded basis assignment. -/
def nativeArenaAttemptTouched {n m bank first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (work : Fin bank ↪ Fin m) (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m) : Set (Fin m) :=
  Set.range slot ∪ Set.range work ∪ Set.range read₀ ∪ Set.range read₁

theorem nativeArenaAttemptOutput_preserves {n m bank first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (work : Fin bank ↪ Fin m) (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (x formatted : Qubits m) (report : NativeArenaAttemptReport first second)
    (h : ∀ j, j ∉ Set.range work → j ∉ Set.range slot → formatted j = Steane.replaceBits read₀ x report.1 j)
    (j : Fin m) (hj : j ∉ nativeArenaAttemptTouched slot work read₀ read₁) :
    nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2 j = x j := by
  have hSlot : j ∉ Set.range slot := fun h => hj (Or.inl (Or.inl (Or.inl h)))
  have hWork : j ∉ Set.range work := fun h => hj (Or.inl (Or.inl (Or.inr h)))
  have hRaw₀ : j ∉ Set.range read₀ := fun h => hj (Or.inl (Or.inr h))
  have hRaw₁ : j ∉ Set.range read₁ := fun h => hj (Or.inr h)
  exact (nativeArenaAttemptOutput_outside slot read₁ formatted report.2.1 report.2.2 j hSlot hRaw₁).trans
    ((h j hWork hSlot).trans (Steane.replaceBits_outside _ _ _ _ hRaw₀))

theorem nativeArenaAttemptRead_formatted {n m bank first second : ℕ} (slot : Fin (width n) ↪ Fin m)
    (work : Fin bank ↪ Fin m) (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (x formatted : Qubits m) (report : NativeArenaAttemptReport first second)
    (h : ∀ j, j ∉ Set.range work → j ∉ Set.range slot → formatted j = Steane.replaceBits read₀ x report.1 j)
    (hWork : ∀ j, read₀ j ∉ Set.range work) (hSlot₀ : ∀ j, read₀ j ∉ Set.range slot)
    (hSlot₁ : ∀ j, read₁ j ∉ Set.range slot) (hRaw : ∀ j, read₀ j ∉ Set.range read₁) :
    nativeArenaAttemptRead slot read₀ read₁ (nativeArenaAttemptOutput slot read₁ formatted report.2.1 report.2.2) = report :=
  nativeArenaAttemptRead_output slot read₀ read₁ hSlot₀ hSlot₁ hRaw formatted report
    (funext fun j => (h _ (hWork j) (hSlot₀ j)).trans (Steane.replaceBits_inside _ _ _ j))

/-- Previous records can be read directly from the ambient basis or
from its fixed spectator assignment. -/
theorem nativeArenaAttemptRead_congr {n k m first second : ℕ} (live : Fin k ↪ Fin m) (slot : Fin (width n) ↪ Fin m)
    (read₀ : Fin first ↪ Fin m) (read₁ : Fin second ↪ Fin m)
    (hRaw₀ : ∀ j, read₀ j ∉ Set.range live) (hRaw₁ : ∀ j, read₁ j ∉ Set.range live)
    (hSign : slot (kept n).history ∉ Set.range live) (hAnswer : ∀ j, slot ((reentry n).answer j) ∉ Set.range live)
    (x y : Qubits m) (h : ∀ j, j ∉ Set.range live → x j = y j) :
    nativeArenaAttemptRead slot read₀ read₁ x = nativeArenaAttemptRead slot read₀ read₁ y :=
  Prod.ext (funext (fun j => h _ (hRaw₀ j)))
    (Prod.ext (Prod.ext (h _ hSign) (funext (fun j => h _ (hAnswer j)))) (funext (fun j => h _ (hRaw₁ j))))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedHistoryStep


set_option autoImplicit false
set_option maxRecDepth 8700
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout MarkedReplyPorts
open scoped BigOperators Classical

private theorem cvqcPrivate4_runLayered_record_sum {m : ℕ} {U : Type*} [Fintype U]
    (c : Layered m) (branch : U → QState m) :
    runLayered c (∑ u, branch u) = ∑ u, runLayered c (branch u) := by
  simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear c) branch Finset.univ

private theorem cvqcPrivate4_circuit_sum_of_stages {n rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds)
    {U V W : Type*} [Fintype U] [Fintype V] [Fintype W] (input : QState (arenaWidth n rounds extra))
    (first : U → QState (arenaWidth n rounds extra)) (kept : U → V → QState (arenaWidth n rounds extra))
    (second : U → V → W → QState (arenaWidth n rounds extra))
    (hFirst : runLayered (A.firstPorts.circuit rounds) input = ∑ u, first u)
    (hKeep : ∀ u, runLayered (placedCircuit (extra := extra) i A.second A.anchor) (runLayered A.formatRecord (first u)) =
      ∑ p, kept u p)
    (hSecond : ∀ u p, runLayered (A.secondPorts.circuit rounds) (kept u p) = ∑ v, second u p v) :
    runLayered (A.circuit i) input = ∑ u, ∑ p, ∑ v, second u p v := by
  let keptWord := placedCircuit (extra := extra) i A.second A.anchor
  let secondWord := A.secondPorts.circuit rounds
  let formatted := fun u => runLayered A.formatRecord (first u)
  let actualKept := fun u => runLayered keptWord (formatted u)
  calc
    _ = runLayered secondWord (runLayered keptWord (runLayered A.formatRecord (∑ u, first u))) :=
      (A.circuit_run i input).trans (congrArg (fun ψ => runLayered secondWord (runLayered keptWord (runLayered A.formatRecord ψ))) hFirst)
    _ = runLayered secondWord (runLayered keptWord (∑ u, formatted u)) :=
      congrArg (fun ψ => runLayered secondWord (runLayered keptWord ψ)) (cvqcPrivate4_runLayered_record_sum A.formatRecord first)
    _ = runLayered secondWord (∑ u, actualKept u) := congrArg (runLayered secondWord) (cvqcPrivate4_runLayered_record_sum keptWord formatted)
    _ = ∑ u, runLayered secondWord (actualKept u) := cvqcPrivate4_runLayered_record_sum secondWord actualKept
    _ = _ := by
      apply Finset.sum_congr rfl
      intro u _
      have h := congrArg (runLayered secondWord) (hKeep u)
      exact h.trans ((cvqcPrivate4_runLayered_record_sum secondWord (kept u)).trans
        (Finset.sum_congr rfl fun p _ => hSecond u p))

/-- An original recorded attempt has the literal first response, the
selected signed extraction, and the literal second response on every
refined history. The three history registers remain in the arena. -/
theorem circuit_spectatorAmplitude {n k rounds extra : ℕ} (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds)
    (core : Fin n ↪ Fin k) (hMono : StrictMono core) (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (hCore : core.trans live = arenaCore n rounds extra) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hi : i ∉ used)
    (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)))
    (msg₀ msg₁ : Str) (x : Qubits (arenaWidth n rounds extra)) (φ : QState k)
    (hFirst : A.firstPorts.Prepared rounds msg₀ x)
    (formatted : Qubits A.first.outW.length → Qubits (arenaWidth n rounds extra))
    (decoded : Qubits A.first.outW.length → DefectSetting)
    (selected : Qubits A.first.outW.length → MarkedContinuationSetting) :
    let e := attemptPlacement n rounds extra i
    let firstRaw := A.firstPorts.report.trans (arenaTail n rounds extra)
    let secondRaw := A.secondPorts.report.trans (arenaTail n rounds extra)
    let a := fun u => formatted u ∘ e
    let keptAt := fun u (p : Bool × Qubits 9) => Steane.replaceBits e (formatted u) (markedKeptRecord (a u) p.1 p.2)
    let firstState := fun u => nativeChartResponse core A.first msg₀ φ u
    let wideCore := core.trans (regularTagInputWire k)
    let reentered := fun u (p : Bool × Qubits 9) => nativeMarkedReentryBranch (placeSourceRound core A.second) A.anchor
      (decoded u) (a u ((defect n).record (.inl 0))) p.1 (selected u) p.2 (firstState u)
    (∀ u, runLayered A.formatRecord (Steane.spectatorAmplitude live (Steane.replaceBits firstRaw x u) (firstState u)) =
      Steane.spectatorAmplitude live (formatted u) (firstState u)) →
    (∀ u w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → a u w = false) →
    (∀ u j, j ∉ Set.range (regularTagInputWire n) → a u ((defect n).data j) = false) →
    (∀ u, a u ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      a u ((defect n).record (.inr q)) = defectRecordBit (decoded u) (.inr q)) →
    (∀ u, a u ∘ (continuation n).record = (selected u).record) →
    (∀ u p, A.secondPorts.Prepared rounds msg₁ (keptAt u p)) →
    runLayered (A.circuit i) (Steane.spectatorAmplitude live x φ) =
      ∑ u : Qubits A.first.outW.length, ∑ p : Bool × Qubits 9, ∑ v : Qubits A.second.outW.length,
        Steane.spectatorAmplitude E.ambient (Steane.replaceBits secondRaw (keptAt u p) v)
          (nativeChartResponse wideCore A.second msg₁ (reentered u p) v) := by
  intro e firstRaw secondRaw a keptAt firstState wideCore reentered hFormat hReady hChart hDecoded hSelected hSecond
  have hCarried : wideCore.trans E.ambient = arenaCore n rounds extra := by
    apply Function.Embedding.ext
    intro j
    exact (congrArg (fun f : Fin k ↪ Fin (arenaWidth n rounds extra) => f (core j)) E.carried).trans
      (congrArg (fun f : Fin n ↪ Fin (arenaWidth n rounds extra) => f j) hCore)
  have hTail := nativeArenaChartSupport_tail hLive
  have hWideTail := nativeArenaChartSupport_tail (E.support hLive)
  let afterFirst := fun u => Steane.spectatorAmplitude live (Steane.replaceBits firstRaw x u) (firstState u)
  let afterKeep := fun u p => Steane.spectatorAmplitude E.ambient (keptAt u p) (reentered u p)
  let afterSecond := fun u p v => Steane.spectatorAmplitude E.ambient (Steane.replaceBits secondRaw (keptAt u p) v)
    (nativeChartResponse wideCore A.second msg₁ (reentered u p) v)
  have hFirstRun : runLayered (A.firstPorts.circuit rounds) (Steane.spectatorAmplitude live x φ) = ∑ u, afterFirst u :=
    A.firstPorts.circuit_spectatorAmplitude_sum rounds live core hCore (fun _ => hTail _) (fun _ => hTail _)
      msg₀ x φ hFirst.1 hFirst.2.1 hFirst.2.2
  have hKeepRun (u : Qubits A.first.outW.length) :
      runLayered (placedCircuit (extra := extra) i A.second A.anchor) (runLayered A.formatRecord (afterFirst u)) =
        ∑ p, afterKeep u p :=
    (congrArg (runLayered (placedCircuit (extra := extra) i A.second A.anchor)) (hFormat u)).trans
      (placedCircuit_spectatorAmplitude_sum i A.second A.anchor core hMono live hCore used hLive hi E
        (formatted u) (firstState u) (hReady u) (hChart u) (decoded u) (hDecoded u) (selected u) (hSelected u))
  have hSecondRun (u : Qubits A.first.outW.length) (p : Bool × Qubits 9) :
      runLayered (A.secondPorts.circuit rounds) (afterKeep u p) = ∑ v, afterSecond u p v :=
    A.secondPorts.circuit_spectatorAmplitude_sum rounds E.ambient wideCore hCarried (fun _ => hWideTail _) (fun _ => hWideTail _)
      msg₁ (keptAt u p) (reentered u p) (hSecond u p).1 (hSecond u p).2.1 (hSecond u p).2.2
  change _ = ∑ u, ∑ p, ∑ v, afterSecond u p v
  exact cvqcPrivate4_circuit_sum_of_stages A i (Steane.spectatorAmplitude live x φ) afterFirst afterKeep afterSecond hFirstRun hKeepRun hSecondRun

end QSampVerif.HNTest.NativeLabel.MarkedRuntimeAttempt

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketDirectResponse


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation HNTest.NativeMeasurement
open scoped Classical Matrix Kronecker

/-- The native response with its retained complete raw report, on the
prover's actual workspace. The selected word is an output label. -/
noncomputable def nativePacketResponse {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str) :
    Matrix (NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) (Qubits n) ℂ :=
  Matrix.of fun p x =>
    if nativePacketReportCopy s select p.2.1 = p then s.responseMatrix msg p.2.1 x else 0

/-- The arbitrary prover's input space has no required measured-packet
factor. Relabeling its basis gives the original factored presentation. -/
theorem nativePacketResponse_submatrix {n width : ℕ} {A : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n) :
    (nativePacketResponse s select msg).submatrix id chart = nativePacketMeasuredRound s select msg chart := rfl

/-- Retaining the complete original report and its selected word is an
isometry for every prover workspace and reply list. -/
theorem nativePacketResponse_isometry {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str) :
    let M := nativePacketResponse s select msg
    Mᴴ * M = 1 := by
  intro M
  ext i j
  let e : Qubits n ↪ NativeMeasuredWord width × (Qubits n × Qubits s.outW.length) :=
    ⟨nativePacketReportCopy s select,fun _ _ h => congrArg (fun p => p.2.1) h⟩
  let U := s.responseMatrix msg
  let f (p : NativeMeasuredWord width × (Qubits n × Qubits s.outW.length)) := star (M p i) * M p j
  change (∑ p, f p) = _
  have hOutside (p) (hp : p ∉ Finset.univ.map e) : f p = 0 := by
    have hne : nativePacketReportCopy s select p.2.1 ≠ p := fun h =>
      hp (Finset.mem_map.mpr ⟨p.2.1,Finset.mem_univ _,h⟩)
    simp only [f,M,nativePacketResponse,Matrix.of_apply,if_neg hne,star_zero,zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun p _ hp => hOutside p hp),Finset.sum_map]
  have hAt (x : Qubits n) : f (e x) = star (U x i) * U x j := by
    have hp : nativePacketReportCopy s select (e x).2.1 = e x := rfl
    simp only [f,M,nativePacketResponse,Matrix.of_apply,if_pos hp]
    rfl
  simp only [hAt]
  change (Uᴴ * U) i j = _
  rw [RoundStep.responseMatrix_unitary]

/-- The output condition on the selected word and the literal complete
raw-reply Kraus operator are distinct coordinates of the same row. -/
theorem nativePacketResponse_raw {n width : ℕ} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (raw : Qubits s.outW.length) (w : NativeMeasuredWord width) (x z : Qubits n) :
    nativePacketResponse s select msg (w,x,raw) z =
      if w = select raw then answerOperator s msg raw x z else 0 := by
  have hCopy : nativePacketReportCopy s select x = (w,x,raw) ↔
      w = select raw ∧ (fun i => x (s.outW.get i)) = raw := by
    constructor
    · intro h
      have hr : (fun i => x (s.outW.get i)) = raw := congrArg (fun p => p.2.2) h
      have hw : select (fun i => x (s.outW.get i)) = w := congrArg Prod.fst h
      exact ⟨hw.symm.trans (congrArg select hr),hr⟩
    · rintro ⟨hw,hr⟩
      change (select (fun i => x (s.outW.get i)),x,(fun i => x (s.outW.get i))) = _
      rw [hr,hw]
  simp only [nativePacketResponse,Matrix.of_apply,hCopy,answerOperator,reportRows,decide_eq_true_eq,ite_and]

/-- Compose the native response with the carried ciphertext in the
original prover basis and retain the exact selected output condition. -/
theorem nativePacketResponse_raw_mul {n width : ℕ} {C : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ) (raw : Qubits s.outW.length)
    (w : NativeMeasuredWord width) (x : Qubits n) (z : NativeMeasuredWord width × C) :
    (nativePacketResponse s select msg * K) (w,x,raw) z =
      if w = select raw then (answerOperator s msg raw * K) x z else 0 := by
  by_cases h : w = select raw <;>
    simp only [Matrix.mul_apply,nativePacketResponse_raw,h,if_true,if_false,zero_mul,Finset.sum_const_zero]

/-- For one literal complete raw report, put the native Pauli label on
the independent measured input of the carried ciphertext map. -/
noncomputable def nativePacketResponsePauli {n width : ℕ} {C : Type*} (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    Matrix (Qubits n) C ℂ :=
  (measuredPauliCoeff (nativePacketResponse s select msg * K) q).submatrix (fun p => (p,raw)) id

theorem nativePacketResponsePauli_eq_factored {n width : ℕ} {A C : Type*} [Fintype A] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (chart : NativeMeasuredWord width × A ≃ Qubits n)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ)
    (raw : Qubits s.outW.length) (q : NativeMeasuredWord width × NativeMeasuredWord width) :
    nativePacketResponsePauli s select msg K raw q =
      nativePacketPauliCarriedRawBranch s select msg chart (K.submatrix chart id) raw q := by
  let M := nativePacketResponse s select msg
  have hRaw : nativePacketRawRound s select msg chart raw = M.submatrix (fun p => (p.1,p.2,raw)) chart := rfl
  unfold nativePacketResponsePauli nativePacketPauliCarriedRawBranch
  rw [hRaw,← Matrix.submatrix_mul _ _ _ chart _ chart.bijective]
  rfl

/-- All exact raw and Pauli coefficients spend precisely the carried
reference, irrespective of the dimension of the native prover workspace. -/
theorem nativePacketResponsePauli_reference {n width : ℕ} {C : Type*} [Fintype C] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ) (Ω : Matrix C C ℂ) :
    let W := NativeMeasuredWord width
    let Ω₀ := (((Fintype.card W : ℂ)⁻¹) • (1 : Matrix W W ℂ)) ⊗ₖ Ω
    (∑ raw : Qubits s.outW.length, ∑ q : W × W, refMass Ω (nativePacketResponsePauli s select msg K raw q)) =
      refMass Ω₀ K := by
  intro W Ω₀
  let U := nativePacketResponse s select msg
  let M := U * K
  have hRows (N : Matrix (Qubits n × Qubits s.outW.length) C ℂ) :
      ∑ raw : Qubits s.outW.length, refMass Ω (N.submatrix (fun x => (x,raw)) id) = refMass Ω N := by
    have hCongr (raw : Qubits s.outW.length) :
        N.submatrix (fun x => (x,raw)) id * Ω * (N.submatrix (fun x => (x,raw)) id)ᴴ =
          (N * Ω * Nᴴ).submatrix (fun x => (x,raw)) (fun x => (x,raw)) := by
      symm
      rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
    simp only [refMass,hCongr,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum]
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [Finset.sum_comm]
  simp only [nativePacketResponsePauli,hRows]
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  simp only [refMass,Complex.re_sum] at h ⊢
  change (∑ q : W × W, (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace.re) = _
  rw [h]
  change (((U * K) * Ω₀ * (U * K)ᴴ).trace).re = _
  have hRotate : (U * K) * Ω₀ * (U * K)ᴴ = U * (K * Ω₀ * Kᴴ) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hRotate,Matrix.trace_mul_cycle,nativePacketResponse_isometry,Matrix.one_mul]

/-- The original measured pad average is exact on the unfactored
native workspace and leaves all raw report information in its Kraus map. -/
theorem nativePacketResponse_originalPad_twirl {n width : ℕ} {C : Type*} [Fintype C] (s : RoundStep n)
    (select : Qubits s.outW.length → NativeMeasuredWord width) (msg : Str)
    (K : Matrix (Qubits n) (NativeMeasuredWord width × C) ℂ) (raw : Qubits s.outW.length)
    (accept : Finset (NativeMeasuredWord width))
    (τ : Matrix (NativeMeasuredWord width × C) (NativeMeasuredWord width × C) ℂ) :
    let W := NativeMeasuredWord width
    let actual := answerOperator s msg raw * K
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if select raw+pad.1 ∈ accept then
        let V : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
        V * τ * Vᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (nativePacketResponsePauli s select msg K raw) y q
      R * τ * Rᴴ := by
  intro W actual
  let M := (nativePacketResponse s select msg * K).submatrix
    (fun p : W × Qubits n => (p.1,p.2,raw)) id
  have hGuard (y : W) (pad : W × W) : y+pad.1 = select raw ↔ y = select raw+pad.1 := by
    have hAdd (a b : W) : (a+b)+b = a := by
      funext i
      exact (by decide : ∀ x z : ZMod 2, (x+z)+z = x) (a i) (b i)
    exact ⟨fun h => (hAdd y pad.1).symm.trans (congrArg (·+pad.1) h),fun h => by rw [h,hAdd]⟩
  let V (pad : W × W) : Matrix (Qubits n) (W × C) ℂ := actual * nativePacketInputPad pad
  have hRetained (pad : W × W) (y : W) :
      retainedPaddedBranch M y pad =
        if y = select raw+pad.1 then V pad else 0 := by
    apply Matrix.mulVec_injective
    funext u x
    rw [retainedPaddedBranch_nativePacketMaskedVector]
    have hRow (w : W) :
        (M *ᵥ nativePacketIncomingMaskedVector pad u) (w,x) =
          if w = select raw then (actual *ᵥ nativePacketIncomingMaskedVector pad u) x else 0 := by
      by_cases he : w = select raw <;>
        simp only [Matrix.mulVec,dotProduct,M,Matrix.submatrix_apply,id_eq,nativePacketResponse_raw_mul,
          he,if_true,if_false,zero_mul,Finset.sum_const_zero,actual]
    rw [hRow]
    by_cases h : y = select raw+pad.1
    · rw [if_pos ((hGuard y pad).mpr h),if_pos h]
      change _ = ((actual * nativePacketInputPad (C := C) pad) *ᵥ u) x
      rw [← Matrix.mulVec_mulVec u actual (nativePacketInputPad (C := C) pad),nativePacketInputPad_mulVec]
    · simp only [if_neg h,if_neg ((hGuard y pad).not.mpr h),Matrix.zero_mulVec,Pi.zero_apply]
  calc
    _ = (Fintype.card (W × W) : ℂ)⁻¹ • ∑ pad : W × W, ∑ y ∈ accept,
        retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ := by
      apply congrArg (_ • ·)
      apply Finset.sum_congr rfl
      intro pad _
      rw [show (∑ y ∈ accept, retainedPaddedBranch M y pad * τ * (retainedPaddedBranch M y pad)ᴴ) =
        ∑ y ∈ accept, if y = select raw+pad.1 then V pad * τ * (V pad)ᴴ else 0 from by
        apply Finset.sum_congr rfl
        intro y _
        rw [hRetained]
        by_cases h : y = select raw+pad.1 <;> simp only [h,if_true,if_false,Matrix.zero_mul]]
      rw [Finset.sum_ite_eq']
    _ = _ := retainedReport_postselected_twirl M τ accept

/-- The complete adaptive reference history on the arbitrary native
prover, with measured input coordinates supplied by the prepared state. -/
noncomputable def nativePreparedPacketDirectHistoryOperator {n : ℕ} {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) :
    (k : ℕ) → NativePacketPauliHistory m step k → Matrix (Qubits n) (C k) ℂ
  | 0,_ => K
  | k+1,(old,raw,q) =>
    let tr := nativePacketPauliTranscript m step next initial k old
    let prior := nativePreparedPacketDirectHistoryOperator m step select next initial W K k old
    nativePacketResponsePauli (step k) (select k tr) (next tr) (prior * (W k tr)ᴴ) raw q

/-- The exact adaptive reference budget uses the same complete prover
replies as the direct ciphertext coefficient at each original cut. -/
theorem nativePreparedPacketDirectHistory_reference_on {n : ℕ} {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (rounds : ℕ) (hReference : ∀ k < rounds, ∀ tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (Ω rounds)
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K rounds history)) =
        refMass (Ω 0) K := by
  induction rounds with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) K) = _
    simp
  | succ k ih =>
    rw [← ih (fun j hj => hReference j (hj.trans (Nat.lt_succ_self k)))]
    let Label := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)
    change (∑ history : NativePacketPauliHistory m step k × (Qubits (step k).outW.length × Label),
      refMass (Ω (k+1)) (nativePreparedPacketDirectHistoryOperator m step select next initial W K (k+1) history)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro prev _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript m step next initial k prev
    let prior := nativePreparedPacketDirectHistoryOperator m step select next initial W K k prev
    rw [hReference k (Nat.lt_succ_self k) tr]
    have h := nativePacketResponsePauli_reference (step k) (select k tr) (next tr) (prior * (W k tr)ᴴ) (Ω (k+1))
    simpa only [nativePreparedPacketDirectHistoryOperator,refMass,nativePreparedPacketReference,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc,prior,tr] using h

theorem nativePreparedPacketDirectHistory_reference {n : ℕ} {C : ℕ → Type*} [∀ k, Fintype (C k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × C (k+1)) (C k) ℂ)
    (K : Matrix (Qubits n) (C 0) ℂ) (Ω : ∀ k, Matrix (C k) (C k) ℂ)
    (hReference : ∀ k tr, Ω k = nativePreparedPacketReference (W k tr) (Ω (k+1))) (rounds : ℕ) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (Ω rounds)
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K rounds history)) =
        refMass (Ω 0) K :=
  nativePreparedPacketDirectHistory_reference_on m step select next initial W K Ω rounds (fun k _ => hReference k)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourDirectResourceNode


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate6_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate6_Key (m : ℕ) := cvqcPrivate6_Word m × cvqcPrivate6_Word m
private abbrev cvqcPrivate6_Reports (n : ℕ) := Fin 3 → cvqcPrivate6_Word n

/-- Absorb the clear survivor correction into the original rectangular
ciphertext operator. It depends only on the Pauli coefficient and
the fixed support indicator. -/
noncomputable def nativeFourDirectResidual {n : ℕ} {S B : Type*} (bad : Fin 4 → Bool)
    (q : cvqcPrivate6_Key (3*n)) (A : Matrix B (cvqcPrivate6_Word n × S) ℂ) : Matrix B (cvqcPrivate6_Word n × S) ℂ :=
  if parentBad bad then A
  else
    let p := measuredPaulisOfReport q
    residualWithRootPauli A (replacementLabels (selectedBadChild bad) p.x p.z)

theorem nativeFourDirectResidual_refMass {n : ℕ} {S B : Type*} [Fintype S] [Fintype B] [DecidableEq S]
    (Ω : Matrix S S ℂ) (bad : Fin 4 → Bool) (q : cvqcPrivate6_Key (3*n)) (A : Matrix B (cvqcPrivate6_Word n × S) ℂ) :
    refMass (liveReference (cvqcPrivate6_Word n) Ω) (nativeFourDirectResidual bad q A) =
      refMass (liveReference (cvqcPrivate6_Word n) Ω) A := by
  unfold nativeFourDirectResidual
  split
  · rfl
  · exact residualWithRootPauli_refMass Ω _ _

private theorem cvqcPrivate6_sourceFourSign_square (a : ZMod 2) : PauliBinary.sign a * PauliBinary.sign a = 1 := by
  rw [← PauliBinary.sign_add,(by decide : ∀ b : ZMod 2, b+b=0),PauliBinary.sign_zero]

private theorem cvqcPrivate6_nativeFourSingleCoefficient {m : ℕ} {A B : Type*} (q : cvqcPrivate6_Key m) (K : Matrix B A ℂ) :
    let M : Matrix (cvqcPrivate6_Word m × (Unit × B)) (cvqcPrivate6_Word m × A) ℂ :=
      Matrix.of fun x y => if x.1 = y.1+q.1 then PauliBinary.sign (q.2 ⬝ᵥ y.1) * K x.2.2 y.2 else 0
    retainedPauliResidual M q () = K := by
  intro M
  ext b a
  have hCard : (Fintype.card (cvqcPrivate6_Word m) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [retainedPauliResidual,Matrix.submatrix_apply,id_eq,measuredPauliCoeff,Matrix.of_apply,
    M,if_true,← mul_assoc,cvqcPrivate6_sourceFourSign_square,one_mul,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [inv_mul_cancel₀ hCard,one_mul]

/-- The original accepted clear CSS row can be reduced at its exact
native response coefficient, even when the prover's workspace is too
small to admit an honest packet split. -/
theorem nativeFourDirectRow_framed {n : ℕ} {S B : Type*} [Fintype S]
    (V : AddSubgroup (cvqcPrivate6_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate6_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : cvqcPrivate6_Key n) (q : cvqcPrivate6_Key (3*n)) (A : Matrix B (cvqcPrivate6_Word n × S) ℂ)
    (r : cvqcPrivate6_Reports n) (hr : r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V) :
    amplitudeDensity (retainedDecodedPauliBranch (fun _ => A) (trapJoin r) q *ᵥ preparedPaddedCSSNode children aux p) =
      amplitudeDensity (nativeFourDirectResidual bad q A *ᵥ rootPad p
        (fun x : cvqcPrivate6_Word n × S => framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2)) := by
  let M : Matrix (cvqcPrivate6_Word (3*n) × (Unit × B)) (cvqcPrivate6_Word (3*n) × (cvqcPrivate6_Word n × S)) ℂ :=
    Matrix.of fun x y => if x.1 = y.1+q.1 then PauliBinary.sign (q.2 ⬝ᵥ y.1) * A x.2.2 y.2 else 0
  have hA : retainedPauliResidual M q () = A := cvqcPrivate6_nativeFourSingleCoefficient q A
  have hBranch : (retainedDecodedPauliBranch (measuredPauliCoeff M) (trapJoin r) q).submatrix (fun b => ((),b)) id =
      retainedDecodedPauliBranch (fun _ => A) (trapJoin r) q := by
    ext b x
    simp only [retainedDecodedPauliBranch,Matrix.submatrix_apply,Matrix.of_apply,id_eq]
    split
    · change _ * retainedPauliResidual M q () b x.2 = _
      rw [hA]
    · rfl
  have hResidual : framedNodeResidual bad M q () = nativeFourDirectResidual bad q A := by
    simp only [framedNodeResidual,nativeFourDirectResidual,hA]
  have h := acceptedPaddedCSSNode_framed V s hs bad children hClean aux p M q () r
  unfold acceptedPaddedCSSNodeBranch at h
  dsimp only at h
  rw [if_pos hr,hBranch,hResidual] at h
  exact h

/-- The direct coefficients of an arbitrary native Four response spend
the same collective reference after absorbing the fixed survivor
Paulis. All actual raw reply coordinates are retained. -/
theorem nativeFourDirectNode_reference {n ambient : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (step : RoundStep ambient)
    (select : Qubits step.outW.length → cvqcPrivate6_Word (3*n)) (message : Str) (bad : Fin 4 → Bool)
    (K : Matrix (Qubits ambient) (cvqcPrivate6_Word (3*n) × (cvqcPrivate6_Word n × S)) ℂ) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : cvqcPrivate6_Key (3*n),
      refMass (liveReference (cvqcPrivate6_Word n) Ω)
        (nativeFourDirectResidual bad q (nativePacketResponsePauli step select message K raw q))) =
      refMass (extendMeasuredReference (3*n) (liveReference (cvqcPrivate6_Word n) Ω)) K := by
  simp only [nativeFourDirectResidual_refMass]
  exact nativePacketResponsePauli_reference step select message K (liveReference (cvqcPrivate6_Word n) Ω)

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourDirectResourceTwirl


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate7_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate7_Key (m : ℕ) := cvqcPrivate7_Word m × cvqcPrivate7_Word m
private abbrev cvqcPrivate7_Reports (n : ℕ) := Fin 3 → cvqcPrivate7_Word n

private theorem cvqcPrivate7_resourceAmplitudeDensity_mulVec {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (x : A → ℂ) :
    amplitudeDensity (K *ᵥ x) = K * amplitudeDensity x * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit,Matrix.vecMulVec_eq Unit,← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol,Matrix.replicateCol_mulVec,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

private def cvqcPrivate7_nativeFourClearWordEquiv (n : ℕ) : cvqcPrivate7_Reports n ≃ cvqcPrivate7_Word (3*n) where
  toFun := trapJoin
  invFun := trapBlock
  left_inv r := funext (trapBlock_trapJoin r)
  right_inv x := by
    funext i
    change x (finProdFinEquiv (finProdFinEquiv.symm i)) = x i
    rw [Equiv.apply_symm_apply]

private noncomputable def cvqcPrivate7_nativeFourCSSWords {n : ℕ} (V : AddSubgroup (cvqcPrivate7_Word n)) : Finset (cvqcPrivate7_Word (3*n)) :=
  Finset.univ.filter fun y => (trapBlock y) 0 ∈ V ∧ (trapBlock y) 1 ∈ cssPhaseStabilizers V ∧ (trapBlock y) 2 ∈ V

/-- For a fixed full raw reply of any prover, averaging the actual
consumed pad gives precisely the accepted CSS rows with their original
ciphertext coefficients. The survivor pad is still present and its
Pauli frame is absorbed into the same raw coefficient. -/
theorem nativeFourDirectNode_framed_twirl {n ambient : ℕ} {S : Type*} [Fintype S]
    (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate7_Word (3*n)) (msg : Str)
    (raw : Qubits step.outW.length) (K : Matrix (Qubits ambient) (cvqcPrivate7_Word (3*n) × (cvqcPrivate7_Word n × S)) ℂ)
    (V : AddSubgroup (cvqcPrivate7_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate7_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : cvqcPrivate7_Key n) :
    let W := cvqcPrivate7_Word (3*n)
    let input := preparedPaddedCSSNode children aux p
    let valid (r : cvqcPrivate7_Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if valid (trapBlock (select raw+pad.1)) then
        amplitudeDensity ((answerOperator step msg raw * K * nativePacketInputPad pad) *ᵥ input)
      else 0) =
    ∑ q : W × W, ∑ r : cvqcPrivate7_Reports n, if valid r then
      amplitudeDensity (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg K raw q) *ᵥ
        rootPad p (fun x : cvqcPrivate7_Word n × S => framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2))
      else 0 := by
  intro W input valid
  let accepted := cvqcPrivate7_nativeFourCSSWords V
  have hMem (y : W) : y ∈ accepted ↔ valid (trapBlock y) := by
    simp only [accepted,cvqcPrivate7_nativeFourCSSWords,Finset.mem_filter,Finset.mem_univ,true_and,valid]
  have hTwirl := nativePacketResponse_originalPad_twirl step select msg K raw accepted (amplitudeDensity input)
  simp only [← cvqcPrivate7_resourceAmplitudeDensity_mulVec] at hTwirl
  have hLHS : (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity ((answerOperator step msg raw * K * nativePacketInputPad pad) *ᵥ input)
      else 0) =
      (Fintype.card (W × W) : ℂ)⁻¹ • (∑ pad : W × W,
      if select raw+pad.1 ∈ accepted then amplitudeDensity ((answerOperator step msg raw * K * nativePacketInputPad pad) *ᵥ input)
      else 0) := by simp only [hMem]
  refine hLHS.trans (hTwirl.trans ?_)
  apply Finset.sum_congr rfl
  intro q _
  let A := nativePacketResponsePauli step select msg K raw q
  let value (y : W) := amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) y q *ᵥ input)
  let e := cvqcPrivate7_nativeFourClearWordEquiv n
  change (∑ y ∈ accepted, value y) = _
  have hFilter : (∑ y ∈ accepted, value y) = ∑ y : W, if y ∈ accepted then value y else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
    rfl
  rw [hFilter,← Equiv.sum_comp e (fun y => if y ∈ accepted then value y else 0)]
  apply Finset.sum_congr rfl
  intro r _
  have hGuard : e r ∈ accepted ↔ valid r := by
    rw [hMem]
    simp only [e,cvqcPrivate7_nativeFourClearWordEquiv,Equiv.coe_fn_mk,trapBlock_trapJoin,valid]
  by_cases hr : valid r
  · rw [if_pos (hGuard.mpr hr),if_pos hr]
    have hCoeff : retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) (e r) q =
        retainedDecodedPauliBranch (fun _ => A) (trapJoin r) q := rfl
    change amplitudeDensity (retainedDecodedPauliBranch (nativePacketResponsePauli step select msg K raw) (e r) q *ᵥ input) = _
    rw [hCoeff]
    exact nativeFourDirectRow_framed V s hs bad children hClean aux p q A r hr
  · rw [if_neg ((not_congr hGuard).mpr hr),if_neg hr]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalResourceNode


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7600

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate8_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate8_Key (m : ℕ) := cvqcPrivate8_Word m × cvqcPrivate8_Word m
private abbrev cvqcPrivate8_Reports (n : ℕ) := Fin 3 → cvqcPrivate8_Word n
private abbrev cvqcPrivate8_Copies (n : ℕ) := Fin 4 → cvqcPrivate8_Word n

/-- An actual arbitrary native reply to a Four node, starting with
the original four independent pads. No prover workspace is assumed
to have the size of the honest resource register. -/
theorem nativeFourOriginalResponse_framed_twirl {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate8_Word (3*n)) (msg : Str)
    (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (cvqcPrivate8_Copies n × S) ℂ)
    (V : AddSubgroup (cvqcPrivate8_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate8_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ, children j = fun x => cssAmplitudes V s x * c)
    (aux : S → ℂ) (p : cvqcPrivate8_Key n) :
    let W := commonNodeTransport n S
    let K := G * Wᴴ
    let input (pad : cvqcPrivate8_Key (3*n)) := commonNodePhysicalSeed children aux ((commonNodeKeySplit n).symm (p,pad))
    let valid (r : cvqcPrivate8_Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (cvqcPrivate8_Key (3*n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate8_Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ input pad))
      else 0) =
    ∑ q : cvqcPrivate8_Key (3*n), ∑ r : cvqcPrivate8_Reports n, if valid r then
      amplitudeDensity (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg K raw q) *ᵥ
        rootPad p (fun x : cvqcPrivate8_Word n × S => framedNode V s (measuredPaulisOfReport q) bad children r x.1 * aux x.2))
      else 0 := by
  intro W K input valid
  let clear := preparedPaddedCSSNode children aux p
  let A := answerOperator step msg raw
  have hPrep (pad : cvqcPrivate8_Key (3*n)) : W *ᵥ input pad =
      measuredPauliFrameSign pad • (nativePacketInputPad pad *ᵥ clear) := by
    rw [commonNodeTransport_splitPad children aux p pad,nativePacketInputPad_mulVec]
    rfl
  have hState (pad : cvqcPrivate8_Key (3*n)) :
      amplitudeDensity (A *ᵥ (G *ᵥ input pad)) = amplitudeDensity ((A * K * nativePacketInputPad pad) *ᵥ clear) := by
    have hAdj := congrArg (Wᴴ *ᵥ ·) (hPrep pad)
    rw [Matrix.mulVec_mulVec, commonNodeTransport_isometry n S,Matrix.one_mulVec,Matrix.mulVec_smul] at hAdj
    have hRaw : A *ᵥ (G *ᵥ input pad) =
        measuredPauliFrameSign pad • ((A * K * nativePacketInputPad pad) *ᵥ clear) := by
      conv_lhs => rw [hAdj]
      rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
      simp only [K,Matrix.mulVec_mulVec]
      let P := nativePacketInputPad (C := cvqcPrivate8_Word n × S) pad
      have hMat : A * (G * (Wᴴ * P)) = A * (G * Wᴴ) * P :=
        (congrArg (A * ·) (Matrix.mul_assoc G Wᴴ P).symm).trans (Matrix.mul_assoc A (G * Wᴴ) P).symm
      exact congrArg (fun M => measuredPauliFrameSign pad • (M *ᵥ clear)) hMat
    rw [hRaw,measuredPauliFrameSign,amplitudeDensity_sign]
  have he := nativeFourDirectNode_framed_twirl step select msg raw K V s hs bad children hClean aux p
  refine Eq.trans ?_ he
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro pad _
  split
  · exact hState pad
  · rfl

private def cvqcPrivate8_commonFourResourceSplit (n : ℕ) : cvqcPrivate8_Copies n ≃ cvqcPrivate8_Word (3*n) × cvqcPrivate8_Word n where
  toFun x := (trapJoin (Fin.tail x),x 0)
  invFun a := Fin.cons a.2 (trapBlock a.1)
  left_inv x := by
    have h : trapBlock (trapJoin (Fin.tail x)) = Fin.tail x := funext (trapBlock_trapJoin (Fin.tail x))
    change Fin.cons (x 0) (trapBlock (trapJoin (Fin.tail x))) = x
    rw [h,Fin.cons_self_tail]
  right_inv a := by
    apply Prod.ext
    · change trapJoin (trapBlock a.1) = a.1
      funext i
      change a.1 (finProdFinEquiv (finProdFinEquiv.symm i)) = a.1 i
      rw [Equiv.apply_symm_apply]
    · rfl

/-- The analytic common-frame transport is unitary on the four original
live words and leaves the entire rest of the prover reference intact. -/
theorem commonNodeTransport_nativeReference (n : ℕ) {S : Type*} [Fintype S] [DecidableEq S]
    (Ω : Matrix S S ℂ) :
    nativePreparedPacketReference (commonNodeTransport n S) (liveReference (cvqcPrivate8_Word n) Ω) =
      liveReference (cvqcPrivate8_Copies n) Ω := by
  let W := commonNodeTransport n S
  let e := cvqcPrivate8_commonFourResourceSplit n
  have hBasis : liveBasisSplit (S := S) e = commonNodeCoordinates n S := by
    ext ⟨y,u,a⟩ <;> rfl
  have hW : W = liveTransport (S := S) e (commonNodeBank n) := by
    unfold liveTransport W commonNodeTransport
    rw [hBasis]
    exact (PEquiv.toMatrix_toPEquiv_mul (commonNodeCoordinates n S) _).symm
  have hRef : W * liveReference (cvqcPrivate8_Copies n) Ω * Wᴴ = extendMeasuredReference (3*n) (liveReference (cvqcPrivate8_Word n) Ω) := by
    rw [hW]
    exact liveTransport_reference e (commonNodeBank n) (mul_eq_one_comm.mp (commonNodeBank_isometry n)) Ω
  have hIso : Wᴴ * W = 1 := commonNodeTransport_isometry n S
  change Wᴴ * extendMeasuredReference (3*n) (liveReference (cvqcPrivate8_Word n) Ω) * W = _
  rw [← hRef]
  calc
    _ = (Wᴴ * W) * liveReference (cvqcPrivate8_Copies n) Ω * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hIso,Matrix.one_mul,Matrix.mul_one]

/-- For the original independent Four input pads, the complete exact
raw and Pauli response family spends precisely its incoming reference,
even after the survivor byproduct has been absorbed. -/
theorem nativeFourOriginalResponse_reference {n ambient : ℕ} {S : Type*}
    [Fintype S] [DecidableEq S] (step : RoundStep ambient)
    (select : Qubits step.outW.length → cvqcPrivate8_Word (3*n)) (msg : Str) (bad : Fin 4 → Bool)
    (G : Matrix (Qubits ambient) (cvqcPrivate8_Copies n × S) ℂ) (Ω : Matrix S S ℂ) :
    let W := commonNodeTransport n S
    (∑ raw : Qubits step.outW.length, ∑ q : cvqcPrivate8_Key (3*n),
      refMass (liveReference (cvqcPrivate8_Word n) Ω)
        (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg (G * Wᴴ) raw q))) =
      refMass (liveReference (cvqcPrivate8_Copies n) Ω) G := by
  intro W
  rw [nativeFourDirectNode_reference]
  have h := commonNodeTransport_nativeReference n Ω
  change Wᴴ * extendMeasuredReference (3*n) (liveReference (cvqcPrivate8_Word n) Ω) * W =
    liveReference (cvqcPrivate8_Copies n) Ω at h
  unfold refMass
  rw [← h]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalMixedResource


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate9_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate9_Key (m : ℕ) := cvqcPrivate9_Word m × cvqcPrivate9_Word m
private abbrev cvqcPrivate9_Reports (n : ℕ) := Fin 3 → cvqcPrivate9_Word n
private abbrev cvqcPrivate9_Copies (n : ℕ) := Fin 4 → cvqcPrivate9_Word n

/-- The public physical frame change on the four exact original
children. The entire reference register passes through unchanged. -/
noncomputable def nativeFourMixedInputRotate {n : ℕ} (pattern : Fin n → Bool)
    (S : Type*) [DecidableEq S] : Matrix (cvqcPrivate9_Copies n × S) (cvqcPrivate9_Copies n × S) ℂ :=
  measurementBank (fun _ => basisRotate (publicFrameSplit pattern)) ⊗ₖ (1 : Matrix S S ℂ)

theorem nativeFourMixedInputRotate_sq {n : ℕ} (pattern : Fin n → Bool) (S : Type*) [Fintype S] [DecidableEq S] :
    nativeFourMixedInputRotate pattern S * nativeFourMixedInputRotate pattern S = 1 := by
  unfold nativeFourMixedInputRotate
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,measurementBank_mul]
  simp only [basisRotate_sq,measurementBank_id,Matrix.one_kronecker_one]

private theorem cvqcPrivate9_nativeFourMixedInputRotate_apply {n : ℕ} (pattern : Fin n → Bool)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : cvqcPrivate9_Copies n × S → ℂ) (x : cvqcPrivate9_Copies n) (s : S) :
    (nativeFourMixedInputRotate pattern S *ᵥ ρ) (x,s) =
      mixedFourWalsh (publicFrameSplit pattern) (fun y => ρ (y,s)) x := by
  let M := measurementBank (fun _ => basisRotate (publicFrameSplit pattern))
  change (∑ y : cvqcPrivate9_Copies n × S, M x y.1 * (1 : Matrix S S ℂ) s y.2 * ρ y) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Fintype.sum_ite_eq]
  exact congrFun (measurementBank_basisRotate (publicFrameSplit pattern) (fun y => ρ (y,s))) x

private theorem cvqcPrivate9_nativeFourDyad_unit {A : Type*} (c : ℂ) (hc : ‖c‖ = 1) (ψ : A → ℂ) :
    amplitudeDensity (c • ψ) = amplitudeDensity ψ := by
  have hNorm : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  ext i j
  simp only [amplitudeDensity,Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  calc
    _ = (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = _ := by rw [hNorm,one_mul]

/-- Applying the public common frame preserves the original pads with
their actual mixed-basis measured bits and one unit phase. The native
raw response operator can therefore use either input chart. -/
theorem nativeFourMixedInputRotate_padded {n : ℕ} (pattern : Fin n → Bool) {S : Type*} [Fintype S] [DecidableEq S]
    (children : Fin 4 → cvqcPrivate9_Word n → ℂ) (aux : S → ℂ) (k : Fin 4 → cvqcPrivate9_Key n) :
    let R := nativeFourMixedInputRotate pattern S
    let p := distillationMixedKeySplit pattern k
    let rotated := fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)
    let kCommon := (commonNodeKeySplit n).symm (measurementPadEquiv pattern p.1,p.2)
    let phase := ∏ j : Fin 4, framePadSign pattern (k j)
    R *ᵥ commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2)) =
      phase • commonNodePhysicalSeed rotated aux kCommon := by
  intro R p rotated kCommon phase
  let keys := fun j => measurementPadEquiv pattern (k j)
  have hKey : kCommon = ((fun j => (keys j).1),(fun j => (keys j).2)) :=
    (congrArg (commonNodeKeySplit n).symm (nativeFourOriginalMixedKey_split pattern k)).symm.trans
      ((commonNodeKeySplit n).symm_apply_apply _)
  rw [hKey]
  funext ⟨x,a⟩
  rw [cvqcPrivate9_nativeFourMixedInputRotate_apply]
  let label := fun y : cvqcPrivate9_Copies n => ∏ j, children j (y j)
  let masked := pauliCopies (fun j => (k j).1) (fun j => (k j).2) label
  have hScale : mixedFourWalsh (publicFrameSplit pattern) (fun y => masked y * aux a) x =
      mixedFourWalsh (publicFrameSplit pattern) masked x * aux a := by
    have h := congrFun (Matrix.mulVec_smul (measurementBank fun _ : Fin 4 => basisRotate (publicFrameSplit pattern))
      (aux a) masked) x
    rw [measurementBank_basisRotate] at h
    simp only [measurementBank_basisRotate,Pi.smul_apply,smul_eq_mul] at h
    change mixedFourWalsh (publicFrameSplit pattern) (fun y => aux a * masked y) x =
      aux a * mixedFourWalsh (publicFrameSplit pattern) masked x at h
    simpa only [mul_comm] using h
  change mixedFourWalsh (publicFrameSplit pattern) (fun y => masked y * aux a) x = _
  rw [hScale]
  have h := congrFun (mixedFourWalsh_wordPad pattern (fun j => (k j).1) (fun j => (k j).2) label) x
  change mixedFourWalsh (publicFrameSplit pattern) masked x =
    phase * pauliCopies (fun j => (publicFrameMaskSwap pattern (k j).1 (k j).2).1)
      (fun j => (publicFrameMaskSwap pattern (k j).1 (k j).2).2)
      (mixedFourWalsh (publicFrameSplit pattern) label) x at h
  simp_rw [publicFrameMaskSwap_eq_measurementPadEquiv] at h
  have hProduct : mixedFourWalsh (publicFrameSplit pattern) label = fun y => ∏ j, rotated j (y j) := by
    funext y
    exact mixedFourWalsh_product _ children y
  rw [hProduct] at h
  rw [h]
  change (phase * pauliCopies (fun j => (keys j).1) (fun j => (keys j).2) (fun y => ∏ j, rotated j (y j)) x) * aux a = _
  simp only [commonNodePhysicalSeed,Pi.smul_apply,smul_eq_mul, mul_assoc,keys]

/-- The exact actual native Four response with original mixed physical
keys reduces to the common CSS plaintext branch and a single physical
rectangular coefficient on the same measured raw reply. -/
theorem nativeFourOriginalMixedResponse_framed_twirl {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate9_Word (3*n))
    (msg : Str) (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (cvqcPrivate9_Copies n × S) ℂ)
    (V : AddSubgroup (cvqcPrivate9_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate9_Word n → ℂ) (aux : S → ℂ) (p : cvqcPrivate9_Key n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c) :
    let R := nativeFourMixedInputRotate pattern S
    let K := G * R * (commonNodeTransport n S)ᴴ
    let rotated := fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)
    let livePad := measurementPadEquiv pattern p
    let seed (pad : cvqcPrivate9_Key (3*n)) :=
      let k := (distillationMixedKeySplit pattern).symm (p,pad)
      commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2))
    let valid (r : cvqcPrivate9_Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (cvqcPrivate9_Key (3*n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate9_Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ seed pad))
      else 0) =
    ∑ q : cvqcPrivate9_Key (3*n), ∑ r : cvqcPrivate9_Reports n, if valid r then
      amplitudeDensity (nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg K raw q) *ᵥ
        rootPad livePad (fun x : cvqcPrivate9_Word n × S => framedNode V s (measuredPaulisOfReport q) bad rotated r x.1 * aux x.2))
      else 0 := by
  intro R K rotated livePad seed valid
  let A := answerOperator step msg raw
  let clear (pad : cvqcPrivate9_Key (3*n)) := commonNodePhysicalSeed rotated aux ((commonNodeKeySplit n).symm (livePad,pad))
  have hRow (pad : cvqcPrivate9_Key (3*n)) :
      amplitudeDensity (A *ᵥ (G *ᵥ seed pad)) = amplitudeDensity (A *ᵥ ((G * R) *ᵥ clear pad)) := by
    let k := (distillationMixedKeySplit pattern).symm (p,pad)
    let phase := ∏ j : Fin 4, framePadSign pattern (k j)
    have hNorm : ‖phase‖ = 1 := by simp only [phase,norm_prod,framePadSign_norm,Finset.prod_const_one]
    have hK : distillationMixedKeySplit pattern k = (p,pad) := (distillationMixedKeySplit pattern).apply_symm_apply (p,pad)
    have h := nativeFourMixedInputRotate_padded pattern children aux k
    dsimp only at h
    rw [hK] at h
    have hR : R *ᵥ seed pad = phase • clear pad := h
    have hInv := congrArg (R *ᵥ ·) hR
    rw [Matrix.mulVec_mulVec,nativeFourMixedInputRotate_sq pattern S,Matrix.one_mulVec,Matrix.mulVec_smul] at hInv
    have hΨ : A *ᵥ (G *ᵥ seed pad) = phase • (A *ᵥ ((G * R) *ᵥ clear pad)) := by
      conv_lhs => rw [hInv]
      rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
      simp only [Matrix.mulVec_mulVec]
    rw [hΨ,cvqcPrivate9_nativeFourDyad_unit phase hNorm]
  refine Eq.trans ?_ (nativeFourOriginalResponse_framed_twirl step select msg raw (G * R) V s hs bad rotated hClean aux livePad)
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro pad _
  split
  · exact hRow pad
  · rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalMixedOutput


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate10_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate10_Key (m : ℕ) := cvqcPrivate10_Word m × cvqcPrivate10_Word m
private abbrev cvqcPrivate10_Reports (n : ℕ) := Fin 3 → cvqcPrivate10_Word n
private abbrev cvqcPrivate10_Copies (n : ℕ) := Fin 4 → cvqcPrivate10_Word n

private theorem cvqcPrivate10_nativeFourBasisRotate_adjoint {w a b : ℕ} (e : cvqcPrivate10_Word w ≃+ cvqcPrivate10_Word a × cvqcPrivate10_Word b) :
    (basisRotate e)ᴴ = basisRotate e := by
  rw [basisRotate,Matrix.conjTranspose_submatrix,Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one,wordHadamard_adjoint]

private theorem cvqcPrivate10_nativeFourBasisRotate_unitary {w a b : ℕ} (e : cvqcPrivate10_Word w ≃+ cvqcPrivate10_Word a × cvqcPrivate10_Word b) :
    basisRotate e * (basisRotate e)ᴴ = 1 := by
  rw [cvqcPrivate10_nativeFourBasisRotate_adjoint,basisRotate_sq]

/-- The survivor is returned to its original physical frame on the same wire. -/
noncomputable def nativeFourOutputRotate {n : ℕ} (pattern : Fin n → Bool)
    (S : Type*) [DecidableEq S] : Matrix (cvqcPrivate10_Word n × S) (cvqcPrivate10_Word n × S) ℂ :=
  basisRotate (publicFrameSplit pattern) ⊗ₖ (1 : Matrix S S ℂ)

private theorem cvqcPrivate10_nativeFourOutputRotate_apply {n : ℕ} (pattern : Fin n → Bool)
    {S : Type*} [Fintype S] [DecidableEq S] (ρ : cvqcPrivate10_Word n × S → ℂ) (x : cvqcPrivate10_Word n) (a : S) :
    (nativeFourOutputRotate pattern S *ᵥ ρ) (x,a) =
      mixedSingleWalsh (publicFrameSplit pattern) (fun y => ρ (y,a)) x := by
  let M := basisRotate (publicFrameSplit pattern)
  change (∑ y : cvqcPrivate10_Word n × S, M x y.1 * (1 : Matrix S S ℂ) a y.2 * ρ y) = _
  rw [Fintype.sum_prod_type]
  simp only [Matrix.one_apply,mul_ite,mul_one,mul_zero,ite_mul,zero_mul,Fintype.sum_ite_eq]
  exact productSplit_word (publicFrameSplit pattern) (fun y => ρ (y,a)) x

private theorem cvqcPrivate10_nativeFourOutputRotate_pad {n : ℕ} (pattern : Fin n → Bool)
    {S : Type*} [Fintype S] [DecidableEq S] (p : cvqcPrivate10_Key n) (ψ : cvqcPrivate10_Word n → ℂ) (aux : S → ℂ) :
    nativeFourOutputRotate pattern S *ᵥ rootPad p
      (fun x : cvqcPrivate10_Word n × S => mixedSingleWalsh (publicFrameSplit pattern) ψ x.1 * aux x.2) =
    framePadSign pattern p • rootPad (measurementPadEquiv pattern p)
      (fun x : cvqcPrivate10_Word n × S => ψ x.1 * aux x.2) := by
  funext ⟨x,a⟩
  rw [cvqcPrivate10_nativeFourOutputRotate_apply]
  let rotated := mixedSingleWalsh (publicFrameSplit pattern) ψ
  have h : (fun y => rootPad p (fun t : cvqcPrivate10_Word n × S => rotated t.1 * aux t.2) (y,a)) =
      aux a • (wordPadMatrix p *ᵥ rotated) := by
    funext y
    simp only [rootPad,wordPadMatrix_apply,Pi.smul_apply,smul_eq_mul]
    ring
  change mixedSingleWalsh (publicFrameSplit pattern)
    (fun y => rootPad p (fun t : cvqcPrivate10_Word n × S => rotated t.1 * aux t.2) (y,a)) x = _
  rw [h,mixedSingleWalsh_smul,mixedSingleWalsh_wordPad,publicFrameMaskSwap_eq_measurementPadEquiv,
    mixedSingleWalsh_involutive]
  simp only [Pi.smul_apply,smul_eq_mul,wordPadMatrix_apply,rootPad]
  ring

/-- The clear physical survivor of one original mixed-basis Four node. -/
noncomputable def nativeFourMixedClearBody {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) (bad : Fin 4 → Bool) (children : Fin 4 → cvqcPrivate10_Word n → ℂ)
    (q : cvqcPrivate10_Key (3*n)) (r : cvqcPrivate10_Reports n) : cvqcPrivate10_Word n → ℂ :=
  mixedSingleWalsh (publicFrameSplit pattern)
    (framedNode V s (measuredPaulisOfReport q) bad
      (fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)) r)

/-- The accepted plaintext refinements contract the joint child mass. -/
theorem nativeFourMixedClearBody_weight_le {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool) (children : Fin 4 → cvqcPrivate10_Word n → ℂ)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c)
    (q : cvqcPrivate10_Key (3*n)) :
    (∑ r : cvqcPrivate10_Reports n, vectorWeight (nativeFourMixedClearBody pattern V s bad children q r)) ≤
      ∏ j : Fin 4, vectorWeight (children j) := by
  simp only [nativeFourMixedClearBody,mixedSingleWalsh_weight]
  simpa only [mixedSingleWalsh_weight] using framedNode_weight_le V s hs (measuredPaulisOfReport q) bad _ hClean

/-- The corrected clear survivor has its prescribed physical direction
whenever the support recursion marks the parent as clean. -/
theorem nativeFourMixedClearBody_clean {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) (bad : Fin 4 → Bool) (children : Fin 4 → cvqcPrivate10_Word n → ℂ)
    (hBad : parentBad bad = false) (q : cvqcPrivate10_Key (3*n)) (r : cvqcPrivate10_Reports n) :
    ∃ c : ℂ, nativeFourMixedClearBody pattern V s bad children q r =
      fun x => mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s) x * c := by
  let c := acceptedNodeScalar V s (measuredPaulisOfReport q) bad
    (fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)) r
  refine ⟨c,?_⟩
  have h : (fun x => cssAmplitudes V s x * c) = c • cssAmplitudes V s := by
    funext x
    exact mul_comm _ _
  simp only [nativeFourMixedClearBody,framedNode,hBad,Bool.false_eq_true,↓reduceIte]
  rw [h,mixedSingleWalsh_smul]
  funext x
  exact mul_comm _ _

/-- The arbitrary native response coefficient after absorbing the byproduct
and returning the live output to the literal original physical frame. -/
noncomputable def nativeFourMixedResidual {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate10_Word (3*n))
    (msg : Str) (G : Matrix (Qubits ambient) (cvqcPrivate10_Copies n × S) ℂ) (bad : Fin 4 → Bool)
    (raw : Qubits step.outW.length) (q : cvqcPrivate10_Key (3*n)) : Matrix (Qubits ambient) (cvqcPrivate10_Word n × S) ℂ :=
  nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg
    (G * nativeFourMixedInputRotate pattern S * (commonNodeTransport n S)ᴴ) raw q) *
    nativeFourOutputRotate pattern S

/-- Exact accepted original Four Kraus expansion with the original live
survivor key and raw reply. The public frame correction resides in the
rectangular native residual on the unchanged prover workspace. -/
theorem nativeFourOriginalMixedResponse_physical_twirl {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate10_Word (3*n))
    (msg : Str) (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (cvqcPrivate10_Copies n × S) ℂ)
    (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate10_Word n → ℂ) (aux : S → ℂ) (p : cvqcPrivate10_Key n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c) :
    let seed (pad : cvqcPrivate10_Key (3*n)) :=
      let k := (distillationMixedKeySplit pattern).symm (p,pad)
      commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2))
    let valid (r : cvqcPrivate10_Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (cvqcPrivate10_Key (3*n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate10_Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ seed pad))
      else 0) =
    ∑ q : cvqcPrivate10_Key (3*n), ∑ r : cvqcPrivate10_Reports n, if valid r then
      amplitudeDensity (nativeFourMixedResidual pattern step select msg G bad raw q *ᵥ
        rootPad p (fun x : cvqcPrivate10_Word n × S => nativeFourMixedClearBody pattern V s bad children q r x.1 * aux x.2))
      else 0 := by
  intro seed valid
  refine (nativeFourOriginalMixedResponse_framed_twirl pattern step select msg raw G V s hs bad children aux p
    hClean).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  split
  · let ψ := framedNode V s (measuredPaulisOfReport q) bad
      (fun j => mixedSingleWalsh (publicFrameSplit pattern) (children j)) r
    let N := nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg
      (G * nativeFourMixedInputRotate pattern S * (commonNodeTransport n S)ᴴ) raw q)
    let old := rootPad (measurementPadEquiv pattern p) (fun x : cvqcPrivate10_Word n × S => ψ x.1 * aux x.2)
    let physical := rootPad p (fun x : cvqcPrivate10_Word n × S => mixedSingleWalsh (publicFrameSplit pattern) ψ x.1 * aux x.2)
    change amplitudeDensity (N *ᵥ old) = amplitudeDensity ((N * nativeFourOutputRotate pattern S) *ᵥ physical)
    rw [← Matrix.mulVec_mulVec,cvqcPrivate10_nativeFourOutputRotate_pad pattern p ψ aux,Matrix.mulVec_smul,
      framePadSign,amplitudeDensity_sign]
  · rfl

/-- All original raw and Pauli suffixes preserve the incoming outer reference
mass after the final survivor is returned to its original physical frame. -/
theorem nativeFourOriginalMixedResponse_reference {n ambient : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (pattern : Fin n → Bool) (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate10_Word (3*n))
    (msg : Str) (G : Matrix (Qubits ambient) (cvqcPrivate10_Copies n × S) ℂ) (bad : Fin 4 → Bool) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : cvqcPrivate10_Key (3*n),
      refMass (liveReference (cvqcPrivate10_Word n) Ω) (nativeFourMixedResidual pattern step select msg G bad raw q)) =
      refMass (liveReference (cvqcPrivate10_Copies n) Ω) G := by
  let U := basisRotate (publicFrameSplit pattern)
  let B := measurementBank (fun _ : Fin 4 => U)
  let R := nativeFourMixedInputRotate pattern S
  let W := commonNodeTransport n S
  have hU : U * Uᴴ = 1 := cvqcPrivate10_nativeFourBasisRotate_unitary (publicFrameSplit pattern)
  have hB : B * Bᴴ = 1 := by
    change measurementBank (fun _ : Fin 4 => U) * (measurementBank (fun _ : Fin 4 => U))ᴴ = 1
    rw [measurementBank_adjoint,measurementBank_mul]
    have hOne : (fun _ : Fin 4 => U * Uᴴ) = fun _ : Fin 4 => (1 : Matrix (cvqcPrivate10_Word n) (cvqcPrivate10_Word n) ℂ) := by
      funext j
      exact hU
    rw [hOne,measurementBank_id]
  have hIn : refMass (liveReference (cvqcPrivate10_Copies n) Ω) (G * R) = refMass (liveReference (cvqcPrivate10_Copies n) Ω) G :=
    corrected_reference_mass Ω G B hB
  let K (raw : Qubits step.outW.length) (q : cvqcPrivate10_Key (3*n)) :=
    nativeFourDirectResidual bad q (nativePacketResponsePauli step select msg (G * R * Wᴴ) raw q)
  have hOut (raw : Qubits step.outW.length) (q : cvqcPrivate10_Key (3*n)) :
      refMass (liveReference (cvqcPrivate10_Word n) Ω) (nativeFourMixedResidual pattern step select msg G bad raw q) =
        refMass (liveReference (cvqcPrivate10_Word n) Ω) (K raw q) :=
    corrected_reference_mass Ω (K raw q) U hU
  simp only [hOut]
  exact (nativeFourOriginalResponse_reference step select msg bad (G * R) Ω).trans hIn

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourOriginalLiveReference


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate11_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate11_Key (m : ℕ) := cvqcPrivate11_Word m × cvqcPrivate11_Word m
private abbrev cvqcPrivate11_Copies (n : ℕ) := Fin 4 → cvqcPrivate11_Word n

/-- Factor the public live word chart into the ordered children and every
untouched word. The latter can include still-unpurified resources. -/
noncomputable def fourOriginalBeforeWords {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (n : ℕ) :
    (FourOriginalLiveLeaf before → cvqcPrivate11_Word n) ≃ (cvqcPrivate11_Copies n × (FourOriginalUntouched before node → cvqcPrivate11_Word n)) :=
  (Equiv.arrowCongr (fourOriginalBeforeSplit hOrder) (Equiv.refl (cvqcPrivate11_Word n))).trans
    (Equiv.sumArrowEquivProdArrow (Fin 4) (FourOriginalUntouched before node) (cvqcPrivate11_Word n))

/-- Factor the next public live chart into the survivor on the original
first child wire and the same untouched words. -/
noncomputable def fourOriginalAfterWords {depth : ℕ} {before after : List (FourTreeNode depth)}
    {node : FourTreeNode depth} (hOrder : fourTreeNodeOrder depth = before ++ node::after) (n : ℕ) :
    (FourOriginalLiveLeaf (before ++ [node]) → cvqcPrivate11_Word n) ≃
      (cvqcPrivate11_Word n × (FourOriginalUntouched before node → cvqcPrivate11_Word n)) :=
  (Equiv.arrowCongr (fourOriginalAfterSplit hOrder).symm (Equiv.refl (cvqcPrivate11_Word n))).trans
    ((Equiv.sumArrowEquivProdArrow Unit (FourOriginalUntouched before node) (cvqcPrivate11_Word n)).trans
      ((Equiv.funUnique Unit (cvqcPrivate11_Word n)).prodCongr (Equiv.refl _)))

/-- Extend the chosen word basis split by an arbitrary quantum reference. -/
def nativeFourLiveCoordinates {L A B S : Type*} (e : L ≃ A × B) : (L × S) ≃ A × (B × S) :=
  (e.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc A B S)

private theorem cvqcPrivate11_liveReference_regrouped {L A B S : Type*}
    [Fintype L] [Fintype A] [Fintype B] [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (e : L ≃ A × B) (Ω : Matrix S S ℂ) :
    (liveReference A (liveReference B Ω)).submatrix (nativeFourLiveCoordinates e) (nativeFourLiveCoordinates e) =
      liveReference L Ω := by
  ext ⟨x,s⟩ ⟨y,t⟩
  have hCard : (Fintype.card L : ℂ) = (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
    rw [Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
  have hEq : (e x).1 = (e y).1 ∧ (e x).2 = (e y).2 ↔ x = y := by
    rw [← Prod.ext_iff,e.injective.eq_iff]
  change (liveReference A (liveReference B Ω)) ((e x).1,(e x).2,s) ((e y).1,(e y).2,t) = _
  simp only [liveReference,Matrix.kroneckerMap_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,
    hCard,mul_inv_rev]
  by_cases ha : (e x).1 = (e y).1 <;> by_cases hb : (e x).2 = (e y).2 <;> simp [ha,hb,← hEq]
  ring

theorem liveReference_reindex {L A B S O : Type*}
    [Fintype L] [Fintype A] [Fintype B] [Fintype S] [Fintype O]
    [DecidableEq L] [DecidableEq A] [DecidableEq B]
    (e : L ≃ A × B) (Ω : Matrix S S ℂ) (G : Matrix O (L × S) ℂ) :
    refMass (liveReference A (liveReference B Ω)) (G.submatrix id (nativeFourLiveCoordinates e).symm) =
      refMass (liveReference L Ω) G := by
  rw [refMass_reindex_columns]
  exact congrArg (refMass · G) (cvqcPrivate11_liveReference_regrouped e Ω)

/-- Keep the same native prover workspace and adapt only the original
analytical live columns. The raw response is never reindexed. -/
noncomputable def nativeFourLiveResponse {n ambient : ℕ} {L₀ L₁ B S : Type*}
    [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (before : L₀ ≃ cvqcPrivate11_Copies n × B) (after : L₁ ≃ cvqcPrivate11_Word n × B) (pattern : Fin n → Bool)
    (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate11_Word (3*n)) (msg : Str)
    (G : Matrix (Qubits ambient) (L₀ × S) ℂ) (bad : Fin 4 → Bool)
    (raw : Qubits step.outW.length) (q : cvqcPrivate11_Key (3*n)) : Matrix (Qubits ambient) (L₁ × S) ℂ :=
  (nativeFourMixedResidual pattern step select msg (G.submatrix id (nativeFourLiveCoordinates before).symm) bad raw q).submatrix
    id (nativeFourLiveCoordinates after)

/-- The original live-word cuts preserve the same joint reference mass
through an arbitrary native prover response. -/
theorem nativeFourLiveResponse_reference {n ambient : ℕ} {L₀ L₁ B S : Type*}
    [Fintype L₀] [Fintype L₁] [Fintype B] [Fintype S]
    [DecidableEq L₀] [DecidableEq L₁] [DecidableEq B] [DecidableEq S]
    (before : L₀ ≃ cvqcPrivate11_Copies n × B) (after : L₁ ≃ cvqcPrivate11_Word n × B) (pattern : Fin n → Bool)
    (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate11_Word (3*n)) (msg : Str)
    (G : Matrix (Qubits ambient) (L₀ × S) ℂ) (bad : Fin 4 → Bool) (Ω : Matrix S S ℂ) :
    (∑ raw : Qubits step.outW.length, ∑ q : cvqcPrivate11_Key (3*n),
      refMass (liveReference L₁ Ω) (nativeFourLiveResponse before after pattern step select msg G bad raw q)) =
      refMass (liveReference L₀ Ω) G := by
  let A := G.submatrix id (nativeFourLiveCoordinates before).symm
  have hOut (raw : Qubits step.outW.length) (q : cvqcPrivate11_Key (3*n)) :
      refMass (liveReference L₁ Ω) (nativeFourLiveResponse before after pattern step select msg G bad raw q) =
        refMass (liveReference (cvqcPrivate11_Word n) (liveReference B Ω)) (nativeFourMixedResidual pattern step select msg A bad raw q) := by
    let N := nativeFourMixedResidual pattern step select msg A bad raw q
    have h := liveReference_reindex after Ω (N.submatrix id (nativeFourLiveCoordinates after))
    have hK : (N.submatrix id (nativeFourLiveCoordinates after)).submatrix id (nativeFourLiveCoordinates after).symm = N := by
      ext i j
      simp only [Matrix.submatrix_apply,id_eq,Equiv.apply_symm_apply]
    rw [hK] at h
    exact h.symm
  simp only [hOut]
  exact (nativeFourOriginalMixedResponse_reference pattern step select msg A bad (liveReference B Ω)).trans
    (liveReference_reindex before Ω G)

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourLiveKraus


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate12_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate12_Key (m : ℕ) := cvqcPrivate12_Word m × cvqcPrivate12_Word m
private abbrev cvqcPrivate12_Reports (n : ℕ) := Fin 3 → cvqcPrivate12_Word n
private abbrev cvqcPrivate12_Copies (n : ℕ) := Fin 4 → cvqcPrivate12_Word n

/-- Actual accepted Four Kraus law on the original before and after live
coordinates. Untouched live words and the arbitrary memory stay paired
with the literal observed response in the same physical prover basis. -/
theorem nativeFourLiveResponse_physical_twirl {n ambient : ℕ} {L₀ L₁ B S : Type*}
    [Fintype L₀] [Fintype L₁] [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
    (before : L₀ ≃ cvqcPrivate12_Copies n × B) (after : L₁ ≃ cvqcPrivate12_Word n × B) (pattern : Fin n → Bool)
    (step : RoundStep ambient) (select : Qubits step.outW.length → cvqcPrivate12_Word (3*n))
    (msg : Str) (raw : Qubits step.outW.length) (G : Matrix (Qubits ambient) (L₀ × S) ℂ)
    (V : AddSubgroup (cvqcPrivate12_Word n)) (s : ℂ) (hs : s ≠ 0) (bad : Fin 4 → Bool)
    (children : Fin 4 → cvqcPrivate12_Word n → ℂ) (aux : B × S → ℂ) (p : cvqcPrivate12_Key n)
    (hClean : ∀ j, bad j = false → ∃ c : ℂ,
      mixedSingleWalsh (publicFrameSplit pattern) (children j) = fun x => cssAmplitudes V s x * c) :
    let seed (pad : cvqcPrivate12_Key (3*n)) :=
      let k := (distillationMixedKeySplit pattern).symm (p,pad)
      commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2)) ∘ nativeFourLiveCoordinates before
    let valid (r : cvqcPrivate12_Reports n) := r 0 ∈ V ∧ r 1 ∈ cssPhaseStabilizers V ∧ r 2 ∈ V
    (Fintype.card (cvqcPrivate12_Key (3*n)) : ℂ)⁻¹ • (∑ pad : cvqcPrivate12_Key (3*n),
      if valid (trapBlock (select raw+pad.1)) then amplitudeDensity (answerOperator step msg raw *ᵥ (G *ᵥ seed pad))
      else 0) =
    ∑ q : cvqcPrivate12_Key (3*n), ∑ r : cvqcPrivate12_Reports n, if valid r then
      amplitudeDensity (nativeFourLiveResponse before after pattern step select msg G bad raw q *ᵥ
        (rootPad p (fun x : cvqcPrivate12_Word n × (B × S) => nativeFourMixedClearBody pattern V s bad children q r x.1 * aux x.2) ∘
          nativeFourLiveCoordinates after))
      else 0 := by
  intro seed valid
  let E := nativeFourLiveCoordinates (S := S) before
  let A := nativeFourLiveCoordinates (S := S) after
  let K := G.submatrix id E.symm
  let input (pad : cvqcPrivate12_Key (3*n)) :=
    let k := (distillationMixedKeySplit pattern).symm (p,pad)
    commonNodePhysicalSeed children aux ((fun j => (k j).1),(fun j => (k j).2))
  have hIn (pad : cvqcPrivate12_Key (3*n)) : G *ᵥ seed pad = K *ᵥ input pad :=
    (Matrix.submatrix_mulVec_equiv G (input pad) id E.symm).symm
  simp only [hIn]
  refine (nativeFourOriginalMixedResponse_physical_twirl pattern step select msg raw K V s hs bad children aux p
    hClean).trans ?_
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro r _
  split
  · let N := nativeFourMixedResidual pattern step select msg K bad raw q
    let χ := rootPad p (fun x : cvqcPrivate12_Word n × (B × S) => nativeFourMixedClearBody pattern V s bad children q r x.1 * aux x.2)
    change amplitudeDensity (N *ᵥ χ) = amplitudeDensity (N.submatrix id A *ᵥ (χ ∘ A))
    apply congrArg amplitudeDensity
    rw [Matrix.submatrix_mulVec_equiv,Function.comp_assoc,Equiv.self_comp_symm,Function.comp_id,Function.comp_id]
  · rfl

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourLiveSchedule


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

private abbrev cvqcPrivate13_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate13_Key (m : ℕ) := cvqcPrivate13_Word m × cvqcPrivate13_Word m
private abbrev cvqcPrivate13_Copies (n : ℕ) := Fin 4 → cvqcPrivate13_Word n

/-- The physical Four chronology carries one residual operator on the
current live words. Jobs may use different word widths. The entire
native prover reply is part of the history; the Pauli label is private. -/
noncomputable def nativeFourLiveHistoryOperator {ambient rounds : ℕ} {L B : ℕ → Type*} {S : Type*}
    [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)] [Fintype S] [DecidableEq S]
    (n : ℕ → ℕ) (step : ℕ → RoundStep ambient)
    (before : ∀ k, k < rounds → L k ≃ cvqcPrivate13_Copies (n k) × B k)
    (after : ∀ k, k < rounds → L (k+1) ≃ cvqcPrivate13_Word (n k) × B k)
    (pattern : ∀ k, Fin (n k) → Bool) (bad : ℕ → Transcript → Fin 4 → Bool)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate13_Word (3*n k))
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (L 0 × S) ℂ) :
    (k : ℕ) → k ≤ rounds → NativePacketPauliHistory (fun j => 3*n j) step k →
      Matrix (Qubits ambient) (L k × S) ℂ
  | 0,_,_ => G
  | k+1,hk,(old,raw,q) =>
    let h := Nat.lt_of_succ_le hk
    let tr := nativePacketPauliTranscript (fun j => 3*n j) step next initial k old
    let prior := nativeFourLiveHistoryOperator n step before after pattern bad select next initial G k
      (Nat.le_of_lt h) old
    nativeFourLiveResponse (before k h) (after k h) (pattern k) (step k) (select k tr) (next tr)
      prior (bad k tr) raw q

/-- Simultaneous budget for every original Four prefix, with one
unchanged reference and no workspace-size constraint on the prover. -/
theorem nativeFourLiveHistory_reference {ambient rounds : ℕ} {L B : ℕ → Type*} {S : Type*}
    [∀ k, Fintype (L k)] [∀ k, DecidableEq (L k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    [Fintype S] [DecidableEq S]
    (n : ℕ → ℕ) (step : ℕ → RoundStep ambient)
    (before : ∀ k, k < rounds → L k ≃ cvqcPrivate13_Copies (n k) × B k)
    (after : ∀ k, k < rounds → L (k+1) ≃ cvqcPrivate13_Word (n k) × B k)
    (pattern : ∀ k, Fin (n k) → Bool) (bad : ℕ → Transcript → Fin 4 → Bool)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → cvqcPrivate13_Word (3*n k))
    (next : Transcript → Str) (initial : Transcript) (G : Matrix (Qubits ambient) (L 0 × S) ℂ)
    (Ω : Matrix S S ℂ) (k : ℕ) (hk : k ≤ rounds) :
    (∑ h : NativePacketPauliHistory (fun j => 3*n j) step k, refMass (liveReference (L k) Ω)
      (nativeFourLiveHistoryOperator n step before after pattern bad select next initial G k hk h)) =
      refMass (liveReference (L 0) Ω) G := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (liveReference (L 0) Ω) G) = _
    simp
  | succ k ih =>
    let w := fun j => 3*n j
    let hNext := Nat.lt_of_succ_le hk
    let F := nativeFourLiveHistoryOperator n step before after pattern bad select next initial G
    rw [← ih (Nat.le_of_lt hNext)]
    change (∑ h : NativePacketPauliHistory w step k × (Qubits (step k).outW.length × cvqcPrivate13_Key (3*n k)),
      refMass (liveReference (L (k+1)) Ω) (F (k+1) hk h)) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro past _
    rw [Fintype.sum_prod_type]
    let tr := nativePacketPauliTranscript w step next initial k past
    let K := F k (Nat.le_of_lt hNext) past
    have h := nativeFourLiveResponse_reference (before k hNext) (after k hNext) (pattern k)
      (step k) (select k tr) (next tr) K (bad k tr) Ω
    simpa only [F,nativeFourLiveHistoryOperator,w,tr,K] using h

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePacketUniformReference


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker ComplexOrder

/-- The normalized reference on the original jointly padded coordinates.
An unchanged external preparation can instead be incorporated in the
incoming ciphertext operator. -/
noncomputable def nativePacketUniformReference (A : Type*) [Fintype A] [DecidableEq A] : Matrix A A ℂ :=
  (Fintype.card A : ℂ)⁻¹ • 1

theorem nativePacketUniformReference_posSemidef (A : Type*) [Fintype A] [DecidableEq A] :
    (nativePacketUniformReference A).PosSemidef := by
  let d := (Fintype.card A : ℝ)⁻¹
  have hd : (0 : ℂ) ≤ (d : ℂ) := RCLike.nonneg_iff.mpr ⟨inv_nonneg.mpr (Nat.cast_nonneg _),rfl⟩
  change ((Fintype.card A : ℂ)⁻¹ • (1 : Matrix A A ℂ)).PosSemidef
  rw [show (Fintype.card A : ℂ)⁻¹ = (d : ℂ) by simp [d]]
  exact Matrix.PosSemidef.one.smul hd

/-- A real physical read preparation transports the uniform reference
through the measured word and the actual surviving wire chart. -/
theorem nativePreparedPacketReference_uniform {width : ℕ} {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (W : Matrix (NativeMeasuredWord width × B) A ℂ) (hW : Wᴴ * W = 1)
    (hCard : Fintype.card A = Fintype.card (NativeMeasuredWord width × B)) :
    nativePreparedPacketReference W (nativePacketUniformReference B) = nativePacketUniformReference A := by
  unfold nativePreparedPacketReference nativePacketUniformReference
  dsimp only
  rw [Matrix.smul_kronecker,Matrix.kronecker_smul,Matrix.one_kronecker_one,smul_smul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,hW,hCard,Fintype.card_prod,Nat.cast_mul]
  simp only [← one_div,div_mul_div_comm,one_mul]

/-- The whole adaptive coefficient sum has exactly the incoming full pad
reference, by the unitary preparations and the public coordinate counts.
Neither quantity depends on the strict clear refinement. -/
theorem nativePreparedPacketHistory_uniform_reference {n : ℕ} {A B : ℕ → Type}
    [∀ k, Fintype (A k)] [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (physical : ∀ k, Transcript → NativeMeasuredWord (m k) × A k ≃ Qubits n)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (rounds : ℕ)
    (hW : ∀ k tr, (W k tr)ᴴ * W k tr = 1)
    (hCard : ∀ k, Fintype.card (B k) = Fintype.card (NativeMeasuredWord (m k) × B (k+1))) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (nativePacketUniformReference (B rounds))
      (nativePreparedPacketHistoryOperator m step select next initial physical W K rounds history)) =
        refMass (nativePacketUniformReference (B 0)) K :=
  nativePreparedPacketHistory_reference m step select next initial physical W K (fun k => nativePacketUniformReference (B k))
    (fun k tr => (nativePreparedPacketReference_uniform (W k tr) (hW k tr) (hCard k)).symm) rounds

theorem nativePreparedPacketDirectHistory_uniform_reference {n : ℕ} {B : ℕ → Type*}
    [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
    (m : ℕ → ℕ) (step : ℕ → RoundStep n)
    (select : ∀ k, Transcript → Qubits (step k).outW.length → NativeMeasuredWord (m k))
    (next : Transcript → Str) (initial : Transcript)
    (W : ∀ k, Transcript → Matrix (NativeMeasuredWord (m k) × B (k+1)) (B k) ℂ)
    (K : Matrix (Qubits n) (B 0) ℂ) (rounds : ℕ)
    (hW : ∀ k tr, (W k tr)ᴴ * W k tr = 1)
    (hCard : ∀ k, Fintype.card (B k) = Fintype.card (NativeMeasuredWord (m k) × B (k+1))) :
    (∑ history : NativePacketPauliHistory m step rounds, refMass (nativePacketUniformReference (B rounds))
      (nativePreparedPacketDirectHistoryOperator m step select next initial W K rounds history)) =
        refMass (nativePacketUniformReference (B 0)) K :=
  nativePreparedPacketDirectHistory_reference m step select next initial W K (fun k => nativePacketUniformReference (B k))
    (fun k tr => (nativePreparedPacketReference_uniform (W k tr) (hW k tr) (hCard k)).symm) rounds

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourMixedClearTree


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 8000

namespace QSampVerif.Distillation

open scoped Matrix Classical

private abbrev cvqcPrivate15_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate15_Key (m : ℕ) := cvqcPrivate15_Word m × cvqcPrivate15_Word m
private abbrev cvqcPrivate15_Reports (n : ℕ) := Fin 3 → cvqcPrivate15_Word n

/-- Per-node physical plaintext replay in the original mixed orientation,
for a fixed raw/Pauli history and all its strict clear refinements. -/
noncomputable def nativeFourMixedClearTree {n : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate15_Word n)) (s : ℂ) :
    {h : ℕ} → AcceptedCSSTree n h → TreeReports n h → cvqcPrivate15_Word n → ℂ
  | _, .leaf fault, _ => mixedSingleWalsh (publicFrameSplit pattern) (fault.getD (cssAmplitudes V s))
  | _, .node P ch, r =>
    mixedSingleWalsh (publicFrameSplit pattern)
      (framedNode V s P (fun j => (ch j).supportTree.rootBad)
        (fun j => mixedSingleWalsh (publicFrameSplit pattern)
          (nativeFourMixedClearTree pattern V s (ch j) (r.1 j))) r.2)

/-- Returning each survivor to its actual original frame commutes with
the complete tree's framed plaintext calculation. -/
theorem nativeFourMixedClearTree_eq_framed {n h : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate15_Word n)) (s : ℂ) (T : AcceptedCSSTree n h) (r : TreeReports n h) :
    nativeFourMixedClearTree pattern V s T r = mixedSingleWalsh (publicFrameSplit pattern) (framedTree V s T r) := by
  induction T with
  | leaf => rfl
  | @node h P ch ih =>
    have hChildren : (fun j => mixedSingleWalsh (publicFrameSplit pattern)
        (nativeFourMixedClearTree pattern V s (ch j) (r.1 j))) =
        fun j => framedTree V s (ch j) (r.1 j) := by
      funext j
      rw [ih j (r.1 j),mixedSingleWalsh_involutive]
    simp only [nativeFourMixedClearTree,framedTree,hChildren]

/-- On a node whose Pauli is the measured label from the native raw
coefficient, the physical replay is exactly the one-cut Kraus body. -/
theorem nativeFourMixedClearTree_node {n h : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate15_Word n)) (s : ℂ) (q : cvqcPrivate15_Key (3*n)) (ch : Fin 4 → AcceptedCSSTree n h)
    (prior : Fin 4 → TreeReports n h) (r : cvqcPrivate15_Reports n) :
    nativeFourMixedClearTree pattern V s (.node (measuredPaulisOfReport q) ch) (prior,r) =
      nativeFourMixedClearBody pattern V s (fun j => (ch j).supportTree.rootBad)
        (fun j => nativeFourMixedClearTree pattern V s (ch j) (prior j)) q r := rfl

/-- All accepted refinements of a below-threshold Four tree have the
original clean physical direction. Its acceptance scalar stays on the
plaintext side, with mass bounded by the original leaf mass. -/
theorem nativeFourMixedClearTree_density_below_threshold {n h : ℕ} (pattern : Fin n → Bool)
    (V : AddSubgroup (cvqcPrivate15_Word n)) (s : ℂ) (hs : s ≠ 0) (hNorm : vectorWeight (cssAmplitudes V s) = 1)
    (T : AcceptedCSSTree n h) (hLeaves : T.supportTree.badLeafCount < 2^h) :
    let ideal := mixedSingleWalsh (publicFrameSplit pattern) (cssAmplitudes V s)
    let κ := treeMass V s T
    (∑ r : TreeReports n h, amplitudeDensity (nativeFourMixedClearTree pattern V s T r)) =
      (κ : ℂ) • amplitudeDensity ideal ∧
      0 ≤ κ ∧ κ ≤ leafMass V s T := by
  intro ideal κ
  have hGood : T.supportTree.rootBad = false := by
    cases hb : T.supportTree.rootBad
    · rfl
    · exact False.elim ((Nat.not_le_of_gt hLeaves)
        (DistillationTree.pow_le_badLeafCount T.supportTree T.supportTree_obeys hb))
  choose c hC using fun r : TreeReports n h => framedTree_clean V s T hGood r
  have hPhysical (r : TreeReports n h) : nativeFourMixedClearTree pattern V s T r = c r • ideal := by
    have h := hC r
    have hScale : (fun x => cssAmplitudes V s x * c r) = c r • cssAmplitudes V s := by
      funext x
      exact mul_comm _ _
    rw [hScale] at h
    rw [nativeFourMixedClearTree_eq_framed,h,mixedSingleWalsh_smul]
  have hMass (r : TreeReports n h) : vectorWeight (framedTree V s T r) = ‖c r‖^2 := by
    rw [hC r]
    simp only [vectorWeight,norm_mul,mul_pow,← Finset.sum_mul]
    change vectorWeight (cssAmplitudes V s) * ‖c r‖^2 = _
    rw [hNorm,one_mul]
  have hκ : κ = ∑ r, ‖c r‖^2 := Finset.sum_congr rfl fun r _ => hMass r
  refine ⟨?_,treeMass_nonneg V s T,treeMass_le_leafMass V s hs T⟩
  ext i j
  simp only [Matrix.sum_apply,Matrix.smul_apply,hPhysical,hκ,amplitudeDensity,Matrix.vecMulVec_apply,
    Pi.star_apply,Pi.smul_apply,smul_eq_mul,star_mul,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  have hNorm : c r * star (c r) = ((‖c r‖^2 : ℝ) : ℂ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  rw [← hNorm]
  ring

end QSampVerif.Distillation

end


