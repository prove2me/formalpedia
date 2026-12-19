-- Prove2me | Definitions.hex_d5.hex_93.Def_CVQC_QuantumCircuits_c3b20a4a46
-- name    : CVQC_QuantumCircuits_c3b20a4a46
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:39:51.431399+00:00
-- url     : https://prove2.me/theorems/d593bb3d-ef17-5c6c-95df-0f0309a2aa85
-- title:
--   Marked Keep Layout
-- statement:
--   - **Marked Keep Layout.** Ambient space for a single retained attempt. All private output records occupy a fixed number of extra wires independent of the prover.
--   - **Marked Keep Support.** Copying the reconstructed label and uncomputing the old chart preserve all histories outside the chart and label registers.
--   - **Marked Actual Fiber.** The actual local chart realizes the selected native branch once the formatter writes its records into the otherwise initialized chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMarkedKeepLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedKeepLayout.lean), [Lem_QSampVerif_NativeMarkedKeepSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedKeepSupport.lean), [Lem_QSampVerif_NativeMarkedActualFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedActualFiber.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedKeepLayout.lean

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

import Definitions.hex_47.hex_cb.Def_CVQC_Compiler_7bbbddfeba


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedKeepLayout


set_option autoImplicit false
set_option maxRecDepth 3600
set_option maxHeartbeats 900000

namespace QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

open QAlgorithms QAlgorithms.Complexity NativeMarkedOutcome NativeFiniteChoice

/-- Ambient space for a single retained attempt. All private output records
occupy a fixed number of extra wires independent of the prover. -/
abbrev width (n : ℕ) : ℕ := regularTagWidth n + 209

private def cvqcPrivate1_slot (r off size : ℕ) (h : off + size ≤ 209) : Fin size ↪ Fin (r + 209) where
  toFun i := ⟨r + off + i.val, by have := i.isLt; omega⟩
  inj' := by
    intro i j he
    apply Fin.ext
    have hVal := congrArg Fin.val he
    exact Nat.add_left_cancel hVal

private def cvqcPrivate1_core (r : ℕ) : Fin r ↪ Fin (r + 209) := Fin.castLEEmb (by omega)

private theorem cvqcPrivate1_slot_ne_core (r off size : ℕ) (h : off + size ≤ 209) (i : Fin size) (j : Fin r) :
    cvqcPrivate1_slot r off size h i ≠ cvqcPrivate1_core r j := by
  intro he
  have hj := j.isLt
  have hVal := congrArg Fin.val he
  change r + off + i.val = j.val at hVal
  omega

private theorem cvqcPrivate1_slot_ne_slot (r a k b l : ℕ) (ha : a + k ≤ 209) (hb : b + l ≤ 209)
    (h : a + k ≤ b) (i : Fin k) (j : Fin l) : cvqcPrivate1_slot r a k ha i ≠ cvqcPrivate1_slot r b l hb j := by
  intro e
  have hi := i.isLt
  have hVal := congrArg Fin.val e
  change r + a + i.val = r + b + j.val at hVal
  omega

private def cvqcPrivate1_defectSlot (r : ℕ) : Fin 37 ↪ Fin (r + 209) := cvqcPrivate1_slot r 0 37 (by decide)
private def cvqcPrivate1_defectScratch (r : ℕ) : Fin 42 ↪ Fin (r + 209) := cvqcPrivate1_slot r 37 42 (by decide)
private def cvqcPrivate1_goodHistory (r : ℕ) : Fin (r + 209) := cvqcPrivate1_slot r 86 1 (by decide) 0
private def cvqcPrivate1_continuationRecord (r : ℕ) : Fin 54 ↪ Fin (r + 209) := cvqcPrivate1_slot r 87 54 (by decide)
private def cvqcPrivate1_continuationScratch (r : ℕ) : Fin 59 ↪ Fin (r + 209) := cvqcPrivate1_slot r 141 59 (by decide)
private def cvqcPrivate1_answerHistory (r : ℕ) : Fin 9 ↪ Fin (r + 209) := cvqcPrivate1_slot r 200 9 (by decide)

private def cvqcPrivate1_outcomePosition (r : ℕ) (mark : Fin r) : NativeMarkedOutcome.Wire → ℕ
  | .active => r
  | .good => mark.val
  | .expectedBad => r + 79
  | .missing => r + 80
  | .priorAbort => r + 81
  | .failure => r + 82
  | .wrong => r + 83
  | .abortNow => r + 84
  | .abortNext => r + 85

private def cvqcPrivate1_outcomeWire (r : ℕ) (mark : Fin r) (w : NativeMarkedOutcome.Wire) : Fin (r + 209) :=
  ⟨cvqcPrivate1_outcomePosition r mark w, by
    have hm := mark.isLt
    cases w <;> simp only [cvqcPrivate1_outcomePosition] <;> omega⟩

private theorem cvqcPrivate1_outcomeWire_injective (r : ℕ) (mark : Fin r) : Function.Injective (cvqcPrivate1_outcomeWire r mark) := by
  intro a b h
  have hVal : cvqcPrivate1_outcomePosition r mark a = cvqcPrivate1_outcomePosition r mark b := congrArg Fin.val h
  have hm := mark.isLt
  cases a <;> cases b <;> first | rfl | (simp only [cvqcPrivate1_outcomePosition] at hVal; omega)

private theorem cvqcPrivate1_outcomeWire_off_core (r : ℕ) (mark : Fin r) (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good)
    (j : Fin r) : cvqcPrivate1_outcomeWire r mark w ≠ cvqcPrivate1_core r j := by
  intro h
  have hVal : cvqcPrivate1_outcomePosition r mark w = j.val := congrArg Fin.val h
  have hCore := j.isLt
  cases w <;> simp only [cvqcPrivate1_outcomePosition] at hVal <;> first | exact hw rfl | omega

private theorem cvqcPrivate1_history_off_outcome (r : ℕ) (mark : Fin r) (w : NativeMarkedOutcome.Wire) :
    cvqcPrivate1_goodHistory r ≠ cvqcPrivate1_outcomeWire r mark w := by
  intro h
  have hVal : r + 86 = cvqcPrivate1_outcomePosition r mark w := congrArg Fin.val h
  have hMark := mark.isLt
  cases w <;> simp only [cvqcPrivate1_outcomePosition] at hVal <;> omega

def defect (n : ℕ) : DefectRecordLayout n (width n) where
  data := cvqcPrivate1_core (regularTagWidth n)
  record := defectRecordIndex.symm.toEmbedding.trans (cvqcPrivate1_defectSlot (regularTagWidth n))
  scratch := cvqcPrivate1_defectScratch (regularTagWidth n)
  recordOff i := fun ⟨j, h⟩ => cvqcPrivate1_slot_ne_core _ 0 37 (by decide) (defectRecordIndex.symm i) j h.symm
  scratchOff i := fun ⟨j, h⟩ => cvqcPrivate1_slot_ne_core _ 37 42 (by decide) i j h.symm
  recordScratch i j := cvqcPrivate1_slot_ne_slot _ 0 37 37 42 (by decide) (by decide) (by decide) (defectRecordIndex.symm i) j

def outcome (n : ℕ) : NativeMarkedOutcome.Layout (width n) :=
  ⟨cvqcPrivate1_outcomeWire (regularTagWidth n) (retainedDefectWire n), cvqcPrivate1_outcomeWire_injective _ _⟩

private theorem cvqcPrivate1_modified_outcome_val_ge (n : ℕ) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) :
    regularTagWidth n + 82 ≤ (outcome n w).val := by
  rcases hw with rfl | rfl | rfl | rfl
  · exact Nat.le_refl _
  · change regularTagWidth n + 82 ≤ regularTagWidth n + 83
    omega
  · change regularTagWidth n + 82 ≤ regularTagWidth n + 84
    omega
  · change regularTagWidth n + 82 ≤ regularTagWidth n + 85
    omega

private theorem cvqcPrivate1_defect_record_off_outcome (n : ℕ) (i : DefectRecordWire) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) :
    (defect n).record i ≠ outcome n w := by
  intro h
  have hVal : regularTagWidth n + (defectRecordIndex.symm i).val = (outcome n w).val := congrArg Fin.val h
  have hi := (defectRecordIndex.symm i).isLt
  have hOff := cvqcPrivate1_modified_outcome_val_ge n w hw
  omega

private theorem cvqcPrivate1_defect_scratch_off_outcome (n : ℕ) (i : Fin 42) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) :
    (defect n).scratch i ≠ outcome n w := by
  intro h
  have hVal : regularTagWidth n + 37 + i.val = (outcome n w).val := congrArg Fin.val h
  have hi := i.isLt
  have hOff := cvqcPrivate1_modified_outcome_val_ge n w hw
  omega

def kept (n : ℕ) : MarkedKeepLayout n (width n) where
  defect := defect n
  outcome := outcome n
  history := cvqcPrivate1_goodHistory (regularTagWidth n)
  outcomeGood := rfl
  outcomeOff w hw := fun ⟨j, h⟩ => cvqcPrivate1_outcomeWire_off_core _ _ w hw j h.symm
  historyOffData := fun ⟨j, h⟩ => cvqcPrivate1_slot_ne_core _ 86 1 (by decide) 0 j h.symm
  historyOffOutcome := cvqcPrivate1_history_off_outcome _ _
  historyOffRecord i := (cvqcPrivate1_slot_ne_slot _ 0 37 86 1 (by decide) (by decide) (by decide) (defectRecordIndex.symm i) 0).symm
  historyOffScratch i := (cvqcPrivate1_slot_ne_slot _ 37 42 86 1 (by decide) (by decide) (by decide) i 0).symm
  defectRecordKept x i := resultBasis_off_record _ x _ (cvqcPrivate1_defect_record_off_outcome n i _ (by decide))
    (cvqcPrivate1_defect_record_off_outcome n i _ (by decide)) (cvqcPrivate1_defect_record_off_outcome n i _ (by decide)) (cvqcPrivate1_defect_record_off_outcome n i _ (by decide))
  defectScratchKept x i := resultBasis_off_record _ x _ (cvqcPrivate1_defect_scratch_off_outcome n i _ (by decide))
    (cvqcPrivate1_defect_scratch_off_outcome n i _ (by decide)) (cvqcPrivate1_defect_scratch_off_outcome n i _ (by decide)) (cvqcPrivate1_defect_scratch_off_outcome n i _ (by decide))

theorem outcome_active (n : ℕ) : (outcome n) .active = (defect n).record (.inl 0) := rfl

def continuation (n : ℕ) : MarkedContinuationLayout n (width n) where
  data := cvqcPrivate1_core (regularTagWidth n)
  record := cvqcPrivate1_continuationRecord (regularTagWidth n)
  scratch := cvqcPrivate1_continuationScratch (regularTagWidth n)
  recordOff i := fun ⟨j, h⟩ => cvqcPrivate1_slot_ne_core _ 87 54 (by decide) i j h.symm
  scratchOff i := fun ⟨j, h⟩ => cvqcPrivate1_slot_ne_core _ 141 59 (by decide) i j h.symm
  recordScratch i j := cvqcPrivate1_slot_ne_slot _ 87 54 141 59 (by decide) (by decide) (by decide) i j

theorem defect_payload_off_outcome (n : ℕ) (q : (Fin 9 × Fin 3) ⊕ Fin 9) (w : NativeMarkedOutcome.Wire) :
    (defect n).record (.inr q) ≠ outcome n w := by
  intro h
  have hv : regularTagWidth n + (defectRecordIndex.symm (.inr q)).val =
      cvqcPrivate1_outcomePosition (regularTagWidth n) (retainedDefectWire n) w := congrArg Fin.val h
  cases w with
  | active =>
    have he := (defect n).record.injective (h.trans (outcome_active n))
    cases he
  | good => exact (defect n).recordOff (.inr q) ⟨retainedDefectWire n, h.symm⟩
  | expectedBad | missing | priorAbort | failure | wrong | abortNow | abortNext =>
    have hq := (defectRecordIndex.symm (.inr q)).isLt
    simp only [cvqcPrivate1_outcomePosition] at hv
    omega

theorem continuation_record_off_outcome (n : ℕ) (q : Fin 54) (w : NativeMarkedOutcome.Wire) :
    (continuation n).record q ≠ outcome n w := by
  intro h
  have hv := congrArg Fin.val h
  change regularTagWidth n + 87 + q.val = cvqcPrivate1_outcomePosition (regularTagWidth n) (retainedDefectWire n) w at hv
  have hGood := (retainedDefectWire n).isLt
  cases w <;> simp only [cvqcPrivate1_outcomePosition] at hv <;> omega

def reentry (n : ℕ) : MarkedReentryLayout n (width n) where
  data := cvqcPrivate1_core (regularTagWidth n)
  answer := cvqcPrivate1_answerHistory (regularTagWidth n)
  answerOff i := fun ⟨j, h⟩ => cvqcPrivate1_slot_ne_core _ 200 9 (by decide) i j h.symm

/-- The exact classes of local destinations used by source formatting. -/
def formatRecordWires (n : ℕ) : Set (Fin (width n)) :=
  Set.range (defect n).record ∪ Set.range (continuation n).record ∪
    {outcome n .expectedBad, outcome n .missing, outcome n .priorAbort}

private theorem cvqcPrivate1_formatRecordWires_indices {n : ℕ} {u : Fin (width n)} (h : u ∈ formatRecordWires n) :
    u.val < regularTagWidth n + 37 ∨
      regularTagWidth n + 79 ≤ u.val ∧ u.val < regularTagWidth n + 82 ∨
      regularTagWidth n + 87 ≤ u.val ∧ u.val < regularTagWidth n + 141 := by
  rcases h with (⟨j,rfl⟩ | ⟨j,rfl⟩) | (rfl | rfl | rfl)
  · left
    change regularTagWidth n + (defectRecordIndex.symm j).val < _
    exact Nat.add_lt_add_left (defectRecordIndex.symm j).isLt _
  · right; right
    change regularTagWidth n + 87 ≤ regularTagWidth n + 87 + j.val ∧
      regularTagWidth n + 87 + j.val < regularTagWidth n + 141
    omega
  · right; left
    change regularTagWidth n + 79 ≤ regularTagWidth n + 79 ∧ regularTagWidth n + 79 < regularTagWidth n + 82
    omega
  · right; left
    change regularTagWidth n + 79 ≤ regularTagWidth n + 80 ∧ regularTagWidth n + 80 < regularTagWidth n + 82
    omega
  · right; left
    change regularTagWidth n + 79 ≤ regularTagWidth n + 81 ∧ regularTagWidth n + 81 < regularTagWidth n + 82
    omega

theorem defectScratch_off_formatRecord (n : ℕ) (j : Fin 42) : (defect n).scratch j ∉ formatRecordWires n := by
  intro h
  have hi := cvqcPrivate1_formatRecordWires_indices h
  change regularTagWidth n + 37 + j.val < _ ∨
    _ ≤ regularTagWidth n + 37 + j.val ∧ regularTagWidth n + 37 + j.val < _ ∨
    _ ≤ regularTagWidth n + 37 + j.val ∧ regularTagWidth n + 37 + j.val < _ at hi
  omega

theorem continuationScratch_off_formatRecord (n : ℕ) (j : Fin 59) :
    (continuation n).scratch j ∉ formatRecordWires n := by
  intro h
  have hi := cvqcPrivate1_formatRecordWires_indices h
  change regularTagWidth n + 141 + j.val < _ ∨
    _ ≤ regularTagWidth n + 141 + j.val ∧ regularTagWidth n + 141 + j.val < _ ∨
    _ ≤ regularTagWidth n + 141 + j.val ∧ regularTagWidth n + 141 + j.val < _ at hi
  omega

theorem answer_off_formatRecord (n : ℕ) (j : Fin 9) : (reentry n).answer j ∉ formatRecordWires n := by
  intro h
  have hi := cvqcPrivate1_formatRecordWires_indices h
  change regularTagWidth n + 200 + j.val < _ ∨
    _ ≤ regularTagWidth n + 200 + j.val ∧ regularTagWidth n + 200 + j.val < _ ∨
    _ ≤ regularTagWidth n + 200 + j.val ∧ regularTagWidth n + 200 + j.val < _ at hi
  omega

theorem history_off_formatRecord (n : ℕ) : (kept n).history ∉ formatRecordWires n := by
  intro h
  have hi := cvqcPrivate1_formatRecordWires_indices h
  change regularTagWidth n + 86 < _ ∨ _ ≤ regularTagWidth n + 86 ∧ regularTagWidth n + 86 < _ ∨
    _ ≤ regularTagWidth n + 86 ∧ regularTagWidth n + 86 < _ at hi
  omega

theorem modifiedOutcome_off_formatRecord (n : ℕ) (w : NativeMarkedOutcome.Wire)
    (hw : w = .failure ∨ w = .wrong ∨ w = .abortNow ∨ w = .abortNext) : outcome n w ∉ formatRecordWires n := by
  intro h
  have hi := cvqcPrivate1_formatRecordWires_indices h
  have hlo := cvqcPrivate1_modified_outcome_val_ge n w hw
  have hhi : (outcome n w).val < regularTagWidth n + 86 := by
    rcases hw with rfl | rfl | rfl | rfl <;> change regularTagWidth n + _ < regularTagWidth n + 86 <;> omega
  omega

theorem continuationScratch_ne_history (n : ℕ) (j : Fin 59) : (continuation n).scratch j ≠ (kept n).history :=
  (cvqcPrivate1_slot_ne_slot _ 86 1 141 59 (by decide) (by decide) (by decide) 0 j).symm

theorem continuationRecord_ne_history (n : ℕ) (j : Fin 54) : (continuation n).record j ≠ (kept n).history :=
  (cvqcPrivate1_slot_ne_slot _ 86 1 87 54 (by decide) (by decide) (by decide) 0 j).symm

theorem answer_ne_history (n : ℕ) (j : Fin 9) : (reentry n).answer j ≠ (kept n).history :=
  (cvqcPrivate1_slot_ne_slot _ 86 1 200 9 (by decide) (by decide) (by decide) 0 j).symm

theorem continuationScratch_ne_outcome (n : ℕ) (j : Fin 59) (w : NativeMarkedOutcome.Wire) :
    (continuation n).scratch j ≠ outcome n w := by
  intro h
  have hv : regularTagWidth n + 141 + j.val = cvqcPrivate1_outcomePosition (regularTagWidth n) (retainedDefectWire n) w :=
    congrArg Fin.val h
  have hg := (retainedDefectWire n).isLt
  cases w <;> simp only [cvqcPrivate1_outcomePosition] at hv <;> omega

theorem answer_ne_outcome (n : ℕ) (j : Fin 9) (w : NativeMarkedOutcome.Wire) : (reentry n).answer j ≠ outcome n w := by
  intro h
  have hv : regularTagWidth n + 200 + j.val = cvqcPrivate1_outcomePosition (regularTagWidth n) (retainedDefectWire n) w :=
    congrArg Fin.val h
  have hg := (retainedDefectWire n).isLt
  cases w <;> simp only [cvqcPrivate1_outcomePosition] at hv <;> omega

def circuit {n : ℕ} (next : RoundStep n) (anchor : Fin 9) : Layered (width n) :=
  nativeMarkedKeepCompiler (kept n) (continuation n) (reentry n) next anchor

/-- Each attempt shares the original prover core and receives a distinct
326-wire bank for its chart, history, native selectors and cleaning ancillas. -/
abbrev arenaWidth (n rounds extra : ℕ) : ℕ := n + 326 * rounds + extra

def proverCore (n : ℕ) : Fin n ↪ Fin (width n) :=
  (regularTagInputWire n).trans (defect n).data

private def cvqcPrivate1_arenaIndex (n : ℕ) : Fin (width n) ≃ Fin n ⊕ Fin 326 :=
  let parts : Fin (width n) ≃ Fin ((58 + n) + 268) := finCongr (by
    unfold width
    rw [show regularTagWidth n = 58 + (n + 1) + 58 from width_count (n + 1) 58]
    omega)
  let left : Fin (58 + n) ≃ (Fin n ⊕ Fin 58) := finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  parts.trans (finSumFinEquiv.symm.trans ((Equiv.sumCongr left (Equiv.refl _)).trans
    ((Equiv.sumAssoc _ _ _).trans (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv))))

private theorem cvqcPrivate1_arenaIndex_core (n : ℕ) (j : Fin n) : cvqcPrivate1_arenaIndex n (proverCore n j) = .inl j := by
  have hCore : (cvqcPrivate1_arenaIndex n).symm (.inl j) = proverCore n j := by
    apply Fin.ext
    rfl
  rw [← hCore, Equiv.apply_symm_apply]

def arenaCore (n rounds extra : ℕ) : Fin n ↪ Fin (arenaWidth n rounds extra) :=
  Fin.castLEEmb (by unfold arenaWidth; omega)

private def cvqcPrivate1_arenaFresh (n rounds extra : ℕ) (i : Fin rounds) : Fin 326 ↪ Fin (arenaWidth n rounds extra) where
  toFun j := ⟨n + 326 * i.val + j.val, by
    have hi := i.isLt
    have hj := j.isLt
    unfold arenaWidth
    omega⟩
  inj' := by
    intro j k hj
    apply Fin.ext
    have hv := congrArg Fin.val hj
    exact Nat.add_left_cancel hv

private theorem cvqcPrivate1_arenaFresh_off_core (n rounds extra : ℕ) (i : Fin rounds) (j : Fin 326) (k : Fin n) :
    cvqcPrivate1_arenaFresh n rounds extra i j ≠ arenaCore n rounds extra k := by
  intro h
  have hv : n + 326 * i.val + j.val = k.val := congrArg Fin.val h
  have hk := k.isLt
  omega

def attemptPlacement (n rounds extra : ℕ) (i : Fin rounds) : Fin (width n) ↪ Fin (arenaWidth n rounds extra) :=
  (cvqcPrivate1_arenaIndex n).toEmbedding.trans
    ⟨Sum.elim (arenaCore n rounds extra) (cvqcPrivate1_arenaFresh n rounds extra i), by
      intro a b h
      cases a <;> cases b
      · exact congrArg Sum.inl ((arenaCore n rounds extra).injective h)
      · exact (cvqcPrivate1_arenaFresh_off_core n rounds extra i _ _ h.symm).elim
      · exact (cvqcPrivate1_arenaFresh_off_core n rounds extra i _ _ h).elim
      · exact congrArg Sum.inr ((cvqcPrivate1_arenaFresh n rounds extra i).injective h)⟩

theorem attemptPlacement_core (n rounds extra : ℕ) (i : Fin rounds) (j : Fin n) :
    attemptPlacement n rounds extra i (proverCore n j) = arenaCore n rounds extra j := by
  change Sum.elim _ _ (cvqcPrivate1_arenaIndex n (proverCore n j)) = _
  rw [cvqcPrivate1_arenaIndex_core]
  rfl

/-- Different attempts may share only the original prover coordinates. -/
theorem attemptPlacement_disjoint_ancillas (n rounds extra : ℕ) (i j : Fin rounds) (hij : i ≠ j)
    (a b : Fin (width n)) (ha : a ∉ Set.range (proverCore n)) (hb : b ∉ Set.range (proverCore n)) :
    attemptPlacement n rounds extra i a ≠ attemptPlacement n rounds extra j b := by
  have hAux (p : Fin (width n)) (hp : p ∉ Set.range (proverCore n)) : ∃ k, cvqcPrivate1_arenaIndex n p = .inr k := by
    cases h : cvqcPrivate1_arenaIndex n p with
    | inr k => exact ⟨k, rfl⟩
    | inl k => exact (hp ⟨k, (cvqcPrivate1_arenaIndex n).injective ((cvqcPrivate1_arenaIndex_core n k).trans h.symm)⟩).elim
  obtain ⟨u, hu⟩ := hAux a ha
  obtain ⟨v, hv⟩ := hAux b hb
  intro h
  change Sum.elim _ _ (cvqcPrivate1_arenaIndex n a) = Sum.elim _ _ (cvqcPrivate1_arenaIndex n b) at h
  rw [hu, hv] at h
  have hVal : n + 326 * i.val + u.val = n + 326 * j.val + v.val := congrArg Fin.val h
  have huLt := u.isLt
  have hvLt := v.isLt
  have hh : i.val ≠ j.val := fun h' => hij (Fin.ext h')
  omega

/-- The external message tape, raw report banks and bounded-stack programs
use this separate register after all per-attempt workspaces. -/
def arenaTail (n rounds extra : ℕ) : Fin extra ↪ Fin (arenaWidth n rounds extra) :=
  Fin.natAddEmb (n + 326 * rounds)

theorem arenaTail_off_attempt (n rounds extra : ℕ) (i : Fin rounds) (j : Fin extra) :
    arenaTail n rounds extra j ∉ Set.range (attemptPlacement n rounds extra i) := by
  rintro ⟨p, h⟩
  change Sum.elim _ _ (cvqcPrivate1_arenaIndex n p) = _ at h
  cases hp : cvqcPrivate1_arenaIndex n p with
  | inl q =>
    rw [hp] at h
    have hVal : q.val = n + 326 * rounds + j.val := congrArg Fin.val h
    have hq := q.isLt
    omega
  | inr q =>
    rw [hp] at h
    have hVal : n + 326 * i.val + q.val = n + 326 * rounds + j.val := congrArg Fin.val h
    have hi := i.isLt
    have hq := q.isLt
    omega

def placedCircuit {n rounds extra : ℕ} (i : Fin rounds) (B : RoundStep n) (anchor : Fin 9) :
    Layered (arenaWidth n rounds extra) :=
  Steane.embedCircuit (attemptPlacement n rounds extra i) (circuit B anchor)

end QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedKeepSupport


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

theorem embedded_occupied {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) (ψ : QState m)
    (y : Qubits m) (hy : runLayered (Steane.embedCircuit e c) ψ y ≠ 0) :
    ∃ z : Qubits n, ψ (Steane.replaceBits e y z) ≠ 0 := by
  by_contra h
  push Not at h
  rw [Steane.runEmbedded_apply,show (fun z => ψ (Steane.replaceBits e y z)) = fun _ => 0 from funext h,
    Steane.runLayered_zero] at hy
  exact hy rfl

theorem MarkedContinuationLayout.circuit_occupied {n m : ℕ} (C : MarkedContinuationLayout n m)
    (ψ : QState m) (hClean : ∀ x, C.dirtySpace x → ψ x = 0)
    (y : Qubits m) (hy : runLayered C.circuit ψ y ≠ 0) :
    ∃ z : Qubits (regularTagWidth n), ψ (Steane.replaceBits C.data y z) ≠ 0 := by
  by_contra h
  push Not at h
  exact hy (NativeWordDispatch.circuit_support (C.dispatch MarkedContinuationSetting.record)
    markedContinuationSettings (fun t => (t.word n).flatten) C.dirtySpace
    (fun t _ x => C.dirtySpace_case t.record x) ψ hClean y (Or.inr h))

/-- Copying the reconstructed label and uncomputing the old chart
preserve all histories outside the chart and label registers. -/
theorem MarkedReentryLayout.circuit_occupied {n m : ℕ} (R : MarkedReentryLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (y : Qubits m) (hy : runLayered (R.circuit B anchor) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧ ∀ j, j ∉ Set.range R.data → j ∉ Set.range R.answer → y j = x j := by
  unfold MarkedReentryLayout.circuit at hy
  rw [show ∀ u v : Layered m, runLayered (u++v) ψ = runLayered v (runLayered u ψ) from
    fun _ _ => List.foldl_append ..] at hy
  obtain ⟨z,hz⟩ := embedded_occupied R.data _ (runLayered R.moveLabel ψ) y hy
  let u := Steane.replaceBits R.data y z
  have hu : runLayered R.moveLabel ψ u ≠ 0 := hz
  exact R.moveLabel_occupied ψ u hu |>.imp (fun x hx => ⟨hx.1,fun j hData hAnswer =>
    (Steane.replaceBits_outside _ _ _ _ hData).symm.trans (hx.2 j hData hAnswer)⟩)

/-- The actual extractor and its coherent counter word give the
failure and abort update of one occupied input history and copied sign. -/
theorem MarkedKeepLayout.circuit_reported_occupied {n m : ℕ} (K : MarkedKeepLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (hDirty : ∀ x, K.defect.dirtySpace x → ψ x = 0)
    (hBlank : ∀ x, ψ x ≠ 0 → x K.history = false ∧ x (K.outcome .failure) = false ∧
      x (K.outcome .wrong) = false ∧ x (K.outcome .abortNow) = false ∧ x (K.outcome .abortNext) = false)
    (y : Qubits m) (hy : runLayered (K.circuit B anchor defectDispatchSettings []) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧
      y (K.outcome .failure) = (x (K.outcome .active) && !(y K.history)) ∧
      y (K.outcome .abortNext) = (x (K.outcome .priorAbort) ||
        ((x (K.outcome .active) && (y K.history == x (K.outcome .expectedBad))) || x (K.outcome .missing))) ∧
      (∀ j, j ∉ Set.range K.defect.data → j ≠ K.history → j ≠ K.outcome .failure → j ≠ K.outcome .wrong →
        j ≠ K.outcome .abortNow → j ≠ K.outcome .abortNext → y j = x j) ∧
      ∀ j, j ∉ Set.range K.defect.data → y j = K.reportedBasis x (y K.history) j := by
  let extractor := Steane.embedCircuit K.defect.data (nativeMarkedExtraction B anchor)
  let initial := runLayered extractor ψ
  let signed := runLayered (K.defect.circuit defectDispatchSettings) initial
  have hClean (x : Qubits m) (hx : K.defect.dirtySpace x) : initial x = 0 := by
    by_contra hn
    obtain ⟨z,hz⟩ := embedded_occupied K.defect.data (nativeMarkedExtraction B anchor) ψ x hn
    have hScratch (j : Fin 42) : Steane.replaceBits K.defect.data x z (K.defect.scratch j) = x (K.defect.scratch j) :=
      Steane.replaceBits_outside _ _ _ _ (K.defect.scratchOff j)
    apply hz
    apply hDirty
    simpa only [DefectRecordLayout.dirtySpace,hScratch] using hx
  have hInitial (y : Qubits m) (hy : signed y ≠ 0) :
      ∃ x, ψ x ≠ 0 ∧ ∀ j, j ∉ Set.range K.defect.data → y j = x j := by
    obtain ⟨z,hz⟩ := K.defect.circuit_occupied defectDispatchSettings initial hClean y hy
    let a := Steane.replaceBits K.defect.data y z
    obtain ⟨u,hu⟩ := embedded_occupied K.defect.data (nativeMarkedExtraction B anchor) ψ a hz
    refine ⟨Steane.replaceBits K.defect.data a u,hu,fun j hj => ?_⟩
    rw [Steane.replaceBits_outside _ _ _ _ hj,show a j = y j from Steane.replaceBits_outside _ _ _ _ hj]
  have hSignedBlank (y : Qubits m) (hy : signed y ≠ 0) : y K.history = false ∧
      y (K.outcome .failure) = false ∧ y (K.outcome .wrong) = false ∧
      y (K.outcome .abortNow) = false ∧ y (K.outcome .abortNext) = false := by
    obtain ⟨x,hx,hSame⟩ := hInitial y hy
    rw [hSame _ K.historyOffData,hSame _ (K.outcomeOff .failure (by decide)),hSame _ (K.outcomeOff .wrong (by decide)),
      hSame _ (K.outcomeOff .abortNow (by decide)),hSame _ (K.outcomeOff .abortNext (by decide))]
    exact hBlank x hx
  have hRun : runLayered (NativeMarkedOutcome.circuit K.outcome ++
      releaseMarkedOutcome (K.defect.data (retainedDefectWire n)) K.history
        (fun h => K.historyOffData ⟨retainedDefectWire n,h⟩)) signed y ≠ 0 := by
    simpa only [signed,initial,extractor,MarkedKeepLayout.circuit,MarkedKeepLayout.marker_eq,markedMeasurementCircuit,
      Steane.embedCircuit,List.map_nil,List.append_nil,
      show ∀ (u v : Layered m) (φ : QState m), runLayered (u++v) φ = runLayered v (runLayered u φ) from
        fun _ _ _ => List.foldl_append ..] using hy
  obtain ⟨u,hu,hSign,hFailure,hAbort,hOut,hCover⟩ := K.releasedOutcome_occupied signed hSignedBlank y
    (by simpa only [K.marker_eq] using hRun)
  obtain ⟨x,hx,hSame⟩ := hInitial u hu
  have hA (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : u (K.outcome w) = x (K.outcome w) :=
    hSame _ (K.outcomeOff w hw)
  refine ⟨x,hx,?_,?_,(fun j hData hH hF hW hN hA => ?_),?_⟩
  · rw [hSign,← hA .active (by decide)]
    exact hFailure
  · rw [hSign,← hA .priorAbort (by decide),← hA .active (by decide),← hA .expectedBad (by decide),← hA .missing (by decide)]
    exact hAbort
  · exact (hOut j (by rw [K.marker_eq]; exact fun h => hData ⟨retainedDefectWire n,h.symm⟩) hH hF hW hN hA).trans
      (hSame j hData)
  · intro j hj
    exact (hCover j hj).trans (K.reportedBasis_congr_off_data u x (y K.history) hSame j hj)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedActualFiber


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

open QAlgorithms QAlgorithms.Complexity

/-- The actual local chart realizes the selected native branch once the
formatter writes its records into the otherwise initialized chart. -/
theorem circuit_occupied_fiber {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (ψ : QState (width n))
    (hReady : ∀ y, ψ y ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → y w = false)
    (x : Qubits (width n)) (hx : ψ x ≠ 0)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ defectDispatchSettings)
    (hDecoded : x ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      x ((defect n).record (.inr q)) = defectRecordBit decoded (.inr q))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits (defect n).data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (hSelected : x ∘ (continuation n).record = selected.record)
    (label : Qubits 9) (z : Qubits (regularTagWidth n)) :
    let a := (kept n).reportedBasis x b
    runLayered (circuit B anchor) ψ (Steane.replaceBits (defect n).data (Steane.replaceBits (reentry n).answer a label) z) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
          reportSlice (retainedLabelLayout n) label
            (runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x ((defect n).record (.inl 0))) b φ)) y
          else 0) z := by
  intro a
  let K := kept n
  let C := continuation n
  let R := reentry n
  have hCD : C.data = K.defect.data := rfl
  have hRD : R.data = K.defect.data := rfl
  let before := K.circuit B anchor defectDispatchSettings []
  let reported := runLayered before ψ
  have hOutside (q : Fin (width n)) (hq : q ∉ Set.range K.defect.data) : q ∉ Set.range (proverCore n) :=
    fun ⟨j,hj⟩ => hq ⟨regularTagInputWire n j,hj⟩
  have hZero (y : Qubits (width n)) (hy : ψ y ≠ 0) (q : Fin (width n))
      (hq : q ∉ Set.range K.defect.data) (hf : q ∉ formatRecordWires n) : y q = false :=
    hReady y hy q (hOutside q hq) hf
  have hD (y : Qubits (width n)) (hy : (defect n).dirtySpace y) : ψ y = 0 := by
    by_contra hn
    have hScratch (j : Fin 42) : y ((defect n).scratch j) = false :=
      hZero y hn _ ((defect n).scratchOff j) (defectScratch_off_formatRecord n j)
    simp only [DefectRecordLayout.dirtySpace,hScratch,Bool.false_eq_true,false_or,exists_const] at hy
  have hCleanCurrent : ¬(defect n).dirtySpace x := fun hd => hx (hD x hd)
  have hOff (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : outcome n w ∉ Set.range K.defect.data := K.outcomeOff w hw
  have hCounterBlank (y : Qubits (width n)) (hy : ψ y ≠ 0) : y K.history = false ∧
      y (K.outcome .failure) = false ∧ y (K.outcome .wrong) = false ∧
      y (K.outcome .abortNow) = false ∧ y (K.outcome .abortNext) = false :=
    ⟨hZero y hy _ K.historyOffData (history_off_formatRecord n),
      hZero y hy _ (hOff .failure (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inl rfl)),
      hZero y hy _ (hOff .wrong (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inl rfl))),
      hZero y hy _ (hOff .abortNow (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inl rfl)))),
      hZero y hy _ (hOff .abortNext (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hProtected (y : Qubits (width n)) (hy : reported y ≠ 0) (q : Fin (width n))
      (hData : q ∉ Set.range K.defect.data) (hFormat : q ∉ formatRecordWires n)
      (hHist : q ≠ K.history) (hOutcome : ∀ w, q ≠ K.outcome w) : y q = false := by
    obtain ⟨u,hu,_,_,hSame,_⟩ := K.circuit_reported_occupied B anchor ψ hD hCounterBlank y hy
    rw [hSame q hData hHist (hOutcome _) (hOutcome _) (hOutcome _) (hOutcome _)]
    exact hZero u hu q hData hFormat
  have hCont (y : Qubits (width n)) (hy : C.dirtySpace y) : reported y = 0 := by
    by_contra hn
    have hScratch (j : Fin 59) : y (C.scratch j) = false :=
      hProtected y hn _ (C.scratchOff j) (continuationScratch_off_formatRecord n j)
        (continuationScratch_ne_history n j) (continuationScratch_ne_outcome n j)
    simp only [NativeWordDispatch.RecordLayout.dirtySpace,hScratch,Bool.false_eq_true,false_or,exists_const] at hy
  have hBasis (q : Fin (width n)) (hData : q ∉ Set.range K.defect.data) (hHist : q ≠ K.history)
      (hOutcome : ∀ w, q ≠ K.outcome w) : a q = x q :=
    K.reportedBasis_off x b q hData hHist (hOutcome _) (hOutcome _) (hOutcome _) (hOutcome _)
  have hContBasis (v : Qubits (regularTagWidth n)) : ¬C.dirtySpace (Steane.replaceBits K.defect.data a v) := by
    have hScratch (j : Fin 59) : Steane.replaceBits K.defect.data a v (C.scratch j) = false := by
      have hOff : C.scratch j ∉ Set.range K.defect.data := hCD ▸ C.scratchOff j
      rw [Steane.replaceBits_outside _ _ _ _ hOff,
        hBasis _ hOff (continuationScratch_ne_history n j) (continuationScratch_ne_outcome n j)]
      exact hZero x hx _ hOff (continuationScratch_off_formatRecord n j)
    simp only [NativeWordDispatch.RecordLayout.dirtySpace,hScratch,Bool.false_eq_true,false_or,exists_const,not_false_eq_true]
  have hRecord (v : Qubits (regularTagWidth n)) : Steane.replaceBits K.defect.data a v ∘ C.record = selected.record := by
    rw [← hSelected]
    funext q
    change Steane.replaceBits K.defect.data a v (C.record q) = x (C.record q)
    have hOff : C.record q ∉ Set.range K.defect.data := hCD ▸ C.recordOff q
    rw [Steane.replaceBits_outside _ _ _ _ hOff]
    exact hBasis _ hOff (continuationRecord_ne_history n q) (continuation_record_off_outcome n q)
  have hAnswer (y : Qubits (width n)) (hy : ∃ j, y (R.answer j) = true) : runLayered (before ++ C.circuit) ψ y = 0 := by
    by_contra hn
    obtain ⟨j,hj⟩ := hy
    rw [show runLayered (before ++ C.circuit) ψ = runLayered C.circuit reported from List.foldl_append ..] at hn
    obtain ⟨v,hv⟩ := C.circuit_occupied reported hCont y hn
    have hOff : R.answer j ∉ Set.range K.defect.data := hRD ▸ R.answerOff j
    have hOffC : R.answer j ∉ Set.range C.data := hCD.symm ▸ hOff
    have hz := hProtected _ hv (R.answer j) hOff (answer_off_formatRecord n j)
      (answer_ne_history n j) (answer_ne_outcome n j)
    rw [Steane.replaceBits_outside _ _ _ _ hOffC,hj] at hz
    cases hz
  have hFreshAnswer : a ∘ R.answer = fun _ => false := by
    funext j
    exact (hBasis _ (R.answerOff j) (answer_ne_history n j) (answer_ne_outcome n j)).trans
      (hZero x hx _ (R.answerOff j) (answer_off_formatRecord n j))
  exact nativeMarkedKeepCompiler_fiber K C R rfl rfl B anchor decoded hDecodedMember ψ hD
    (fun y h => by by_contra hn; exact Bool.false_ne_true ((hCounterBlank y hn).1.symm.trans h))
    x hCleanCurrent (hCounterBlank x hx).1 hDecoded φ hInput b selected label z hCont hContBasis hRecord hAnswer hFreshAnswer

/-- The selected native branch acts on a single current chart with
arbitrary earlier source history and spectators in the ambient state. -/
theorem placedCircuit_occupied_fiber {n m : ℕ} (e : Fin (width n) ↪ Fin m) (B : RoundStep n) (anchor : Fin 9)
    (ψ : QState m)
    (hReady : ∀ y, ψ y ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → y (e w) = false)
    (history : Qubits m) (x : Qubits (width n)) (hx : ψ (Steane.replaceBits e history x) ≠ 0)
    (decoded : DefectSetting) (hDecodedMember : decoded ∈ defectDispatchSettings)
    (hDecoded : x ((defect n).record (.inl 0)) = true → ∀ q : (Fin 9 × Fin 3) ⊕ Fin 9,
      x ((defect n).record (.inr q)) = defectRecordBit decoded (.inr q))
    (φ : QState n)
    (hInput : ∀ z, ψ (Steane.replaceBits ((defect n).data.trans e) (Steane.replaceBits e history x) z) =
      Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (hSelected : x ∘ (continuation n).record = selected.record)
    (label : Qubits 9) (z : Qubits (regularTagWidth n)) :
    let a := (kept n).reportedBasis x b
    let y := Steane.replaceBits (defect n).data (Steane.replaceBits (reentry n).answer a label) z
    runLayered (Steane.embedCircuit e (circuit B anchor)) ψ (Steane.replaceBits e history y) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun q => if q ∘ (retainedLabelLayout n).report = (fun _ => false) then
          reportSlice (retainedLabelLayout n) label
            (runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x ((defect n).record (.inl 0))) b φ)) q
          else 0) z := by
  intro a y
  let localState : QState (width n) := fun x => ψ (Steane.replaceBits e history x)
  have hReadyLocal (u : Qubits (width n)) (hu : localState u ≠ 0) (w : Fin (width n))
      (hCore : w ∉ Set.range (proverCore n)) (hRecord : w ∉ formatRecordWires n) : u w = false :=
    (Steane.replaceBits_inside e history u w).symm.trans (hReady _ hu w hCore hRecord)
  have hInputLocal (v : Qubits (regularTagWidth n)) :
      localState (Steane.replaceBits (defect n).data x v) = Steane.onRegister (regularTagInputWire n) φ v := by
    change ψ (Steane.replaceBits e history (Steane.replaceBits (defect n).data x v)) = _
    rw [Steane.replaceBits_nested]
    exact hInput v
  rw [Steane.runEmbedded_apply]
  have hStage (u : Qubits (width n)) : ψ (Steane.replaceBits e (Steane.replaceBits e history y) u) = localState u := by
    change ψ (Steane.replaceBits e (Steane.replaceBits e history y) u) = ψ (Steane.replaceBits e history u)
    apply congrArg ψ
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
    · rw [Steane.replaceBits_outside _ _ _ _ hj,Steane.replaceBits_outside _ _ _ _ hj,Steane.replaceBits_outside _ _ _ _ hj]
  have hRead : Steane.replaceBits e history y ∘ e = y := funext (Steane.replaceBits_inside e history y)
  rw [funext hStage,hRead]
  exact circuit_occupied_fiber B anchor localState hReadyLocal x hx decoded hDecodedMember hDecoded φ hInputLocal b
    selected hSelected label z

end QSampVerif.HNTest.NativeLabel.NativeMarkedKeepLayout

end


