-- Prove2me | Definitions.hex_c8.hex_55.Def_CVQC_Compiler_1fc16aed13
-- name    : CVQC_Compiler_1fc16aed13
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:07:44.003186+00:00
-- url     : https://prove2.me/theorems/c8557893-b56d-53cd-af35-801631f652d2
-- title:
--   Marked Runtime Report
-- statement:
--   - **Marked Runtime Report.** Copying the selected label and running the inverse extractor leave the counted failure and abort of the same native input branch readable.
--   - **Runtime Reply Slices.** The original message workspace and raw response are separate basis registers next to the arbitrary live prover state.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMarkedRuntimeReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedRuntimeReport.lean), [Lem_QSampVerif_NativeRuntimeReplySlices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRuntimeReplySlices.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedRuntimeReport.lean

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
import Definitions.hex_a9.hex_42.Def_CVQC_StatePreparation_5ca6de3dab
import Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedRuntimeReport


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- Copying the selected label and running the inverse extractor leave
the counted failure and abort of the same native input branch readable. -/
theorem nativeMarkedKeepCompiler_reported_occupied {n m : ℕ} (K : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m)
    (hC : C.data = K.defect.data) (hR : R.data = K.defect.data)
    (scratchHistory : ∀ j, C.scratch j ≠ K.history)
    (scratchOutcome : ∀ j w, C.scratch j ≠ K.outcome w)
    (answerHistory : ∀ j, R.answer j ≠ K.history)
    (answerOutcome : ∀ j w, R.answer j ≠ K.outcome w)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m)
    (hDirty : ∀ x, K.defect.dirtySpace x → ψ x = 0)
    (hBlank : ∀ x, ψ x ≠ 0 → x K.history = false ∧ x (K.outcome .failure) = false ∧
      x (K.outcome .wrong) = false ∧ x (K.outcome .abortNow) = false ∧ x (K.outcome .abortNext) = false)
    (hScratch : ∀ x, ψ x ≠ 0 → ∀ j, x (C.scratch j) = false)
    (y : Qubits m) (hy : runLayered (nativeMarkedKeepCompiler K C R B anchor) ψ y ≠ 0) :
    ∃ x, ψ x ≠ 0 ∧
      y (K.outcome .failure) = (x (K.outcome .active) && !(y K.history)) ∧
      y (K.outcome .abortNext) = (x (K.outcome .priorAbort) ||
        ((x (K.outcome .active) && (y K.history == x (K.outcome .expectedBad))) || x (K.outcome .missing))) ∧
      (∀ j, j ∉ Set.range K.defect.data → j ∉ Set.range R.answer →
        j ≠ K.history → j ≠ K.outcome .failure → j ≠ K.outcome .wrong →
        j ≠ K.outcome .abortNow → j ≠ K.outcome .abortNext → y j = x j) ∧
      ∀ j, j ∉ Set.range K.defect.data → j ∉ Set.range R.answer → y j = K.reportedBasis x (y K.history) j := by
  let reported := runLayered (K.circuit B anchor defectDispatchSettings []) ψ
  have hOccupied (u : Qubits m) (hu : reported u ≠ 0) :=
    K.circuit_reported_occupied B anchor ψ hDirty hBlank u hu
  have hClean (u : Qubits m) (hu : C.dirtySpace u) : reported u = 0 := by
    by_contra hn
    obtain ⟨x,hx,_,_,hSame,_⟩ := hOccupied u hn
    have hZero (j : Fin 59) : u (C.scratch j) = false := by
      have hOff : C.scratch j ∉ Set.range K.defect.data := hC ▸ C.scratchOff j
      rw [hSame _ hOff (scratchHistory j) (scratchOutcome j .failure) (scratchOutcome j .wrong)
        (scratchOutcome j .abortNow) (scratchOutcome j .abortNext)]
      exact hScratch x hx j
    simp only [NativeWordDispatch.RecordLayout.dirtySpace,hZero,Bool.false_eq_true,false_or,exists_const] at hu
  rw [nativeMarkedKeepCompiler_run] at hy
  obtain ⟨z,hz,hRsame⟩ := R.circuit_occupied B anchor (runLayered C.circuit reported) y hy
  obtain ⟨data,hData⟩ := C.circuit_occupied reported hClean z hz
  let u := Steane.replaceBits C.data z data
  obtain ⟨x,hx,hFailure,hAbort,hEarlier,hCover⟩ := hOccupied u hData
  have hLater (j : Fin m) (hj : j ∉ Set.range K.defect.data) (hAnswer : j ∉ Set.range R.answer) : y j = u j :=
    (hRsame j (hR.symm ▸ hj) hAnswer).trans (Steane.replaceBits_outside _ _ _ _ (hC.symm ▸ hj)).symm
  have hSign := hLater K.history K.historyOffData (fun ⟨j,hj⟩ => answerHistory j hj)
  have hOut (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : y (K.outcome w) = u (K.outcome w) :=
    hLater _ (K.outcomeOff w hw) (fun ⟨j,hj⟩ => answerOutcome j w hj)
  refine ⟨x,hx,?_,?_,(fun j hData hAnswer hH hF hW hN hA => ?_),?_⟩
  · rw [hOut .failure (by decide),hSign]
    exact hFailure
  · rw [hOut .abortNext (by decide),hSign]
    exact hAbort
  · exact (hLater j hData hAnswer).trans (hEarlier j hData hH hF hW hN hA)
  · intro j hj hAnswer
    rw [hSign]
    exact (hLater j hj hAnswer).trans (hCover j hj)

/-- The original reserved second reply preserves the copied extractor
report. Its failure and abort are read from the occupied formatted input. -/
theorem MarkedRuntimeAttempt.completeReported_occupied {n rounds extra : ℕ}
    (A : MarkedRuntimeAttempt n rounds extra) (i : Fin rounds) :
    let area := arenaWidth n rounds extra
    let e := attemptPlacement n rounds extra i
    let keptWord := placedCircuit (extra := extra) i A.second A.anchor
    let second := A.secondPorts.circuit rounds
    ∀ (ψ : QState area),
    (∀ x, ψ x ≠ 0 → ∀ w, w ∉ Set.range (proverCore n) → w ∉ formatRecordWires n → x (e w) = false) →
    ∀ (y : Qubits area), runLayered second (runLayered keptWord ψ) y ≠ 0 →
    ∃ x, ψ x ≠ 0 ∧
      y (e (outcome n .failure)) = (x (e (outcome n .active)) && !(y (e (kept n).history))) ∧
      y (e (outcome n .abortNext)) = (x (e (outcome n .priorAbort)) ||
        ((x (e (outcome n .active)) && (y (e (kept n).history) == x (e (outcome n .expectedBad)))) || x (e (outcome n .missing)))) ∧
      y (e (outcome n .expectedBad)) = x (e (outcome n .expectedBad)) ∧
      ∀ j, j ∉ Set.range e → j ∉ Set.range (A.secondPorts.placement rounds) → y j = x j := by
  intro area e keptWord second ψ hBlank y hy
  let reply := A.secondPorts.placement rounds
  obtain ⟨raw,hReach⟩ := embedded_occupied reply _ (runLayered keptWord ψ) y hy
  let z := Steane.replaceBits reply y raw
  let φ : QState (NativeMarkedKeepLayout.width n) := fun x => ψ (Steane.replaceBits e z x)
  have hLocalRun : runLayered (NativeMarkedKeepLayout.circuit A.second A.anchor) φ (z ∘ e) ≠ 0 := by
    change runLayered (Steane.embedCircuit e (NativeMarkedKeepLayout.circuit A.second A.anchor)) ψ z ≠ 0 at hReach
    rwa [Steane.runEmbedded_apply] at hReach
  have hOffCore (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (defect n).data) :
      w ∉ Set.range (proverCore n) := fun ⟨j,hj⟩ => hw ⟨regularTagInputWire n j,hj⟩
  have hLocal (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : φ x ≠ 0)
      (w : Fin (NativeMarkedKeepLayout.width n)) (hData : w ∉ Set.range (defect n).data) (hw : w ∉ formatRecordWires n) :
      x w = false := (Steane.replaceBits_inside e z x w).symm.trans (hBlank _ hx w (hOffCore w hData) hw)
  have hD (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : (defect n).dirtySpace x) : φ x = 0 := by
    by_contra hn
    have hZero (j : Fin 42) : x ((defect n).scratch j) = false :=
      hLocal x hn _ ((defect n).scratchOff j) (defectScratch_off_formatRecord n j)
    simp only [DefectRecordLayout.dirtySpace,hZero,Bool.false_eq_true,false_or,exists_const] at hx
  have hOffOutcome (w : NativeMarkedOutcome.Wire) (hw : w ≠ .good) : outcome n w ∉ Set.range (defect n).data :=
    (kept n).outcomeOff w hw
  have hH (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : φ x ≠ 0) :
      x (kept n).history = false ∧ x (outcome n .failure) = false ∧ x (outcome n .wrong) = false ∧
      x (outcome n .abortNow) = false ∧ x (outcome n .abortNext) = false :=
    ⟨hLocal x hx _ (kept n).historyOffData (history_off_formatRecord n),
      hLocal x hx _ (hOffOutcome .failure (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inl rfl)),
      hLocal x hx _ (hOffOutcome .wrong (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inl rfl))),
      hLocal x hx _ (hOffOutcome .abortNow (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inl rfl)))),
      hLocal x hx _ (hOffOutcome .abortNext (by decide)) (modifiedOutcome_off_formatRecord n _ (Or.inr (Or.inr (Or.inr rfl))))⟩
  have hScratch (x : Qubits (NativeMarkedKeepLayout.width n)) (hx : φ x ≠ 0) (j : Fin 59) :
      x ((continuation n).scratch j) = false :=
    hLocal x hx _ ((continuation n).scratchOff j) (continuationScratch_off_formatRecord n j)
  obtain ⟨x,hx,hFailure,hAbort,hSame,_⟩ := nativeMarkedKeepCompiler_reported_occupied (kept n) (continuation n) (reentry n)
    rfl rfl (continuationScratch_ne_history n) (continuationScratch_ne_outcome n) (answer_ne_history n) (answer_ne_outcome n)
    A.second A.anchor φ hD hH hScratch (z ∘ e) hLocalRun
  let v := Steane.replaceBits e z x
  have hRead (w : Fin (NativeMarkedKeepLayout.width n)) : v (e w) = x w := Steane.replaceBits_inside e z x w
  have hPreserve (w : Fin (NativeMarkedKeepLayout.width n)) (hw : w ∉ Set.range (defect n).data) : y (e w) = z (e w) :=
    (Steane.replaceBits_outside _ _ _ _ (A.secondPorts.placement_off_aux i w (hOffCore w hw))).symm
  have hSign : y (e (kept n).history) = (z ∘ e) (kept n).history := hPreserve _ (kept n).historyOffData
  refine ⟨v,hx,?_,?_,?_,fun j hE hReply => ?_⟩
  · rw [hPreserve _ (hOffOutcome .failure (by decide)),hSign,hRead]
    exact hFailure
  · rw [hPreserve _ (hOffOutcome .abortNext (by decide)),hSign,hRead,hRead,hRead,hRead]
    exact hAbort
  · rw [hPreserve _ (hOffOutcome .expectedBad (by decide)),hRead]
    exact hSame _ (hOffOutcome .expectedBad (by decide)) (fun ⟨j,hj⟩ => answer_ne_outcome n j _ hj)
      ((kept n).historyOffOutcome _).symm ((outcome n).injective.ne (by decide))
      ((outcome n).injective.ne (by decide)) ((outcome n).injective.ne (by decide)) ((outcome n).injective.ne (by decide))
  · exact (Steane.replaceBits_outside _ _ _ _ hReply).symm.trans (Steane.replaceBits_outside _ _ _ _ hE).symm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRuntimeReplySlices


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6300

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped BigOperators Classical Matrix

/-- The original message workspace and raw response are separate basis
registers next to the arbitrary live prover state. -/
def runtimeReplyBasis {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    Qubits (n+tape+report) := Fin.addCases (Fin.addCases v a) r

theorem runtimeReplyBasis_core {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    runtimeReplyBasis v a r ∘ coreWire (n+tape) report ∘ coreWire n tape = v := by
  funext j
  change Fin.addCases (Fin.addCases v a) r (Fin.castAdd report (Fin.castAdd tape j)) = v j
  rw [Fin.addCases_left,Fin.addCases_left]

theorem runtimeReplyBasis_tape {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    runtimeReplyBasis v a r ∘ coreWire (n+tape) report ∘ packetWire n tape = a := by
  funext j
  change Fin.addCases (Fin.addCases v a) r (Fin.castAdd report (Fin.natAdd n j)) = a j
  rw [Fin.addCases_left,Fin.addCases_right]

theorem runtimeReplyBasis_report {n tape report : ℕ} (v : Qubits n) (a : Qubits tape) (r : Qubits report) :
    runtimeReplyBasis v a r ∘ packetWire (n+tape) report = r := by
  funext j
  change Fin.addCases (Fin.addCases v a) r (Fin.natAdd (n+tape) j) = r j
  rw [Fin.addCases_right]

theorem runtimeReplyBasis_restrict {n tape report : ℕ} (x : Qubits (n+tape+report)) :
    runtimeReplyBasis (x ∘ coreWire (n+tape) report ∘ coreWire n tape)
      (x ∘ coreWire (n+tape) report ∘ packetWire n tape) (x ∘ packetWire (n+tape) report) = x := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) k
    · simp only [runtimeReplyBasis,Function.comp_apply,coreWire,Fin.coe_castAddEmb,Fin.addCases_left]
    · simp only [runtimeReplyBasis,Function.comp_apply,coreWire,Fin.coe_castAddEmb,Fin.addCases_left,Fin.addCases_right]
      rfl
  · simp only [runtimeReplyBasis,Function.comp_apply,Fin.addCases_right]
    rfl

/-- A coherently calculated message may leave arbitrary private machine
workspace. Conditioning on its actual workspace assignment gives the
original linear raw reply on the corresponding live input amplitude. -/
theorem runtimeRecord_slices {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) (msg : Str)
    (ψ : QState (n+tape+s.outW.length))
    (hReady : ∀ x, ψ x ≠ 0 →
      let a := x ∘ coreWire (n+tape) s.outW.length ∘ packetWire n tape
      (∀ j, a (bank.input j) = (padEnc msg).getD j.val false) ∧
      (∀ j, a (bank.scratch j) = false) ∧ x ∘ packetWire (n+tape) s.outW.length = (fun _ => false))
    (x : Qubits (n+tape+s.outW.length)) :
    let core := x ∘ coreWire (n+tape) s.outW.length
    let a := core ∘ packetWire n tape
    let raw := x ∘ packetWire (n+tape) s.outW.length
    let φ : QState n := fun v => ψ (runtimeReplyBasis v a (fun _ : Fin s.outW.length => false))
    runLayered (runtimeRecord s bank) ψ x = response (some s) msg φ raw (core ∘ coreWire n tape) := by
  intro core a raw φ
  let slice (b : Qubits tape) : QState n := fun v => ψ (runtimeReplyBasis v b (fun _ : Fin s.outW.length => false))
  let input (b : Qubits tape) : QState (n+tape+s.outW.length) := withPacket (withPacket (slice b) b) (fun _ => false)
  have hSplit : ψ = ∑ b : Qubits tape, input b := by
    funext y
    simp only [Finset.sum_apply,input,withPacket]
    by_cases hy : y ∘ packetWire (n+tape) s.outW.length = (fun _ => false)
    · simp only [hy,if_true]
      let b := y ∘ coreWire (n+tape) s.outW.length ∘ packetWire n tape
      rw [Finset.sum_eq_single b]
      · change ψ y = if b = b then ψ (runtimeReplyBasis (y ∘ coreWire (n+tape) s.outW.length ∘ coreWire n tape)
          b (fun _ => false)) else 0
        rw [if_pos rfl,← hy,runtimeReplyBasis_restrict]
      · intro k _ hk
        exact if_neg (Ne.symm hk)
      · simp
    · simp only [hy,if_false,Finset.sum_const_zero]
      by_contra hn
      exact hy (hReady y hn).2.2
  have hBranch (b : Qubits tape) : runLayered (runtimeRecord s bank) (input b) x =
      withPacket (response (some s) msg (slice b) raw) b core := by
    by_cases hb : ∃ v, slice b v ≠ 0
    · obtain ⟨v,hv⟩ := hb
      have hv' : ψ (runtimeReplyBasis v b (fun _ : Fin s.outW.length => false)) ≠ 0 := hv
      have h := hReady _ hv'
      rw [runtimeReplyBasis_tape v b (fun _ : Fin s.outW.length => false)] at h
      exact runtimeRecord_fiber s bank msg b (slice b) h.1 h.2.1 x
    · push Not at hb
      have hZero : slice b = 0 := funext hb
      have hInputZero : input b = 0 := by funext y; simp [input,hZero,withPacket]
      have hRunZero : runLayered (runtimeRecord s bank) (input b) x = 0 :=
        (congrArg (fun state => runLayered (runtimeRecord s bank) state x) hInputZero).trans
          (congrFun (Steane.runLayered_zero (runtimeRecord s bank)) x)
      have hResponseZero : response (some s) msg (slice b) raw = 0 := by
        have hPayload : runLayered s.circ (loadX s.inW (padEnc msg) (slice b)) = 0 := by
          rw [← s.responseMatrix_mulVec,hZero,Matrix.mulVec_zero]
        change project s.outW raw (runLayered s.circ (loadX s.inW (padEnc msg) (slice b))) = 0
        rw [hPayload]
        funext y
        simp [project]
      rw [hRunZero,hResponseZero]
      simp [withPacket]
  calc
    runLayered (runtimeRecord s bank) ψ x = runLayered (runtimeRecord s bank) (∑ b, input b) x :=
      congrArg (fun state => runLayered (runtimeRecord s bank) state x) hSplit
    _ = ∑ b : Qubits tape, withPacket (response (some s) msg (slice b) raw) b core := by
      rw [← nativeCircuitLinear_apply,map_sum,Finset.sum_apply]
      exact Finset.sum_congr rfl fun b _ => by simpa only [nativeCircuitLinear_apply] using hBranch b
    _ = response (some s) msg φ raw (core ∘ coreWire n tape) := by
      rw [Finset.sum_eq_single a]
      · simp only [withPacket,a,if_true]
        rfl
      · intro b _ hb
        exact if_neg (Ne.symm hb)
      · simp

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript NativeMarkedKeepLayout

theorem replaceBits_placement_basis {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (x : Qubits (arenaWidth n rounds extra)) (v : Qubits n) (raw : Qubits s.outW.length) :
    let report := L.report.trans (arenaTail n rounds extra)
    let tape := x ∘ arenaTail n rounds extra ∘ L.tape
    Steane.replaceBits (L.placement rounds) x (runtimeReplyBasis v tape raw) =
      Steane.replaceBits (arenaCore n rounds extra) (Steane.replaceBits report x raw) v := by
  intro report tape
  let e := L.placement rounds
  let point := runtimeReplyBasis v tape raw
  let core := arenaCore n rounds extra
  have hCoreTail (u : Fin n) (j : Fin extra) : core u ≠ arenaTail n rounds extra j := by
    intro h
    have hv := congrArg Fin.val h
    change u.val = n+326*rounds+j.val at hv
    omega
  funext j
  by_cases hCore : j ∈ Set.range core
  · obtain ⟨u,rfl⟩ := hCore
    rw [Steane.replaceBits_inside core]
    change Steane.replaceBits e x point (core u) = v u
    rw [← L.placement_core rounds u,Steane.replaceBits_inside]
    exact congrFun (runtimeReplyBasis_core v tape raw) u
  · rw [Steane.replaceBits_outside _ _ _ _ hCore]
    by_cases hRaw : j ∈ Set.range report
    · obtain ⟨u,rfl⟩ := hRaw
      rw [Steane.replaceBits_inside report]
      change Steane.replaceBits e x point (arenaTail n rounds extra (L.report u)) = raw u
      rw [← L.placement_report rounds u,Steane.replaceBits_inside]
      exact congrFun (runtimeReplyBasis_report v tape raw) u
    · rw [Steane.replaceBits_outside _ _ _ _ hRaw]
      by_cases hTape : j ∈ Set.range (fun u => arenaTail n rounds extra (L.tape u))
      · obtain ⟨u,rfl⟩ := hTape
        change Steane.replaceBits e x point (arenaTail n rounds extra (L.tape u)) = tape u
        rw [← L.placement_tape rounds u,Steane.replaceBits_inside]
        exact congrFun (runtimeReplyBasis_tape v tape raw) u
      · apply Steane.replaceBits_outside
        rintro ⟨u,hu⟩
        rcases L.placement_mem_core_or_bank rounds u with h | h | h
        · exact hCore (hu ▸ h)
        · exact hTape (hu ▸ h)
        · exact hRaw (hu ▸ h)

/-- A literal reply on a placed prepared slot is the original projected
response for the current tape assignment and untouched spectator history. -/
theorem circuit_prepared_fiber {n extra : ℕ} {s : RoundStep n} (L : MarkedReplyPorts s extra) (rounds : ℕ)
    (msg : Str) (ψ : QState (arenaWidth n rounds extra)) (x : Qubits (arenaWidth n rounds extra)) :
    let e := L.placement rounds
    let tape (v : Qubits (arenaWidth n rounds extra)) := v ∘ arenaTail n rounds extra ∘ L.tape
    let report (v : Qubits (arenaWidth n rounds extra)) := v ∘ arenaTail n rounds extra ∘ L.report
    (∀ y, let q := Steane.replaceBits e x y
      ψ q ≠ 0 → (∀ j, tape q (L.bank.input j) = (padEnc msg).getD j.val false) ∧
        (∀ j, tape q (L.bank.scratch j) = false) ∧ report q = (fun _ => false)) →
    let φ : QState n := fun v => ψ (Steane.replaceBits e x (runtimeReplyBasis v (tape x) (fun _ : Fin s.outW.length => false)))
    runLayered (L.circuit rounds) ψ x = response (some s) msg φ (report x) (x ∘ arenaCore n rounds extra) := by
  intro e tape report hReady φ
  let point := x ∘ e
  let localState : QState (n+L.tapeWidth+s.outW.length) := fun y => ψ (Steane.replaceBits e x y)
  have hTape (y : Qubits (n+L.tapeWidth+s.outW.length)) : tape (Steane.replaceBits e x y) =
      y ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ packetWire n L.tapeWidth := by
    funext j
    change Steane.replaceBits e x y (arenaTail n rounds extra (L.tape j)) = _
    rw [← L.placement_tape rounds j]
    exact Steane.replaceBits_inside e x y _
  have hReport (y : Qubits (n+L.tapeWidth+s.outW.length)) : report (Steane.replaceBits e x y) =
      y ∘ packetWire (n+L.tapeWidth) s.outW.length := by
    funext j
    change Steane.replaceBits e x y (arenaTail n rounds extra (L.report j)) = _
    rw [← L.placement_report rounds j]
    exact Steane.replaceBits_inside e x y _
  have hLocal (y : Qubits (n+L.tapeWidth+s.outW.length)) (hy : localState y ≠ 0) := by
    have h := hReady y hy
    rw [hTape,hReport] at h
    exact h
  have hTapePoint : point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ packetWire n L.tapeWidth = tape x := by
    funext j
    change x (e (coreWire (n+L.tapeWidth) s.outW.length (packetWire n L.tapeWidth j))) = x (arenaTail n rounds extra (L.tape j))
    rw [L.placement_tape]
  have hRawPoint : point ∘ packetWire (n+L.tapeWidth) s.outW.length = report x := by
    funext j
    change x (e (packetWire (n+L.tapeWidth) s.outW.length j)) = x (arenaTail n rounds extra (L.report j))
    rw [L.placement_report]
  have hCorePoint : point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth = x ∘ arenaCore n rounds extra := by
    funext j
    change x (e (coreWire (n+L.tapeWidth) s.outW.length (coreWire n L.tapeWidth j))) = x (arenaCore n rounds extra j)
    rw [L.placement_core]
  rw [circuit,Steane.runEmbedded_apply]
  change runLayered (runtimeRecord s L.bank) localState point = _
  have hPhi : (fun v => localState (runtimeReplyBasis v
      (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ packetWire n L.tapeWidth) (fun _ : Fin s.outW.length => false))) = φ := by
    rw [hTapePoint]
  calc
    _ = response (some s) msg _ (point ∘ packetWire (n+L.tapeWidth) s.outW.length)
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth) :=
      runtimeRecord_slices s L.bank msg localState hLocal point
    _ = response (some s) msg φ (point ∘ packetWire (n+L.tapeWidth) s.outW.length)
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth) :=
      congrArg (fun state => response (some s) msg state (point ∘ packetWire (n+L.tapeWidth) s.outW.length)
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth)) hPhi
    _ = response (some s) msg φ (report x) (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth) :=
      congrArg (fun r : Qubits s.outW.length => response (some s) msg φ r
        (point ∘ coreWire (n+L.tapeWidth) s.outW.length ∘ coreWire n L.tapeWidth)) hRawPoint
    _ = _ := congrArg (response (some s) msg φ (report x)) hCorePoint

end QSampVerif.HNTest.NativeLabel.MarkedReplyPorts

end


