-- Prove2me | Definitions.hex_f2.hex_26.Def_CVQC_StatePreparation_bc00e4110a
-- name    : CVQC_StatePreparation_bc00e4110a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T04:26:09.775561+00:00
-- url     : https://prove2.me/theorems/f2265f15-45a7-593c-a2f4-acaa0535a4d2
-- title:
--   Source Terminal Log Realization
-- statement:
--   - **Source Terminal Log Realization.** A protected tape produced by the original local circuits realizes an original verifier log. The test rows are decoded from their own raw records, and the later verifier uses the same retained labels.
--   - **Source Protected Relabel Realized.** Replace any retained tag register and its reported label while keeping the original attempted locations, computation bases, and individual test verdicts. The resulting protected log is a genuine history in the original verifier's tape and reply format.
--   - **Source Raw Log Realized.** The original raw source chronology supplies the verifier data used to replay its grouped log. Test openings recover the original encryption coins and both raw responses at their physical clocks.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceTerminalLogRealization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTerminalLogRealization.lean), [Lem_QSampVerif_NativeSourceProtectedRelabelRealized](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceProtectedRelabelRealized.lean), [Lem_QSampVerif_NativeSourceRawLogRealized](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRawLogRealized.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTerminalLogRealization.lean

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

import Definitions.hex_0a.hex_d8.Def_CVQC_StatePreparation_da3dba040f
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTerminalLogRealization


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- A protected tape produced by the original local circuits realizes
an original verifier log. The test rows are decoded from their own raw
records, and the later verifier uses the same retained labels. -/
theorem nativeSourceTerminalProtectedLog_realized
    {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap)
    (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (later : Str)
    {tape : ℕ} (record : Qubits tape) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    ∀ (live : ℕ → ℕ) (width : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
      (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape),
      let read (j : ℕ) : Qubits 9 :=
        if h : j < N then (T ⟨j,h⟩).label (record ∘ slot ⟨j,h⟩) else fun _ => false
      let log := nativeSourceProtectedLog p.modes.length N request read
      (∀ i, ∃ row : (T i).call.Report, record ∘ slot i = (T i).call.record row) →
      (∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ u v, (T i).label ((T i).call.record (e (u,v))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn u)) (List.ofFn v)) →
      ∃ w, ProtocolSourceLogRealized S p cap later log w := by
  intro N request live width T slot read log hSupport hTests
  have hRows (i : Fin N) : ∃ pair : Str × Str,
    ∀ trial, request i.val = .test trial →
      read i.val 0 = trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code)
        (.test trial) (coins i.val) pair.1) pair.2 := by
    cases hReq : request i.val with
    | prepare axes =>
      exact ⟨([],[]),fun _ h => nomatch h⟩
    | test trial =>
      obtain ⟨r,s,e,hBorn⟩ := hTests i trial hReq
      obtain ⟨row,hRow⟩ := hSupport i
      let out := e.symm row
      refine ⟨(List.ofFn out.1,List.ofFn out.2),?_⟩
      intro trial' hEq
      have hTrial : trial = trial' := RSPAttemptRequest.test.inj hEq
      subst trial'
      have hRead : read i.val 0 = (T i).label ((T i).call.record row) 0 := by
        unfold read
        rw [dif_pos i.isLt,hRow]
      exact hRead.trans (by simpa only [out,Prod.mk.eta,Equiv.apply_symm_apply] using hBorn out.1 out.2)
  choose output hOutput using hRows
  let raw (j : ℕ) := if h : j < N then output ⟨j,h⟩ else ([],[])
  apply protocolNativeProtectedSourceLog_realized p cap A hCode coins raw read later
  intro j hj hTest
  let i : Fin N := ⟨j,hj⟩
  cases hReq : request j with
  | prepare axes =>
    change sourceRequestPrepares request j = false at hTest
    simp only [sourceRequestPrepares,hReq,Bool.true_eq_false] at hTest
  | test trial =>
    have hVal := hOutput i trial hReq
    change read j 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins
      (fun k => ((raw k).1.take cap,(raw k).2.take cap)) j
    rw [hCode,nativeSourceIndexedWin_clip hPackets hCap hNine]
    rw [rspIndexedWin,show rspIndexedRequest p.calibration p.defect p.modes coins j = .test trial from hReq]
    have hRow : raw j = output i := dif_pos hj
    rw [hRow]
    exact hVal

/-- The physical terminal can read the fixed protected addresses
directly on any supported source record. -/
theorem nativeSourceTerminalPlacedLog_realized
    {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap)
    (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (later : Str)
    {tape : ℕ} (record : Qubits tape) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    ∀ (live : ℕ → ℕ) (width : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
      (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (label : ℕ → Fin 9 → Fin tape),
      (∀ i : Fin N, ∀ j, label i.val j = slot i ((T i).ports j)) →
      (∀ i, ∃ row : (T i).call.Report, record ∘ slot i = (T i).call.record row) →
      (∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ u v, (T i).label ((T i).call.record (e (u,v))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn u)) (List.ofFn v)) →
      ∃ w, ProtocolSourceLogRealized S p cap later
        (nativeSourceProtectedLog p.modes.length N request (fun i j => record (label i j))) w := by
  intro N request live width T slot label hLabel hSupport hTests
  obtain ⟨w,hReal⟩ := nativeSourceTerminalProtectedLog_realized p cap A hCode hPackets hCap hNine
    coins later record live width T slot hSupport hTests
  refine ⟨w,?_⟩
  let read (j : ℕ) : Qubits 9 :=
    if h : j < N then (T ⟨j,h⟩).label (record ∘ slot ⟨j,h⟩) else fun _ => false
  have hLog : nativeSourceProtectedLog p.modes.length N request read =
      nativeSourceProtectedLog p.modes.length N request (fun i j => record (label i j)) := by
    apply nativeSourceProtectedLog_congr
    intro i hi
    simp only [read,dif_pos hi]
    funext j
    exact congrArg record (hLabel ⟨i,hi⟩ j).symm
  exact hLog ▸ hReal

end QSampVerif.HNTest.NativeLabel

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

/-- Every realized source record gives the same literal Bell
question as its protected verifier log. -/
theorem ProtocolSourceLogRealized.fixedBellMessage {S : QFHEScheme} {p : RSPPublicSetup} {cap : ℕ}
    {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) :
    rspVerifierTagMessage p.side log = rspFixedBellRequest p.calibration p.modes.length p.defect p.side
      (rspAttemptCount p.calibration p.modes.length p.defect)
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape) := by
  let N := rspAttemptCount p.calibration p.modes.length p.defect
  let raw := history.map (fun row => row.2.take cap)
  have hLen : raw.length = 2*N := by
    unfold raw
    rw [List.length_map]
    exact h.1
  have hLog := h.2.2
  change rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape raw = log at hLog
  rw [← hLog,rspVerifierPrefixLog_eq_indexed,show raw.length/2 = N by omega]
  exact rspIndexedLog_tagMessage_eq_fixed ..

/-- Appending the literal Bell report preserves the completed source
log used by the original post-Bell program. -/
theorem ProtocolSourceLogRealized.appendBell_log {S : QFHEScheme} {p : RSPPublicSetup} [NeZero p.side]
    {cap : ℕ} {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) (message report : Str) :
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode)
      tape ((history++[(message,report)]).map (fun row => row.2.take cap)) = log := by
  let raw := history.map (fun row => row.2.take cap)
  have hLen : raw.length = 2*rspAttemptCount p.calibration p.modes.length p.defect := by
    unfold raw
    rw [List.length_map]
    exact h.1
  have hAppend := (RSPMBQCSharedReplay.frontLog_appendBell S p tape raw (report.take cap) hLen).1
  simpa only [List.map_append,List.map_singleton,raw] using hAppend.trans h.2.2

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceProtectedRelabelRealized


set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval MarkedSourcePrepass
open scoped Classical

private theorem cvqcPrivate2_rspIndexedRequest_prepares {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits) :
    sourceRequestPrepares (rspIndexedRequest C₀ d modes coins) = rspIndexedChoice C₀ modes.length d coins := by
  funext i
  unfold sourceRequestPrepares rspIndexedRequest rspAttemptRequestAtCount rspIndexedChoice
  cases rspChoosePreparation C₀ modes.length d (coins i).keep <;> simp only [if_true,if_false,Bool.false_eq_true]

private theorem cvqcPrivate2_rspIndexedRequest_relabel {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (coins : ℕ → RSPAttemptCoins S κ L bits)
    (new : ℕ → Qubits (tagSampleBits bits)) (i : ℕ) :
    let changed (j : ℕ) := {coins j with tags := new j}
    let request := rspIndexedRequest C₀ d modes coins
    rspIndexedRequest C₀ d modes changed i = match request i with
      | .test trial => .test trial
      | .prepare axes => .prepare (Fin.cons (axes 0) (sampleRSPTagAxes bits (new i))) := by
  intro changed request
  have hChoice : rspIndexedChoice C₀ modes.length d changed = rspIndexedChoice C₀ modes.length d coins := rfl
  unfold request rspIndexedRequest rspAttemptRequestAtCount
  rw [hChoice]
  by_cases h : rspChoosePreparation C₀ modes.length d (coins i).keep = true
  · simp only [show rspChoosePreparation C₀ modes.length d (changed i).keep = true from h,h,if_true]
    rfl
  · simp only [show ¬rspChoosePreparation C₀ modes.length d (changed i).keep = true from h,h]
    rfl

/-- Replace any retained tag register and its reported label while
keeping the original attempted locations, computation bases, and
individual test verdicts. The resulting protected log is a genuine
history in the original verifier's tape and reply format. -/
theorem nativeSourceProtectedRelabel_realized {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) (rows : List RSPRetainedPreparation) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let clipped (i : ℕ) := ((raw i).1.take cap,(raw i).2.take cap)
    let log := nativeSourceProtectedLog p.modes.length N request label
    let kept := rspKeptIndices (sourceRequestPrepares request) p.modes.length N
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped i) →
    rows.map RSPRetainedPreparation.attempt = kept →
    (∀ i : Fin rows.length, (rows.get i).axes 0 = sourceRequestAxes (request (rows.get i).attempt) 0) →
    ∃ w, ProtocolSourceLogRealized S p cap later {log with retained := rows.reverse} w := by
  intro N request clipped log kept hTests hRows hComputed
  have hLength : rows.length = kept.length := by rw [← hRows,List.length_map]
  let atRow (i : ℕ) (hi : i ∈ kept) : Fin rows.length :=
    ⟨kept.idxOf i,by rw [hLength]; exact List.idxOf_lt_length_of_mem hi⟩
  let newTags (i : ℕ) : Qubits (tagSampleBits p.bits) :=
    if hi : i ∈ kept then sourceDiagnosticRepresentative p.bits (fun j => (rows.get (atRow i hi)).axes j.succ)
    else (coins i).tags
  let newCoins (i : ℕ) := {coins i with tags := newTags i}
  let newLabels (i : ℕ) : Qubits 9 :=
    if hi : i ∈ kept then (rows.get (atRow i hi)).label else label i
  let newRequest := rspIndexedRequest p.calibration p.defect p.modes newCoins
  let newLog := nativeSourceProtectedLog p.modes.length N newRequest newLabels
  have hChoice : rspIndexedChoice p.calibration p.modes.length p.defect newCoins =
      rspIndexedChoice p.calibration p.modes.length p.defect coins := rfl
  have hPrep : sourceRequestPrepares newRequest = sourceRequestPrepares request := by
    rw [cvqcPrivate2_rspIndexedRequest_prepares p.calibration p.defect p.modes newCoins,
      cvqcPrivate2_rspIndexedRequest_prepares p.calibration p.defect p.modes coins,hChoice]
  have hKept (i : ℕ) (hi : i ∈ kept) : sourceRequestPrepares request i = true :=
    (List.mem_filter.mp (List.mem_of_mem_take hi)).2
  have hOff (i : ℕ) (hi : i ∉ kept) : newCoins i = coins i := by
    unfold newCoins newTags
    rw [dif_neg hi]
  have hNewTest (i : ℕ) (hi : i < N) (ht : sourceRequestPrepares newRequest i = false) :
      newLabels i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes newCoins clipped i := by
    have ht' : sourceRequestPrepares request i = false := congrFun hPrep i ▸ ht
    have hn : i ∉ kept := fun hk => Bool.false_ne_true (ht'.symm.trans (hKept i hk))
    have hr : newRequest i = request i := by
      unfold newRequest request rspIndexedRequest
      rw [hChoice,hOff i hn]
    change (if hk : i ∈ kept then (rows.get (atRow i hk)).label else label i) 0 = _
    rw [dif_neg hn]
    unfold rspIndexedWin
    rw [show rspIndexedRequest p.calibration p.defect p.modes newCoins i = request i from hr,hOff i hn]
    exact hTests i hi ht'
  have hTestRows : protectedTestIndices newRequest N = protectedTestIndices request N := by
    unfold protectedTestIndices
    rw [hPrep]
  have hVotes : (protectedTestIndices request N).map (fun i => newLabels i 0) =
      (protectedTestIndices request N).map (fun i => label i 0) := by
    apply List.map_congr_left
    intro i hi
    have hTest : (!sourceRequestPrepares request i) = true := (List.mem_filter.mp hi).2
    have hNo : i ∉ kept := by
      intro hk
      rw [hKept i hk] at hTest
      contradiction
    simp only [newLabels,dif_neg hNo]
  have hRetained : kept.map (fun i => RSPRetainedPreparation.mk i (sourceRequestAxes (newRequest i)) (newLabels i)) = rows := by
    have hNoDup : kept.Nodup := (List.nodup_range.filter _).take
    apply List.ext_getElem
    · simpa only [List.length_map] using hLength.symm
    · intro j hj hj'
      rw [List.getElem_map]
      have hIndex : (rows.get ⟨j,hj'⟩).attempt = kept[j] := by
        have h := congrArg (fun list : List ℕ => list[j]?) hRows
        simpa only [List.getElem?_map,List.getElem?_eq_getElem hj',List.getElem?_eq_getElem
          (by simpa only [List.length_map] using hj : j < kept.length),Option.map_some,Option.some.injEq,List.get_eq_getElem] using h
      let i := (rows.get ⟨j,hj'⟩).attempt
      have hi : i ∈ kept := by
        change (rows.get ⟨j,hj'⟩).attempt ∈ kept
        rw [hIndex]
        exact List.getElem_mem (by simpa only [List.length_map] using hj : j < kept.length)
      have hRow : atRow i hi = ⟨j,hj'⟩ := by
        apply Fin.ext
        change kept.idxOf (rows.get ⟨j,hj'⟩).attempt = j
        rw [hIndex,hNoDup.idxOf_getElem]
      have hAxes : sourceRequestAxes (newRequest i) = (rows.get ⟨j,hj'⟩).axes := by
        have hReq := cvqcPrivate2_rspIndexedRequest_relabel p.calibration p.defect p.modes coins newTags i
        change newRequest i = _ at hReq
        cases hOrig : request i with
        | test trial =>
          have hf := hKept i hi
          simp only [sourceRequestPrepares,hOrig,Bool.false_eq_true] at hf
        | prepare axes =>
          change newRequest i = (match request i with
            | .test trial => .test trial
            | .prepare a => .prepare (Fin.cons (a 0) (sampleRSPTagAxes p.bits (newTags i)))) at hReq
          rw [hOrig] at hReq
          have hc := hComputed ⟨j,hj'⟩
          change (rows.get ⟨j,hj'⟩).axes 0 = sourceRequestAxes (request i) 0 at hc
          rw [hOrig] at hc
          rw [hReq]
          simp only [sourceRequestAxes,newTags,dif_pos hi,hRow,sourceDiagnosticRepresentative_sample]
          funext q
          refine Fin.cases ?_ (fun u => ?_) q
          · exact hc.symm
          · rfl
      have hLabel : newLabels i = (rows.get ⟨j,hj'⟩).label := by
        simp only [newLabels,dif_pos hi,hRow]
      change RSPRetainedPreparation.mk kept[j] (sourceRequestAxes (newRequest kept[j])) (newLabels kept[j]) = rows.get ⟨j,hj'⟩
      rw [← hIndex]
      change RSPRetainedPreparation.mk i (sourceRequestAxes (newRequest i)) (newLabels i) = rows.get ⟨j,hj'⟩
      rw [hAxes,hLabel]
  have hLog : newLog = {log with retained := rows.reverse} := by
    simp only [newLog,log,nativeSourceProtectedLog,hTestRows,hVotes,hPrep,← show kept = rspKeptIndices
      (sourceRequestPrepares request) p.modes.length N from rfl,hRetained]
  rw [← hLog]
  exact protocolNativeProtectedSourceLog_realized p cap A hCode newCoins raw newLabels later hNewTest

/-- All assignments summed in the checked Bell comparison produce
realized logs with the original physical Bell command. -/
theorem nativeSourceProtectedCheckedTags_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side] (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let clipped (i : ℕ) := ((raw i).1.take cap,(raw i).2.take cap)
    let log := nativeSourceProtectedLog p.modes.length N request label
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped i) →
    ∃ w, ProtocolSourceLogRealized S p cap later (log.withCheckedTags p.side marks tags) w := by
  intro N request clipped log hTests
  let tagged := log.withCheckedTags p.side marks tags
  let rows := tagged.retained.reverse
  let kept := rspKeptIndices (sourceRequestPrepares request) p.modes.length N
  have hBase : log.retained.reverse = kept.map (fun i => ⟨i,sourceRequestAxes (request i),label i⟩) := by
    simp only [log,nativeSourceProtectedLog,List.reverse_reverse,kept]
  have hRowsLen : rows.length = log.retained.reverse.length := by
    simp only [rows,tagged,RSPAttemptLog.withCheckedTags,List.reverse_reverse,List.length_mapIdx]
  have hRow (i : ℕ) (hi : i < rows.length) :
      let j := show i < log.retained.reverse.length from hRowsLen ▸ hi
      (rows[i]'hi).attempt = (log.retained.reverse[i]'j).attempt ∧
        (rows[i]'hi).axes 0 = (log.retained.reverse[i]'j).axes 0 := by
    simp only [rows,tagged,RSPAttemptLog.withCheckedTags,List.reverse_reverse,List.getElem_mapIdx]
    exact ⟨rfl,rfl⟩
  have hAttempts : rows.map RSPRetainedPreparation.attempt = kept := by
    have hAttempts' : rows.map RSPRetainedPreparation.attempt = log.retained.reverse.map RSPRetainedPreparation.attempt := by
      apply List.ext_getElem
      · simpa only [List.length_map] using hRowsLen
      · intro i hi hj
        simp only [List.getElem_map]
        exact (hRow i (by simpa only [List.length_map] using hi)).1
    rw [hAttempts',hBase,List.map_map]
    exact List.map_id kept
  have hAxes (i : Fin rows.length) : (rows.get i).axes 0 = sourceRequestAxes (request (rows.get i).attempt) 0 := by
    obtain ⟨ha,hc⟩ := hRow i.val i.isLt
    rw [List.get_eq_getElem,ha,hc]
    simp only [hBase,List.getElem_map]
  have hLog : tagged = {log with retained := rows.reverse} := by
    simp only [tagged,RSPAttemptLog.withCheckedTags,rows,List.reverse_reverse]
  change ∃ w, ProtocolSourceLogRealized S p cap later tagged w
  rw [hLog]
  exact nativeSourceProtectedRelabel_realized p cap A hCode coins raw label later rows hTests hAttempts hAxes

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRawLogRealized


set_option autoImplicit false
set_option maxRecDepth 11200
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Classical

/-- The original raw source chronology supplies the verifier data used to
replay its grouped log. Test openings recover the original encryption
coins and both raw responses at their physical clocks. -/
theorem nativeSourceRawLog_protectedData {S : QFHEScheme} (p : RSPPublicSetup)
    (cap : ℕ) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap) (history : List NativeSourcePublicRecord)
    (rows : List (NativeSourceOpenedRow S p.security p.depth)) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    ∃ (secrets : Fin N → RSPAttemptCipherCoins S p.security p.depth) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9),
      let coins := rspSourceSectionCoins setup secrets
      let actual := rspIndexedRequest p.calibration p.defect p.modes coins
      actual = request ∧
      nativeSourceGroupedLog p.modes.length request history = nativeSourceProtectedLog p.modes.length N actual label ∧
      ∀ i < N, sourceRequestPrepares actual i = false →
        label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins
          (fun j => ((raw j).1.take cap,(raw j).2.take cap)) i := by
  intro N setup cipher request hClock hRows hValid
  let blank : NativeSourceOpenedRow S p.security p.depth := ⟨0,([],[],fun _ => false),none⟩
  let entry (i : ℕ) := rows.getD i blank
  let witness (i : ℕ) : NativeSourceRawOpening S p.security p.depth := (entry i).opening.getD (default,([],[]))
  let raw (i : ℕ) := (witness i).2
  let secrets (i : Fin N) := (witness i.val).1
  let coins := rspSourceSectionCoins setup secrets
  let label (i : ℕ) := (history.getD i ([],[],fun _ => false)).2.2
  have hLen : rows.length = N := by
    have h := congrArg List.length hClock
    simpa only [List.length_range,List.length_map] using h
  have hHistory : history.length = N := by
    rw [← hRows,List.length_map,hLen]
  have hRequest : rspIndexedRequest p.calibration p.defect p.modes coins = request :=
    rspIndexedRequest_sections p.calibration p.defect p.modes setup secrets cipher
  have hAt (i : ℕ) (hi : i < N) : (entry i).clock = i ∧ (entry i).record = history.getD i ([],[],fun _ => false) ∧ entry i ∈ rows := by
    have hiRows : i < rows.length := hLen.symm ▸ hi
    let j : Fin rows.length := ⟨i,hiRows⟩
    have hIndex : entry i = rows.get j := List.getD_eq_getElem rows blank j.isLt
    rw [hIndex]
    refine ⟨?_,?_,List.get_mem rows j⟩
    · have e := congrArg (fun ts : List ℕ => ts[i]?) hClock
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hiRows,List.getElem?_eq_getElem
        (by simpa only [List.length_range] using hi : i < (List.range N).length),List.getElem_range,
        Option.map_some,Option.some.injEq,List.get_eq_getElem] using e
    · have e := congrArg (fun ts : List NativeSourcePublicRecord => ts[i]?) hRows
      rw [List.getD_eq_getElem _ _ (hHistory.symm ▸ hi)]
      simpa only [List.getElem?_map,List.getElem?_eq_getElem hiRows,List.getElem?_eq_getElem (hHistory.symm ▸ hi),
        Option.map_some,Option.some.injEq,List.get_eq_getElem] using e
  have hWin (i : ℕ) (hi : i < N) (hTest : sourceRequestPrepares (rspIndexedRequest p.calibration p.defect p.modes coins) i = false) :
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins
        (fun j => ((raw j).1.take cap,(raw j).2.take cap)) i := by
    rw [hCode,nativeSourceIndexedWin_clip hPackets hCap hNine]
    rw [hRequest] at hTest
    obtain ⟨hc,hr,hMember⟩ := hAt i hi
    have hv := hValid (entry i) hMember
    unfold NativeSourceOpenedRow.valid at hv
    rw [hc] at hv
    cases hReq : request i with
    | prepare axes => simp only [sourceRequestPrepares,hReq,Bool.true_eq_false] at hTest
    | test trial =>
      rw [hReq,hCode] at hv
      obtain ⟨o,ho,hw⟩ := hv
      have hWitness : witness i = o := by simp only [witness,ho,Option.getD_some]
      have hCoins : coins i = rspAttemptCoinsFromSections (setup ⟨i,hi⟩) o.1 := by
        change rspSourceSectionCoins setup secrets (⟨i,hi⟩ : Fin N).val = _
        rw [rspSourceSectionCoins_fin]
        change rspAttemptCoinsFromSections (setup ⟨i,hi⟩) (witness i).1 = _
        rw [hWitness]
      unfold rspIndexedWin
      rw [hRequest,hReq,hCoins]
      change label i 0 = trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code)
        (.test trial) (rspAttemptCoinsFromSections (setup ⟨i,hi⟩) o.1) (witness i).2.1) (witness i).2.2
      rw [hWitness]
      change (history.getD i ([],[],fun _ => false)).2.2 0 = _
      rw [← hr]
      exact hw
  have hLog : nativeSourceGroupedLog p.modes.length request history =
      nativeSourceProtectedLog p.modes.length N (rspIndexedRequest p.calibration p.defect p.modes coins) label := by
    rw [nativeSourceGroupedLog_eq_protected,hHistory,hRequest]
  exact ⟨secrets,raw,label,hRequest,hLog,hWin⟩

/-- Realize every checked-label variant of a complete original raw
source history using its opened test data. -/
theorem nativeSourceRawLog_checkedTags_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side]
    (cap : ℕ) (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ cap) (hNine : 9 ≤ cap) (later : Str) (history : List NativeSourcePublicRecord)
    (rows : List (NativeSourceOpenedRow S p.security p.depth)) (marks : Finset (RSPTagVertex p.side))
    (tagged : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    ∃ w, ProtocolSourceLogRealized S p cap later
      ((nativeSourceGroupedLog p.modes.length request history).withCheckedTags p.side marks tagged) w := by
  intro N setup cipher request hClock hRows hValid
  obtain ⟨secrets,raw,label,_,hLog,hWin⟩ :=
    nativeSourceRawLog_protectedData p cap hCode hPackets hCap hNine history rows setup cipher hClock hRows hValid
  change nativeSourceGroupedLog p.modes.length request history = _ at hLog
  rw [hLog]
  exact nativeSourceProtectedCheckedTags_realized p cap A hCode (rspSourceSectionCoins setup secrets) raw label later marks tagged hWin

end QSampVerif.HNTest.NativeLabel

end


