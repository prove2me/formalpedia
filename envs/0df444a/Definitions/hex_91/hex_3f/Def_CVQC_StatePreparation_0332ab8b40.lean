-- Prove2me | Definitions.hex_91.hex_3f.Def_CVQC_StatePreparation_0332ab8b40
-- name    : CVQC_StatePreparation_0332ab8b40
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:51:40.78993+00:00
-- url     : https://prove2.me/theorems/913fc39a-6e46-58da-83bb-69ae2d19a19f
-- title:
--   RSP Realized Replacement Labels
-- statement:
--   - **RSP Realized Replacement Labels.** The continuation admits a realized history with arbitrary physically reconstructed labels, while keeping the actual positions, axes, score, and all later private randomness.
--   - **Source Post Bell Callbacks.** The same bounded-stack continuation reads every protected retained label and the genuine raw Bell reply, with the original later tape and the original prover's later responses.
--   - **Source Suffix Input Length.** The original clipped Bell report has the same encoded input length at every physical placement of the immutable header.
--   - **Source Low Family State.** The low-order signed source operator retains the original public records and memory. At every site outside a designated defect set it uses the ideal preparation, with the original tests and second replies.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPRealizedReplacementLabels](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRealizedReplacementLabels.lean), [Lem_QSampVerif_NativeSourcePostBellCallbacks](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePostBellCallbacks.lean), [Lem_QSampVerif_NativeSourceSuffixInputLength](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSuffixInputLength.lean), [Lem_QSampVerif_NativeSourceLowFamilyState](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLowFamilyState.lean), [Lem_QSampVerif_NativeSourceGroupedStoppedLow](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceGroupedStoppedLow.lean), [Lem_QSampVerif_NativeSourceLowWindowCompensator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLowWindowCompensator.lean), [Lem_QSampVerif_NativeSourceOriginalGraphAnswerAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOriginalGraphAnswerAverage.lean), [Lem_QSampVerif_NativeSourceOriginalGraphAnswerTickets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOriginalGraphAnswerTickets.lean), [Lem_QSampVerif_NativeSourceOriginalGraphSeedMaskAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOriginalGraphSeedMaskAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRealizedReplacementLabels.lean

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

import Definitions.hex_87.hex_4b.Def_CVQC_StatePreparation_7b66a60641
import Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50
import Definitions.hex_67.hex_80.Def_CVQC_Protocol_a13f9c49e3
import Definitions.hex_36.hex_45.Def_CVQC_StatePreparation_d58239e72c
import Definitions.hex_d5.hex_b0.Def_CVQC_StatePreparation_31eefb99ad
import Definitions.hex_4f.hex_d5.Def_CVQC_QuantumCircuits_d8448479f7
import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4
import Definitions.hex_16.hex_89.Def_CVQC_StatePreparation_144f7f97ee
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_22.hex_ec.Def_CVQC_GraphState_b512cd76ee
import Definitions.hex_f4.hex_7a.Def_CVQC_GraphState_3bc4625d3f


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRealizedReplacementLabels


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeMeasurement
open scoped Classical

/-- The continuation admits a realized history with arbitrary physically
reconstructed labels, while keeping the actual positions, axes, score,
and all later private randomness. -/
def rspRestoredLabels (log : RSPAttemptLog) (label : ℕ → Qubits 9) : RSPAttemptLog :=
  {log with retained := log.retained.map (fun r => {r with label := label r.attempt})}

private def cvqcPrivate1_chosenCoins {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (request : ℕ → RSPAttemptRequest)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (label : ℕ → Qubits 9) (i : ℕ) : RSPAttemptCoins S κ L bits :=
  match request i with
  | .test _ => coins i
  | .prepare axes => {coins i with keygen := A.keygen axes (label i), encrypt := A.encrypt axes (label i)}

private def cvqcPrivate1_chosenReply {S : QFHEScheme} {κ L cap : ℕ} (A : RSPPreparedSourceAdvice S κ L cap)
    (request : ℕ → RSPAttemptRequest) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9) (i : ℕ) : Str × Str :=
  match request i with
  | .test _ => raw i
  | .prepare axes => (A.report axes (label i),(raw i).2)

private theorem cvqcPrivate1_chosenCoins_eq_opaque {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (C₀ d : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (label : ℕ → Qubits 9) :
    let new := cvqcPrivate1_chosenCoins A (rspIndexedRequest C₀ d modes coins) coins label
    new = rspOpaquePreparationCoins C₀ modes.length d coins new := by
  intro new
  funext i
  unfold rspOpaquePreparationCoins
  change new i = if rspChoosePreparation C₀ modes.length d (coins i).keep then
      {coins i with keygen := (new i).keygen, encrypt := (new i).encrypt} else coins i
  unfold new cvqcPrivate1_chosenCoins rspIndexedRequest rspAttemptRequestAtCount
  by_cases h : rspChoosePreparation C₀ modes.length d (coins i).keep = true
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem cvqcPrivate1_rspIndexedLog_realized_reconstruction {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9) :
    let decode := sourceFirstDecoder sourceCircuit.code
    let request := rspIndexedRequest C₀ d modes coins
    let new := cvqcPrivate1_chosenCoins A request coins label
    let fresh := cvqcPrivate1_chosenReply A request raw label
    rspIndexedLog decode C₀ d modes new fresh N = rspRestoredLabels (rspIndexedLog decode C₀ d modes coins raw N) label := by
  intro decode request new fresh
  have hOpaque : new = rspOpaquePreparationCoins C₀ modes.length d coins new := cvqcPrivate1_chosenCoins_eq_opaque A C₀ d modes coins label
  have hC : rspIndexedChoice C₀ modes.length d new = rspIndexedChoice C₀ modes.length d coins :=
    (congrArg (rspIndexedChoice C₀ modes.length d) hOpaque).trans (rspOpaquePreparationCoins_choice C₀ modes.length d coins new)
  have hR (i : ℕ) : rspIndexedRequest C₀ d modes new i = request i :=
    (congrArg (fun qs => rspIndexedRequest C₀ d modes qs i) hOpaque).trans (rspOpaquePreparationCoins_request C₀ d modes coins new i)
  have hWin (i : ℕ) : rspIndexedWin decode C₀ d modes new fresh i = rspIndexedWin decode C₀ d modes coins raw i := by
    unfold rspIndexedWin
    rw [hR]
    cases hi : request i with
    | test trial =>
      have hc : new i = coins i := by unfold new cvqcPrivate1_chosenCoins; rw [hi]
      have hr : fresh i = raw i := by unfold fresh cvqcPrivate1_chosenReply; rw [hi]
      rw [hc,hr,show rspIndexedRequest C₀ d modes coins i = .test trial from hi]
    | prepare a => rw [show rspIndexedRequest C₀ d modes coins i = .prepare a from hi]
  let kept := rspKeptIndices (rspIndexedChoice C₀ modes.length d coins) modes.length N
  have hRet (i : ℕ) (hi : i ∈ kept) :
      rspIndexedRetained decode C₀ d modes new fresh i =
        {rspIndexedRetained decode C₀ d modes coins raw i with label := label i} := by
    have hk := (List.mem_filter.mp (List.mem_of_mem_take hi)).2
    have hPrep : ∃ axes, request i = .prepare axes := by
      unfold request rspIndexedRequest rspAttemptRequestAtCount
      change rspChoosePreparation C₀ modes.length d (coins i).keep = true at hk
      rw [hk,if_pos rfl]
      exact ⟨_,rfl⟩
    obtain ⟨axes,hPrep⟩ := hPrep
    have hc : new i = {coins i with keygen := A.keygen axes (label i), encrypt := A.encrypt axes (label i)} := by
      unfold new cvqcPrivate1_chosenCoins
      rw [hPrep]
    have hr : fresh i = (A.report axes (label i),(raw i).2) := by unfold fresh cvqcPrivate1_chosenReply; rw [hPrep]
    have hDec : rspAttemptDecode decode (.prepare axes) (new i) (fresh i).1 = List.ofFn (label i) := by
      rw [hc,hr]
      exact A.decoded axes (label i)
    unfold rspIndexedRetained
    rw [hR,hPrep,show rspIndexedRequest C₀ d modes coins i = .prepare axes from hPrep]
    dsimp only
    rw [hDec]
    congr 1
    funext j
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  unfold rspRestoredLabels rspIndexedLog
  dsimp only
  rw [hC,show rspIndexedWin decode C₀ d modes new fresh = rspIndexedWin decode C₀ d modes coins raw from funext hWin,
    List.map_reverse,List.map_map]
  congr 1
  apply congrArg List.reverse
  apply List.map_congr_left
  intro i hi
  exact hRet i hi

private theorem cvqcPrivate1_rspIndexedLog_congr_prefix {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d N : ℕ) (modes : List RSPComputationMode) (decode : RSPFirstDecoder)
    (coins chosen : ℕ → RSPAttemptCoins S κ L bits) (raw fresh : ℕ → Str × Str)
    (hc : ∀ i < N, coins i = chosen i) (hr : ∀ i < N, raw i = fresh i) :
    rspIndexedLog decode C₀ d modes coins raw N = rspIndexedLog decode C₀ d modes chosen fresh N := by
  induction N with
  | zero => simp [rspIndexedLog,rspKeptIndices]
  | succ N ih =>
    rw [rspIndexedLog_succ,rspIndexedLog_succ,ih (fun i hi => hc i (by omega)) (fun i hi => hr i (by omega)),
      hc N (by omega),hr N (by omega)]

private theorem cvqcPrivate1_rawReplyPairs {I : Type} (rows : List I) (raw : I → Str × Str) :
    rspCompletedReplies (rows.flatMap (fun i => [(raw i).1,(raw i).2])) = rows.map raw := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,rspCompletedReplies,ih,List.map_cons]

/-- Every reconstructed label history is realized in the original
verifier's raw transcript format. Its test reports and secret keys are
retained, while independent table entries realize the kept labels. -/
theorem rspReconstructedLog_realized {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (C₀ d N : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9) (later : Str)
    (hCap : ∀ i < N, (raw i).1.length ≤ cap ∧ (raw i).2.length ≤ cap) :
    ∃ tape : Str, ∃ tr : Transcript,
      tape.drop (N*rspAttemptCoinWidth S κ L bits) = later ∧ tr.length = 2*N ∧
      rspVerifierPrefixLog S κ L bits C₀ d modes (sourceFirstDecoder sourceCircuit.code) tape
          (tr.map (fun row => row.2.take cap)) =
        rspRestoredLabels (rspIndexedLog (sourceFirstDecoder sourceCircuit.code) C₀ d modes coins raw N) label := by
  let request := rspIndexedRequest C₀ d modes coins
  let replacement := cvqcPrivate1_chosenCoins A request coins label
  let new := cvqcPrivate1_chosenReply A request raw label
  let rows := List.finRange N
  let pre := (List.ofFn (fun i : Fin N => replacement i.val)).flatMap RSPAttemptCoins.rawWord
  let tape := pre++later
  let tr := rows.flatMap (fun i => [(([] : Str),(new i.val).1),([],(new i.val).2)])
  have hPre : pre.length = N*rspAttemptCoinWidth S κ L bits := by simp only [pre,rspAttemptCoins_rawWords_length,List.length_ofFn]
  have hRead (i : ℕ) (hi : i < N) : rspAttemptCoinsAt S κ L bits i tape = replacement i := by
    let cs := List.ofFn (fun j : Fin N => replacement j.val)
    let j : Fin cs.length := ⟨i,by simpa only [cs,List.length_ofFn] using hi⟩
    exact (rspAttemptCoinsAt_rawWords cs later j).trans (List.getElem_ofFn ..)
  have hLenRow (rs : List (Fin N)) : (rs.flatMap (fun i => [(([] : Str),(new i.val).1),([],(new i.val).2)])).length = 2*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  have hLen : tr.length = 2*N := (hLenRow rows).trans (congrArg (2*·) (List.length_finRange (n := N)))
  have hNew (i : Fin N) : (new i.val).1.length ≤ cap ∧ (new i.val).2.length ≤ cap := by
    have hi := hCap i.val i.isLt
    unfold new cvqcPrivate1_chosenReply
    cases h : request i.val with
    | test _ => exact hi
    | prepare axes => exact ⟨A.bounded axes (label i.val),hi.2⟩
  have hRaw : tr.map (fun row => row.2.take cap) = rows.flatMap (fun i => [(new i.val).1,(new i.val).2]) := by
    simp only [tr,List.map_flatMap]
    apply List.flatMap_congr
    intro i _
    simp only [List.map_cons,List.map_nil,List.take_of_length_le (hNew i).1,List.take_of_length_le (hNew i).2]
  have hDecode := cvqcPrivate1_rspIndexedLog_realized_reconstruction A C₀ d N modes coins raw label
  refine ⟨tape,tr,?_,hLen,?_⟩
  · change (pre++later).drop (N*rspAttemptCoinWidth S κ L bits) = later
    calc
      _ = (pre++later).drop pre.length := congrArg (fun n => (pre++later).drop n) hPre.symm
      _ = _ := List.drop_left
  rw [rspVerifierPrefixLog_eq_indexed,show (tr.map (fun row => row.2.take cap)).length/2 = N by simp only [List.length_map,hLen]; omega]
  rw [hRaw,cvqcPrivate1_rawReplyPairs rows (fun i => new i.val)]
  refine (cvqcPrivate1_rspIndexedLog_congr_prefix C₀ d N modes (sourceFirstDecoder sourceCircuit.code)
    (fun j => rspAttemptCoinsAt S κ L bits j tape) replacement _ new hRead ?_).trans hDecode
  intro i hi
  change (rows.map (fun j => new j.val)).getD i ([],[]) = new i
  have hi' : i < (rows.map (fun j => new j.val)).length := by simpa only [rows,List.length_map,List.length_finRange] using hi
  rw [List.getD_eq_getElem _ _ hi',List.getElem_map]
  change new (getElem (List.finRange N) i (by simpa only [List.length_finRange] using hi)).val = new i
  rw [List.getElem_finRange]
  rfl

/-- The exact grouped continuation recognises every reconstructed
label branch in the original verifier's clock and tape format. -/
theorem protocolReconstructedSourceLog_realized {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let original := rspIndexedLog (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins raw N
    (∀ i < N, (raw i).1.length ≤ cap ∧ (raw i).2.length ≤ cap) →
    ∃ w, ProtocolSourceLogRealized S p cap later (rspRestoredLabels original label) w := by
  intro N original hCap
  obtain ⟨tape,tr,hTape,hTr,hLog⟩ := rspReconstructedLog_realized A p.calibration p.defect N p.modes
    coins raw label later hCap
  refine ⟨(tape,tr),hTr,hTape,?_⟩
  change rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode)
    tape (tr.map (fun row => row.2.take cap)) = rspRestoredLabels
      (rspIndexedLog (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins raw N) label
  rw [hCode]
  exact hLog

/-- Appending the actual Bell reply to a realizing source history tests
exactly the score and reconstructed-label parities of its grouped log. -/
theorem rspVerifierAccepted_append_completedBell (S : QFHEScheme) (κ L bits C₀ d r : ℕ) [NeZero r]
    (modes : List RSPComputationMode) (decode : RSPFirstDecoder) (tape : Str) (raw : List Str) (bell : Str) :
    let N := rspAttemptCount C₀ modes.length d
    let log := rspVerifierPrefixLog S κ L bits C₀ d modes decode tape raw
    raw.length = 2*N →
    rspVerifierAccepted S κ L bits C₀ d r modes decode tape (raw++[bell]) =
      (rspAttemptChecks C₀ d modes.length log && rspTagReplyAccepted r log bell) := by
  intro N log hLen
  have hTake : (raw++[bell]).take (2*N) = raw := by rw [← hLen,List.take_append_length]
  have hBell : (raw++[bell]).getD (2*N) [] = bell := by
    rw [← hLen,List.getD_eq_getElem?_getD,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hRows : (raw++[bell]).length = 2*N+1 := by simp only [List.length_append,hLen,List.length_singleton]
  unfold rspVerifierAccepted
  change (decide ((raw++[bell]).length = 2*N+1) &&
    rspAttemptChecks C₀ d modes.length (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N))) &&
    rspTagReplyAccepted r (rspVerifierPrefixLog S κ L bits C₀ d modes decode tape ((raw++[bell]).take (2*N)))
      ((raw++[bell]).getD (2*N) [])) = _
  simp only [hRows,decide_true,Bool.true_and,hTake,hBell]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePostBellCallbacks


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeTapeTemplate NativeMeasurement

/-- The same bounded-stack continuation reads every protected retained
label and the genuine raw Bell reply, with the original later tape and
the original prover's later responses. -/
noncomputable def nativeSourcePostBellData {S : QFHEScheme} {κ L bits cap tape : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str)
    (K N : ℕ) (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (bell : Template tape) :
    SyntheticSuffixData tape :=
  ⟨x,later,A.attemptRow seed,A.attemptPadding seed (N-K),cap,nativeSourceRetainedHeader K N request label,bell⟩

/-- A fixed pair of polynomial-time machines evaluates the actual
verifier on the protected synthetic history. Its record format is
exactly the one built from the source circuit and the Bell round. -/
theorem nativeSourcePostBellData_callbacks (V : ClassicalVerifier) (hV : V.IsPPT) :
    ∃ send clipped finish normalized : Str → Str,
      PolyTimeComputable clipped ∧ PolyTimeComputable normalized ∧
      (∀ (cap : ℕ) (request : Str), clipped (tup [unary cap,request]) = (send request).take cap) ∧
      (∀ request, normalized request = encOpt (targetVerifierOption (finish request))) ∧
      ∀ {S : QFHEScheme} {κ L bits cap tape : ℕ}
        (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str)
        (K N : ℕ) (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin tape) (bell : Template tape)
        (a : Qubits tape) (tail : Transcript),
        let data := nativeSourcePostBellData A seed x later K N request label bell
        let log := nativeSourceProtectedLog K N request (fun i j => a (label i j))
        let rows := (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label)++
          A.attemptPadding seed (N-K)
        let view := rspSyntheticView x later rows (instantiate a bell)
          (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap])))
        let right := protectedInitialRecord data.measured data.bell a
        data.terminalDecision finish (right++tail) = V.output view ∧
          syntheticReplayNext send data.common data.later data.row data.padding data.messageCap (right++tail) =
            (V.next view).take cap := by
  obtain ⟨send,finish,hSend,hFinish,hCallbacks⟩ := rspProtectedSyntheticCallbacks_polytime V hV
  obtain ⟨clipped,hClipped,hClip⟩ := clippedCallback_polytime hSend
  let normalized := (fun w => encOpt (targetVerifierOption w)) ∘ finish
  refine ⟨send,clipped,finish,normalized,hClipped,targetVerifierOption_polytime.comp hFinish,hClip,fun _ => rfl,?_⟩
  intro S κ L bits cap tape A seed x later K N request label bell a tail data log rows view right
  let encodedTail := tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap]))
  let msg := rspProtectedSyntheticRequest x later data.row log.retained.reverse data.padding (instantiate a bell) encodedTail
  have hRight : right = [(tup (log.retained.reverse.map rspProtectedPreparationWord),instantiate a bell)] := by
    change [(instantiate a (nativeSourceRetainedHeader K N request label),instantiate a bell)] = _
    rw [nativeSourceRetainedHeader_instantiate]
  have hMessage : rspProtectedSyntheticReplayRequest data.common data.later data.row data.padding data.messageCap (right++tail) = msg := by
    rw [hRight]
    rfl
  have hCallbacksAt := hCallbacks x later (A.attemptRow seed) log.retained.reverse (A.attemptPadding seed (N-K))
    (instantiate a bell) encodedTail
  change send msg = V.next view ∧ finish msg = encOpt (V.output view) at hCallbacksAt
  constructor
  · unfold SyntheticSuffixData.terminalDecision
    rw [hMessage,hCallbacksAt.2,targetVerifierOption_encOpt]
  · unfold syntheticReplayNext
    rw [hMessage,hCallbacksAt.1]
    rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSuffixInputLength


set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate SyntheticSuffixData AdaptiveArena UnaryTupleArithmetic
open scoped Classical

/-- The original clipped Bell report has the same encoded input length
at every physical placement of the immutable header. -/
noncomputable def nativeSourceSuffixInputLength {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (r : ℕ) : ℕ :=
  let data := nativeSourcePostBellData A seed x later K N request
    (fun _ _ => (0 : Fin 1)) (literal (List.replicate (min r cap) false))
  (data.stageInput Q 0).length

private theorem cvqcPrivate3_nativeSourceSuffixInputLength_word {S : QFHEScheme} {κ L bits cap tape r : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (label : ℕ → Fin 9 → Fin tape) (bell : Template tape)
    (hBell : instantiate (fun _ => false) bell = List.replicate (min r cap) false) :
    let log := nativeSourceProtectedLog K N request (fun _ _ => false)
    let input := rspProtectedSyntheticRequest x later (A.attemptRow seed) log.retained.reverse
      (A.attemptPadding seed (N-K)) (List.replicate (min r cap) false) []
    ((nativeSourcePostBellData A seed x later K N request label bell).stageInput Q 0).length =
      (tup [unary cap,input]).length := by
  intro log input
  let data := nativeSourcePostBellData A seed x later K N request label bell
  let a : Qubits (recordWidth Q tape) := fun _ => false
  have hRead : instantiate a (data.stageInput Q 0) = tup [unary cap,input] := by
    rw [SyntheticSuffixData.stageInput]
    simp only [instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,
      instantiate_rspProtectedSyntheticRequestTemplate_word,instantiate_liftSyntheticTemplate,
      data,nativeSourcePostBellData]
    rw [nativeSourceRetainedHeader_instantiate]
    change tup [unary cap,rspProtectedSyntheticRequestWord x later (A.attemptRow seed)
      (tup (log.retained.reverse.map rspProtectedPreparationWord)) (A.attemptPadding seed (N-K))
      (instantiate (fun _ => false) bell) []] = tup [unary cap,input]
    rw [hBell]
    rfl
  exact (List.length_map _).symm.trans (congrArg List.length hRead)

theorem nativeSourceSuffixInputLength_eq {S : QFHEScheme} {κ L bits cap tape r : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (ports : ℕ → Fin 9 → Fin tape) (dst : Fin r ↪ Fin tape) :
    ((nativeSourcePostBellData A seed x later K N request ports (nativeSourceBellRawTemplate dst cap)).stageInput Q 0).length =
      nativeSourceSuffixInputLength A seed x later K N request Q r := by
  let raw := List.replicate (min r cap) false
  have hRaw : instantiate (fun _ => false) (nativeSourceBellRawTemplate dst cap) = raw := by
    unfold nativeSourceBellRawTemplate instantiate
    simp only [List.map_take,List.map_ofFn,Function.comp_def,Sum.elim_inr]
    rw [List.ofFn_const,List.take_replicate]
    exact congrArg (fun m => List.replicate m false) (min_comm cap r)
  exact (cvqcPrivate3_nativeSourceSuffixInputLength_word A seed x later K N request Q ports _ hRaw).trans
    (cvqcPrivate3_nativeSourceSuffixInputLength_word A seed x later K N request Q (fun _ _ => (0 : Fin 1)) (literal raw)
      (instantiate_literal _ _)).symm

/-- The terminal's immutable input is polynomial in the original
coin width, message cap, later tape, and number of source attempts. -/
theorem nativeSourceSuffixInputLength_le {S : QFHEScheme} {κ L bits cap : ℕ}
    (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits) (x later : Str) (K N : ℕ)
    (request : ℕ → RSPAttemptRequest) (Q : Prover) (r : ℕ) :
    let row := rspAttemptCoinWidth S κ L bits+cap
    nativeSourceSuffixInputLength A seed x later K N request Q r ≤
      2*cap+4*(x.length+later.length+2*((5^9*2^9)*(4*row+5))+1+163*K+(4*row+5)*N+cap)+14 := by
  intro row
  let log := nativeSourceProtectedLog K N request (fun _ _ => false)
  let padding := A.attemptPadding seed (N-K)
  let raw := List.replicate (min r cap) false
  let word := rspProtectedSyntheticRequest x later (A.attemptRow seed) log.retained.reverse padding raw []
  have hRow (axes : SourceAxisRequest) (label : Qubits 9) :
      (A.attemptRow seed axes label).1.length+(A.attemptRow seed axes label).2.length ≤ row := by
    unfold RSPPreparedSourceAdvice.attemptRow row
    simp only [RSPAttemptCoins.rawWord_length]
    exact Nat.add_le_add_left (A.bounded axes label) _
  have hPad : ∀ z ∈ padding, z.1.length+z.2.length ≤ row := by
    intro z hz
    unfold padding RSPPreparedSourceAdvice.attemptPadding at hz
    rw [List.eq_of_mem_replicate hz]
    exact hRow _ _
  have hSize := rspProtectedSyntheticRequest_length_le x later (A.attemptRow seed)
    log.retained.reverse padding raw [] row hRow hPad
  have hKept : log.retained.reverse.length ≤ K := by
    simp only [log,nativeSourceProtectedLog,List.reverse_reverse,List.length_map,rspKeptIndices_count]
    exact Nat.min_le_left _ _
  have hCount : padding.length ≤ N := by
    simp only [padding,RSPPreparedSourceAdvice.attemptPadding,List.length_replicate,Nat.sub_le]
  have hKeepCost := Nat.mul_le_mul_left 163 hKept
  have hPadCost := Nat.mul_le_mul_left (4*row+5) hCount
  have hRaw : raw.length ≤ cap := by simp only [raw,List.length_replicate,Nat.min_le_right]
  have hWord : word.length ≤
      2*(x.length+later.length+2*((5^9*2^9)*(4*row+5))+1+163*K+(4*row+5)*N+cap)+6 := by
    change word.length ≤ _ at hSize
    simp only [List.length_nil,Nat.add_zero] at hSize
    omega
  have hInput : nativeSourceSuffixInputLength A seed x later K N request Q r = (tup [unary cap,word]).length :=
    cvqcPrivate3_nativeSourceSuffixInputLength_word A seed x later K N request Q (fun _ _ => (0 : Fin 1)) (literal raw)
      (instantiate_literal _ _)
  rw [hInput]
  simp only [tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,selfDelim_length,
    unary,List.length_replicate]
  omega

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLowFamilyState


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix

/-- The low-order signed source operator retains the original public
records and memory. At every site outside a designated defect set it
uses the ideal preparation, with the original tests and second replies. -/
noncomputable def nativeSourceLowFamilyState (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (windows : RSPKeepWindows)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (d : ℕ) :
    NativeSourcePublicState P.n windows.before.length :=
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let ideal (i : Fin windows.before.length) := nativeSourcePublicTransform S κ L first next
    (fun j h => {choose j h with ideal := true}) i.val
  let compose := nativeSourceOriginalWindows P S κ L ρ windows anchor decode request
  ∑ A ∈ (Finset.univ : Finset (Fin windows.before.length)).powerset.filter (fun A => A.card < d),
    ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
      compose (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (f ⟨i,h⟩)
        else ideal i)

/-- Observe the exact same low-order operator for every downstream test.
Each test sees precisely the low term of the original stopped switch. -/
theorem nativeSourceLowFamilyState_observable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (d : ℕ)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] Y) :
    let K := windows.before.length
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let outside (A : Finset (Fin K)) (i : Fin K) :=
      if decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
      then nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
      else nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    finish (nativeSourceLowFamilyState P S κ L ρ windows anchor decode request choose d) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powerset.filter (fun A => A.card < d),
        ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
          F (fun i => if h : i ∈ A then nativeSourceFamilyTransform S κ L first next choose i.val (f ⟨i,h⟩)
            else outside A i) := by
  intro K first next F outside
  simp only [nativeSourceLowFamilyState,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro A hA
  have hLow := (Finset.mem_filter.mp hA).2
  simp only [outside,hLow,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceGroupedStoppedLow


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] protocolGroupedSourceEffect nativeSourceOriginalWindows nativeSourceOriginalWindowsComplex

/-- Subtract the signed high part before bounding the ciphertext
switching error. This keeps its sign when averaging the original setup. -/
theorem nativeSourceGroupedStoppedLow_compensated_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (V : ClassicalVerifier) (p : RSPPublicSetup) (x later : Str) (width : ℕ)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (D : QDistinguisher)
    (d : ℕ) (bound : ℝ) (hNonneg : 0 ≤ bound) :
    let N := windows.before.length
    let effect (records : List NativeSourcePublicRecord) := protocolGroupedSourceEffect S p V x P
      (fun s => nativeOutputWord width (some s)) (fun i => D.accept (some (nativeOutputBits width i))) later (log records)
    let finish := nativeSourceHistoryObservable P.n N effect
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let F₁ := (nativeSourceHistoryObservableComplex P.n N effect).compMultilinearMap
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let R₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
    let phase (i : Fin N) := nativeSourcePolarizedTransformComplex S κ L first next choose i.val
    let residual (i : Fin N) := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let realOutside (A : Finset (Fin N)) (i : Fin N) := decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
    let outside A (i : Fin N) := if realOutside A i then R i else I i
    let outside₁ A (i : Fin N) := if realOutside A i then R₁ i else I₁ i
    let low := (Finset.univ : Finset (Fin N)).powerset.filter (fun A => A.card < d)
    let high := (Finset.univ : Finset (Fin N)).powersetCard d
    let switched (A : Finset (Fin N)) := ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
      F (fun i => if h : i ∈ A then family i (f ⟨i,h⟩) else outside A i)
    let Y := protocolNativeGroupedReadout S p V x P N width later log
      (nativeSourceLowFamilyState P S κ L ρ windows anchor decode request choose d)
    (∀ A ∈ low ∪ high, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → SourcePhysicalPhaseMode,
      ‖F₁ (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (R₁ j) (I₁ j) (phase j) (mode ⟨j,h⟩)
        else Function.update (outside₁ A) i (residual i) j)‖ ≤ bound) →
    |F R - acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)) -
      ∑ A ∈ high, switched A| ≤
      (∑ j ∈ Finset.range d, (N.choose j : ℝ)*(j : ℝ)*(252 : ℝ)^(j-1)*bound) +
        (N.choose d : ℝ)*(d : ℝ)*(252 : ℝ)^(d-1)*bound := by
  intro N effect finish F F₁ first next choose R I R₁ I₁ family phase residual realOutside outside outside₁ low high switched Y hTest
  let charge (A : Finset (Fin N)) := ∑ _ ∈ A, (252 : ℝ)^(A.card-1)*bound
  have hSeparate : Disjoint low high := by
    apply Finset.disjoint_left.mpr
    intro A ha hb
    have hlt := (Finset.mem_filter.mp ha).2
    have he := (Finset.mem_powersetCard.mp hb).2
    omega
  have hLow (A : Finset (Fin N)) (h : A ∈ low) : outside A = I := by
    funext j
    have hlt := (Finset.mem_filter.mp h).2
    simp only [outside,realOutside,hlt,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  have hStopped (A : Finset (Fin N)) :
      stoppedDefectInput Finset.univ A d R I (fun i => R i-I i) = A.piecewise (fun i => R i-I i) (outside A) := by
    funext i
    unfold stoppedDefectInput Finset.piecewise outside realOutside
    simp only [Finset.mem_univ,true_and]
    by_cases h : i ∈ A
    · simp only [h,if_pos]
    · by_cases hr : A.card < d ∨ ∃ j ∈ A, i < j <;>
        simp only [h,hr,if_false,not_true_eq_false,not_false_eq_true,decide_false,decide_true,Bool.false_eq_true,if_true]
  have hExpansion : F R = ∑ A ∈ low ∪ high, F (A.piecewise (fun i => R i-I i) (outside A)) := by
    have h := nativeSourceOriginalWindows_expansion P S κ L ρ windows anchor decode request reference axes finish d
    change F R = (∑ A ∈ low, F (A.piecewise (fun i => R i-I i) I)) +
      ∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I (fun i => R i-I i)) at h
    have hLeft : (∑ A ∈ low, F (A.piecewise (fun i => R i-I i) I)) =
        ∑ A ∈ low, F (A.piecewise (fun i => R i-I i) (outside A)) :=
      Finset.sum_congr rfl (fun A hA => congrArg (fun T => F (A.piecewise (fun i => R i-I i) T)) (hLow A hA).symm)
    have hRight : (∑ A ∈ high, F (stoppedDefectInput Finset.univ A d R I (fun i => R i-I i))) =
        ∑ A ∈ high, F (A.piecewise (fun i => R i-I i) (outside A)) :=
      Finset.sum_congr rfl (fun A _ => congrArg F (hStopped A))
    exact h.trans ((congrArg₂ (·+·) hLeft hRight).trans (Finset.sum_union hSeparate).symm)
  have hSignal : acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re)) = ∑ A ∈ low, switched A := by
    unfold Y
    rw [acceptedExpectation_protocolNativeGroupedReadout S p V x P N width later log _ D]
    exact nativeSourceLowFamilyState_observable P S κ L ρ windows anchor decode request choose d finish
  have hSwitch : |(∑ A ∈ low ∪ high, F (A.piecewise (fun i => R i-I i) (outside A))) -
      ∑ A ∈ low ∪ high, switched A| ≤ ∑ A ∈ low ∪ high, charge A :=
    nativeSourceWindows_familySwitch_phased_abs_le P S κ L ρ windows anchor decode request reference axes
      (low ∪ high) realOutside (fun _ => effect) bound hNonneg hTest
  rw [← hExpansion,Finset.sum_union hSeparate,Finset.sum_union hSeparate] at hSwitch
  have hLowBudget := sourceSwitchBudget_low_any N d 252 bound
  have hHighBudget := sourceSwitchBudget_high N d 252 bound
  change (∑ A ∈ low, charge A) = _ at hLowBudget
  change (∑ A ∈ high, charge A) = _ at hHighBudget
  rw [hLowBudget,hHighBudget] at hSwitch
  rw [hSignal,sub_sub]
  exact hSwitch

/-- The actual grouped terminal test of the original source is close
to the same low-order finite output for every distinguisher, using
the physical phased ciphertext tests and the high-order bound. -/
theorem nativeSourceGroupedStoppedLow_abs_le
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (V : ClassicalVerifier) (p : RSPPublicSetup) (x later : Str) (width : ℕ)
    (log : List NativeSourcePublicRecord → RSPAttemptLog) (D : QDistinguisher)
    (d : ℕ) (bound highBound : ℝ) (hNonneg : 0 ≤ bound) :
    let N := windows.before.length
    let effect (records : List NativeSourcePublicRecord) := protocolGroupedSourceEffect S p V x P
      (fun s => nativeOutputWord width (some s)) (fun i => D.accept (some (nativeOutputBits width i))) later (log records)
    let finish := nativeSourceHistoryObservable P.n N effect
    let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request)
    let F₁ := (nativeSourceHistoryObservableComplex P.n N effect).compMultilinearMap
      (nativeSourceOriginalWindowsComplex P S κ L ρ windows anchor decode request)
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    let R (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let R₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := false}) i.val
    let I₁ (i : Fin N) := nativeSourcePublicTransformComplex S κ L first next (fun j h => {choose j h with ideal := true}) i.val
    let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
    let phase (i : Fin N) := nativeSourcePolarizedTransformComplex S κ L first next choose i.val
    let residual (i : Fin N) := nativeSourceResidualTransformComplex S κ L first next choose i.val
    let realOutside (A : Finset (Fin N)) (i : Fin N) := decide (¬(A.card < d ∨ ∃ j ∈ A, i < j))
    let outside A (i : Fin N) := if realOutside A i then R i else I i
    let outside₁ A (i : Fin N) := if realOutside A i then R₁ i else I₁ i
    let low := (Finset.univ : Finset (Fin N)).powerset.filter (fun A => A.card < d)
    let high := (Finset.univ : Finset (Fin N)).powersetCard d
    let switched (A : Finset (Fin N)) := ∑ f : ↥A → SourceDefectFamily, (∏ i : ↥A, sourceDefectCoefficient (f i)) •
      F (fun i => if h : i ∈ A then family i (f ⟨i,h⟩) else outside A i)
    let Y := protocolNativeGroupedReadout S p V x P N width later log
      (nativeSourceLowFamilyState P S κ L ρ windows anchor decode request choose d)
    (∀ A ∈ low ∪ high, ∀ i ∈ A, ∀ mode : ↥(A.erase i) → SourcePhysicalPhaseMode,
      ‖F₁ (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (R₁ j) (I₁ j) (phase j) (mode ⟨j,h⟩)
        else Function.update (outside₁ A) i (residual i) j)‖ ≤ bound) →
    |∑ A ∈ high, switched A| ≤ highBound →
    |F R - acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re))| ≤
      ((∑ j ∈ Finset.range d, (N.choose j : ℝ)*(j : ℝ)*(252 : ℝ)^(j-1)*bound) +
        (N.choose d : ℝ)*(d : ℝ)*(252 : ℝ)^(d-1)*bound)+highBound := by
  intro N effect finish F F₁ first next choose R I R₁ I₁ family phase residual realOutside outside outside₁ low high switched Y hTest hHigh
  have hSwitch := nativeSourceGroupedStoppedLow_compensated_abs_le P S κ L ρ windows anchor decode request reference axes V p x later
    width log D d bound hNonneg hTest
  let compare := F R - acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun o => (Y o).re))
  let highPart := ∑ A ∈ high, switched A
  change |compare| ≤ _
  rw [show compare = (compare-highPart)+highPart by ring]
  exact (abs_add_le _ _).trans (add_le_add hSwitch hHigh)

/-- Average the switching error and retain the signed high contribution
on the same original setup distribution. -/
theorem nativeSourceCompensatedAverage_abs_le {T : Type*} [Fintype T]
    (weight actual model high budget : T → ℝ) (hWeight : ∀ t, 0 ≤ weight t)
    (H : ℝ) (hSwitch : ∀ t, |actual t - model t - high t| ≤ budget t)
    (hHigh : |∑ t, weight t * high t| ≤ H) :
    |∑ t, weight t * (actual t - model t)| ≤ (∑ t, weight t * budget t) + H := by
  have hSplit : (∑ t, weight t * (actual t - model t)) =
      (∑ t, weight t * (actual t - model t - high t)) + ∑ t, weight t * high t := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [hSplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ hHigh)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  rw [abs_mul,abs_of_nonneg (hWeight t)]
  exact mul_le_mul_of_nonneg_left (hSwitch t) (hWeight t)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLowWindowCompensator


set_option autoImplicit false
set_option maxRecDepth 10800
set_option maxHeartbeats 3800000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix

/-- Index a canonical low marked set by the vertices at the retained
physical attempt positions. This is the original graph mark set and
uses exactly the canonical family on each retained slot. -/
theorem nativeSourceLowCanonicalGraphFamily {r N K d : ℕ} [NeZero r]
    (pick : ℕ → Bool) (hK : K = r*r) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (T : Finset (Fin K)) (hT : T.card < d) (f : ↥T → SourceDefectFamily) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let hCount := hLen.trans hK.symm
    let vertex := (rspTagVertexOrder r).trans (finCongr hK.symm)
    let marks := T.map vertex.symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast hCount i ∈ T then some (f ⟨Fin.cast hCount i,h⟩) else none
    marks.card = T.card ∧
    (∀ i, (family i).isSome = true ↔ order.symm i ∈ marks) ∧
    (∀ i, (family i).elim (.inl true) Sum.inr = nativeSourceCanonicalMode d T f (Fin.cast hCount i)) := by
  intro windows order hCount vertex marks family
  refine ⟨Finset.card_map _,?_,?_⟩
  · intro i
    have hRank : vertex (order.symm i) = Fin.cast hCount i := by
      have h := order.apply_symm_apply i
      apply Fin.ext
      change (order (order.symm i)).val = i.val
      exact congrArg (fun j : Fin windows.before.length => j.val) h
    rw [show order.symm i ∈ marks ↔ vertex (order.symm i) ∈ T from Finset.mem_map_equiv (f := vertex.symm)]
    rw [hRank]
    unfold family
    split <;> simp_all
  · intro i
    unfold family nativeSourceCanonicalMode
    rw [if_neg hT.ne]
    split <;> rfl

private theorem cvqcPrivate6_sum_lowSourceMarks {K d : ℕ} (hd : d ≤ K+1)
    (v : Finset (Fin K) → ℝ) :
    (∑ T ∈ (Finset.univ : Finset (Fin K)).powerset.filter (fun T => T.card < d), v T) =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, v T := by
  rw [Finset.sum_filter,Finset.sum_powerset]
  have hSum (j : ℕ) :
      (∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, if T.card < d then v T else 0) =
        if j < d then ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, v T else 0 := by
    have hCard (T : Finset (Fin K)) (h : T ∈ (Finset.univ : Finset (Fin K)).powersetCard j) :
        T.card = j := (Finset.mem_powersetCard.mp h).2
    calc
      _ = ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, if j < d then v T else 0 :=
        Finset.sum_congr rfl fun T h => by rw [hCard T h]
      _ = _ := by split <;> simp_all
  simp only [Finset.card_univ,Fintype.card_fin,hSum]
  rw [← Finset.sum_filter]
  congr 1
  ext j
  simp only [Finset.mem_filter,Finset.mem_range]
  omega

/-- Below the cutoff, the switched multilinear state is the sum of
the actual paired densities with precisely the selected canonical
families and ideal unmarked slots. -/
theorem nativeSourceLowFamilyState_eq_paired (P : Prover) (S : QFHEScheme) (κ L d K : ℕ)
    (windows : RSPKeepWindows) (hLen : windows.before.length = K) (hd : d ≤ K+1)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) (ψ : QState P.n) :
    let N := windows.before.length
    let finish := nativeSourceHistoryObservable P.n N effect
    finish (nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request choose d) =
      ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin K)).powersetCard j, ∑ f : ↥T → SourceDefectFamily,
        (∏ i : ↥T, sourceDefectCoefficient (f i)) *
          finish (nativeSourcePairedDensity P.n N (nativeSourceMarkedPairWindows P S κ L windows anchor decode request choose ψ ψ
            (fun i => nativeSourceCanonicalMode d T f (Fin.cast hLen i)))) := by
  subst K
  intro N finish
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let compose := nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
  let F := finish.compMultilinearMap compose
  let ideal (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
  let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
  let v (T : Finset (Fin N)) := ∑ f : ↥T → SourceDefectFamily,
    (∏ i : ↥T, sourceDefectCoefficient (f i)) * F (fun i => if h : i ∈ T then family i (f ⟨i,h⟩) else ideal i)
  calc
    _ = ∑ T ∈ (Finset.univ : Finset (Fin N)).powerset.filter (fun T => T.card < d), v T := by
      simp only [nativeSourceLowFamilyState,map_sum,map_smul,smul_eq_mul,v]
      rfl
    _ = ∑ j ∈ Finset.range d, ∑ T ∈ (Finset.univ : Finset (Fin N)).powersetCard j, v T :=
      cvqcPrivate6_sum_lowSourceMarks hd v
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j hj
      apply Finset.sum_congr rfl
      intro T hT
      apply Finset.sum_congr rfl
      intro f _
      let mode (i : Fin N) := nativeSourceCanonicalMode d T f i
      have hLess : T.card < d := ((Finset.mem_powersetCard.mp hT).2).trans_lt (Finset.mem_range.mp hj)
      have h := nativeSourceMarkedPairWindows_density P S κ L windows anchor decode request choose ψ ψ mode
      refine congrArg (fun z : ℝ => (∏ i : ↥T, sourceDefectCoefficient (f i)) * z) ?_
      have he : (fun i : Fin N => if hi : i ∈ T then family i (f ⟨i,hi⟩) else ideal i) =
        fun i => match mode i with
          | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := b}) i.val
          | .inr f => family i f := by
        funext i
        unfold mode nativeSourceCanonicalMode
        rw [if_neg hLess.ne]
        split <;> rfl
      exact (congrArg F he).trans (congrArg finish h.symm)

/-- When the original clock retains too few preparations, the whole
switched low-source state has zero payoff in the literal verifier. -/
theorem nativeSourceLowFamilyState_shortage {S : QFHEScheme} {κ L bits : ℕ}
    (P : Prover) (C₀ d rounds : ℕ) (modes : List RSPComputationMode)
    (coins : ℕ → RSPAttemptCoins S κ L bits) (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice) (ψ : QState P.n)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let K := modes.length
    let pick := rspIndexedChoice C₀ K d coins
    let windows := rspSourceKeepWindows pick K rounds
    let N := windows.before.length
    let request := rspIndexedRequest C₀ d modes coins
    N ≠ K →
    (∀ h, rspAttemptChecks C₀ d K (nativeSourceGroupedLog K request h) = false → effect h = 0) →
    nativeSourceHistoryObservable P.n N effect
      (nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode
        (fun i _ => request i) choose d) = 0 := by
  intro K pick windows N request hShort hReject
  let finish := nativeSourceHistoryObservable P.n N effect
  let F := finish.compMultilinearMap (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ))
    windows anchor decode (fun i _ => request i))
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let ideal (i : Fin N) := nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := true}) i.val
  let family (i : Fin N) := nativeSourceFamilyTransform S κ L first next choose i.val
  change finish (nativeSourceLowFamilyState P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode
    (fun i _ => request i) choose d) = 0
  rw [nativeSourceLowFamilyState_observable]
  apply Finset.sum_eq_zero
  intro T hT
  apply Finset.sum_eq_zero
  intro f _
  let mode (i : Fin N) := if hi : i ∈ T then Sum.inr (f ⟨i,hi⟩) else Sum.inl true
  have hZero := nativeSourcePairedWindowObservable_shortage P C₀ d rounds modes coins decode anchor choose ψ ψ effect
    mode hShort hReject
  have hPair := nativeSourceMarkedPairWindows_density P S κ L windows anchor decode (fun i _ => request i) choose ψ ψ mode
  have hMap : (fun i : Fin N => if hi : i ∈ T then family i (f ⟨i,hi⟩) else ideal i) =
    fun i => match mode i with
      | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => {choose j h with ideal := b}) i.val
      | .inr f => family i f := by
    funext i
    unfold mode
    split <;> rfl
  have hDone : F (fun i => if hi : i ∈ T then family i (f ⟨i,hi⟩) else ideal i) = 0 :=
    (congrArg F hMap).trans ((congrArg finish hPair.symm).trans hZero)
  have hLess := (Finset.mem_filter.mp hT).2
  simp only [hLess,true_or,not_true_eq_false,decide_false,Bool.false_eq_true,if_false]
  rw [hDone,smul_zero]

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAnswerAverage


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

noncomputable section

/-- The original graph uses the first source addresses in chronological
order. The free first replies split at the end of this prefix, keeping
marked replies in the separate original raw record. -/
def nativeSourceOriginalGraphPristineAnswerEquiv {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    (NativeSourcePristineSite r marks → Bool) ≃
      ({i : Fin m // addr (.inl i) ∉ marks} → Bool) × ({j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool) := by
  intro addr
  let source := addr.subtypeEquivOfSubtype (p := fun v => v ∉ marks)
  let split := source.symm.trans (Equiv.subtypeSum (p := fun v => addr v ∉ marks))
  exact (Equiv.arrowCongr split (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)

theorem nativeSourceOriginalGraphPristineAnswerEquiv_active {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (word : NativeSourcePristineSite r marks → Bool)
    (i : {i : Fin m // nativeSourceGraphPrefixAddresses hFit (.inl i) ∉ marks}) :
    (nativeSourceOriginalGraphPristineAnswerEquiv hFit marks word).1 i =
      word ⟨nativeSourceGraphPrefixAddresses hFit (.inl i.val),i.property⟩ := rfl

theorem nativeSourceOriginalGraphPristineAnswerEquiv_unused {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (word : NativeSourcePristineSite r marks → Bool)
    (i : {i : Fin (r*r-m) // nativeSourceGraphPrefixAddresses hFit (.inr i) ∉ marks}) :
    (nativeSourceOriginalGraphPristineAnswerEquiv hFit marks word).2 i =
      word ⟨nativeSourceGraphPrefixAddresses hFit (.inr i.val),i.property⟩ := rfl

/-- Each raw source cell averages its active pristine answers and the
unused pristine answers using independent original uniform words. -/
theorem nativeSourceOriginalGraphPristineAnswer_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r))
    (read : (NativeSourcePristineSite r marks → Bool) → Y) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let E := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let A := {i : Fin m // addr (.inl i) ∉ marks} → Bool
    let U := {i : Fin (r*r-m) // addr (.inr i) ∉ marks} → Bool
    (Fintype.card (NativeSourcePristineSite r marks → Bool) : ℂ)⁻¹ • ∑ word, read word =
      (Fintype.card A : ℂ)⁻¹ • ∑ active : A,
        (Fintype.card U : ℂ)⁻¹ • ∑ unused : U, read (E.symm (active,unused)) := by
  intro addr E A U
  exact nativeMBQCUniform_reindex_split E read (fun a u => read (E.symm (a,u))) (fun _ _ => rfl)

/-- The marked replies inside and beyond the original graph prefix
partition the specified source defects. -/
theorem nativeSourceOriginalGraphMarkedReplies_card {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let active := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let unused := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    active.card + unused.card = marks.card := by
  intro addr active unused
  let E := addr.subtypeEquivOfSubtype (p := fun v => v ∈ marks)
  let F := Equiv.subtypeSum (p := fun v => addr v ∈ marks)
  let L : ↥active ≃ {i : Fin m // addr (.inl i) ∈ marks} :=
    Equiv.subtypeEquivRight fun i => by simp only [active,Finset.mem_filter,Finset.mem_univ,true_and]
  let R : ↥unused ≃ {i : Fin (r*r-m) // addr (.inr i) ∈ marks} :=
    Equiv.subtypeEquivRight fun i => by simp only [unused,Finset.mem_filter,Finset.mem_univ,true_and]
  have h := Fintype.card_congr ((L.sumCongr R).trans (F.symm.trans E))
  simpa only [Fintype.card_sum,Fintype.card_coe] using h

/-- Jointly average the original graph first axes, complete pristine
first word, and original graph pad tape. The marked first replies impose
their exact indicator on the uniform graph key table. The unused
pristine word remains independent of the graph keys. -/
theorem nativeSourceOriginalGraphComputation_seedAverage {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (mode : Fin m → Bool) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun j : Fin m => addr (.inl j) ∈ marks)
    let C := NativeSourcePristineSite r marks → Bool
    let U := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    ∀ (word : ↥marked → Bool) (read : (Fin m → Key) → U → Y),
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let G := nativeSourceComputationKeyTableRegroup mode
    let active (c : C) (j : {j : Fin m // j ∉ marked}) := (F c).1 ⟨j.val,by
      simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let tickets (axis : Fin m → Qubits 2) (comp : C) (pads : Fin m → Qubits 4) :=
      fun j => ((axis j,nativeSourceComputationMarkedAnswers marked word (active comp) j),pads j)
    (Fintype.card (Fin m → Qubits 2) : ℂ)⁻¹ • ∑ axis : Fin m → Qubits 2,
      (Fintype.card C : ℂ)⁻¹ • ∑ comp : C,
        (Fintype.card (Fin m → Qubits 4) : ℂ)⁻¹ • ∑ pads : Fin m → Qubits 4,
          read (G (tickets axis comp pads)).1 (F comp).2 =
    (2 : ℂ)^marked.card • ((Fintype.card U : ℂ)⁻¹ • ∑ unused : U,
      (Fintype.card (Fin m → Key) : ℂ)⁻¹ • ∑ key : Fin m → Key,
        if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word then
          read key unused else 0) := by
  intro addr marked C U word read F G active tickets
  let A := {j : Fin m // j ∉ marked} → Bool
  let Ax := Fin m → Qubits 2
  let Pad := Fin m → Qubits 4
  let A₀ := {j : Fin m // addr (.inl j) ∉ marks} → Bool
  let EP : {j : Fin m // j ∉ marked} ≃ {j : Fin m // addr (.inl j) ∉ marks} :=
    Equiv.subtypeEquivRight fun j => by simp only [marked,Finset.mem_filter,Finset.mem_univ,true_and]
  let EA : A₀ ≃ A := Equiv.arrowCongr EP.symm (Equiv.refl Bool)
  let mean (axis : Ax) (a : A) (unused : U) := (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
    read (G (fun j => ((axis j,nativeSourceComputationMarkedAnswers marked word a j),pad j))).1 unused
  have hRead (axis : Ax) (x : A₀) (y : U) :
      ((Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
        read (G (tickets axis (F.symm (x,y)) pad)).1 (F (F.symm (x,y))).2) = mean axis (EA x) y := by
    have hActive : active (F.symm (x,y)) = EA x := by
      funext j
      change (F (F.symm (x,y))).1 (EP j) = x (EP j)
      rw [F.apply_symm_apply]
    simp only [tickets,mean,F.apply_symm_apply,hActive]
  have hReindex (axis : Ax) :
      (Fintype.card C : ℂ)⁻¹ • ∑ comp : C, (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad,
        read (G (tickets axis comp pad)).1 (F comp).2 =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card U : ℂ)⁻¹ • ∑ unused : U, mean axis a unused := by
    have h := nativeSourceOriginalGraphPristineAnswer_average hFit marks (fun c : C =>
      (Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, read (G (tickets axis c pad)).1 (F c).2)
    refine h.trans ?_
    change (Fintype.card A₀ : ℂ)⁻¹ • ∑ x : A₀, (Fintype.card U : ℂ)⁻¹ • ∑ y : U,
      ((Fintype.card Pad : ℂ)⁻¹ • ∑ pad : Pad, read (G (tickets axis (F.symm (x,y)) pad)).1 (F (F.symm (x,y))).2) = _
    simp only [hRead,Fintype.card_congr EA]
    exact congrArg (((Fintype.card A : ℂ)⁻¹) • ·) (EA.sum_comp (fun a => (Fintype.card U : ℂ)⁻¹ • ∑ y, mean axis a y))
  let wA := (Fintype.card Ax : ℂ)⁻¹
  let wB := (Fintype.card A : ℂ)⁻¹
  let wU := (Fintype.card U : ℂ)⁻¹
  have hSwap : wA • (∑ axis : Ax, wB • ∑ a : A, wU • ∑ u : U, mean axis a u) =
      wU • ∑ u : U, wA • ∑ axis : Ax, wB • ∑ a : A, mean axis a u := by
    simp only [← Finset.smul_sum,smul_smul]
    rw [show wA*(wB*wU) = wU*(wA*wB) by ring]
    apply congrArg ((wU*(wA*wB)) • ·)
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset U))]
    exact Finset.sum_comm
  let keys (u : U) := (Fintype.card (Fin m → Key) : ℂ)⁻¹ • ∑ key : Fin m → Key,
    if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word then read key u else 0
  have hKeys (u : U) : (wA • ∑ axis : Ax, wB • ∑ a : A, mean axis a u) = (2 : ℂ)^marked.card • keys u := by
    have h := nativeSourceComputationKeyTableRegroup_markedKeyAverage mode marked word (fun key => read key u)
    dsimp only at h
    simpa only [wA,wB,mean,keys,Ax,A,Pad,G] using h
  calc
    _ = wA • ∑ axis : Ax, wB • ∑ a : A, wU • ∑ u : U, mean axis a u :=
      congrArg (wA • ·) (Finset.sum_congr rfl (fun axis _ => hReindex axis))
    _ = wU • ∑ u : U, wA • ∑ axis : Ax, wB • ∑ a : A, mean axis a u := hSwap
    _ = wU • ∑ u : U, (2 : ℂ)^marked.card • keys u :=
      congrArg (wU • ·) (Finset.sum_congr rfl (fun u _ => hKeys u))
    _ = _ := by rw [← Finset.smul_sum,smul_comm wU]

end

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOriginalGraphAnswerTickets


set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity
open NativeMeasurement
open scoped Classical

/-- Reconstruct the untouched first replies beyond the graph prefix
from the original free spectator word. The marked replies are already
fixed by the raw source record. -/
noncomputable def nativeSourceGraphUnusedReply {r m : ℕ} [NeZero r]
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    ({j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool) → RSPTagVertex r → Bool :=
  fun unused v =>
    let addr := nativeSourceGraphPrefixAddresses hFit
    match addr.symm v with
    | .inl _ => false
    | .inr j => if h : addr (.inr j) ∉ marks then unused ⟨j,h⟩ else false

/-- The physical unused first-reply table completes exactly the
pristine unused bits with the original marked unused replies. -/
theorem nativeSourceOriginalGraphUnusedAnswers_complete {S : QFHEScheme} {κ L r m N : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (marks : Finset (RSPTagVertex r))
    (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r) (hFit : m ≤ r*r) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hFull
    let addr := nativeSourceGraphPrefixAddresses hFit
    let unused := Finset.univ.filter (fun i : Fin (r*r-m) => addr (.inr i) ∈ marks)
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (path : NativeSourceLowFixedPath P S κ L windows family),
    let index (j : Fin (r*r-m)) := order (addr (.inr j))
    let word (j : ↥unused) := nativeSourceLowActiveKeptLabel (family (index j.val)) (path.raw (index j.val)).2 0
    ∀ (active : Fin m → Bool) (free : {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool),
    let answer (i : Fin windows.before.length) := if hi : i.val < m then active ⟨i.val,hi⟩
      else nativeSourceGraphUnusedReply hFit marks free (order.symm i)
    let free' (j : {i : Fin (r*r-m) // i ∉ unused}) :=
      free ⟨j.val,by simpa only [unused,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    (fun j : Fin (r*r-m) => if family (index j) = none then answer (index j)
      else nativeSourceLowActiveKeptLabel (family (index j)) (path.raw (index j)).2 0) =
      nativeSourceComputationMarkedAnswers unused word free' := by
  intro windows order addr unused family hMarked path index word active free answer free'
  funext j
  have hIndex : m ≤ (index j).val := by
    change m ≤ (rspTagVertexOrder r ((rspTagVertexOrder r).symm (finCongr (Nat.add_sub_of_le hFit) (finSumFinEquiv (.inr j))))).val
    rw [Equiv.apply_symm_apply,finSumFinEquiv_apply_right]
    change m ≤ m+j.val
    omega
  have hm : (family (index j)).isSome = true ↔ addr (.inr j) ∈ marks := by
    rw [hMarked]
    exact Equiv.symm_apply_apply order (addr (.inr j)) ▸ Iff.rfl
  unfold nativeSourceComputationMarkedAnswers
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply]
  by_cases hj : addr (.inr j) ∈ marks
  · have hMember : j ∈ unused := by simpa only [unused,Finset.mem_filter,Finset.mem_univ,true_and] using hj
    have hSome := hm.mpr hj
    have hn : family (index j) ≠ none := by
      intro h
      rw [h] at hSome
      exact Bool.false_ne_true hSome
    rw [if_neg hn,dif_pos hMember]
  · have hMember : j ∉ unused := by simpa only [unused,Finset.mem_filter,Finset.mem_univ,true_and] using hj
    have hn : family (index j) = none := by
      cases he : family (index j) with
      | none => rfl
      | some a => exact (hj (hm.mp (by simp only [he,Option.isSome_some]))).elim
    rw [if_pos hn,dif_neg hMember]
    change answer (index j) = free ⟨j,hj⟩
    unfold answer nativeSourceGraphUnusedReply
    rw [dif_neg (Nat.not_lt_of_ge hIndex)]
    change (match addr.symm (order.symm (order (addr (.inr j)))) with
      | .inl _ => false
      | .inr k => if h : addr (.inr k) ∉ marks then free ⟨k,h⟩ else false) = _
    rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
    exact dif_pos hj

/-- The first-reply word of the physical ticket refill agrees with
the exact canonical pristine assignment at every unmarked source site. -/
theorem nativeSourceOriginalGraphAnswerTickets_pristine {r m N : ℕ} [NeZero r]
    (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let order := nativeSourcePristineRetainedOrder pick hFull
    let marked := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let E := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    ∀ (word : ↥marked → Bool) (comp : NativeSourcePristineSite r marks → Bool),
    let active (j : {i : Fin m // i ∉ marked}) :=
      (E comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let answer (i : Fin (rspSourceKeepWindows pick (r*r) N).before.length) :=
      if hi : i.val < m then nativeSourceComputationMarkedAnswers marked word active ⟨i.val,hi⟩
        else nativeSourceGraphUnusedReply hFit marks (E comp).2 (order.symm i)
    ∀ v : NativeSourcePristineSite r marks, answer (order v.val) = comp v := by
  intro addr order marked E word comp active answer v
  obtain ⟨j,hj⟩ := addr.surjective v.val
  cases j with
  | inl j =>
    have hMiss : j ∉ marked := by
      simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and,hj] using v.property
    have hPos : (order v.val).val = j.val := by
      change (rspTagVertexOrder r v.val).val = j.val
      rw [← hj,nativeSourceGraphPrefixAddresses_active]
      rfl
    have hLt : (order v.val).val < m := hPos.symm ▸ j.isLt
    unfold answer
    rw [dif_pos hLt]
    have hJ : (⟨(order v.val).val,hLt⟩ : Fin m) = j := Fin.ext hPos
    rw [hJ]
    unfold nativeSourceComputationMarkedAnswers
    simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_neg hMiss]
    change (E comp).1 _ = comp v
    exact (nativeSourceOriginalGraphPristineAnswerEquiv_active hFit marks comp _).trans (congrArg comp (Subtype.ext hj))
  | inr j =>
    have hPos : (order v.val).val = m+j.val := by
      change (rspTagVertexOrder r v.val).val = m+j.val
      rw [← hj]
      change (rspTagVertexOrder r ((rspTagVertexOrder r).symm (finCongr (Nat.add_sub_of_le hFit) _))).val = _
      rw [Equiv.apply_symm_apply]
      rfl
    have hNo : ¬ (order v.val).val < m := by rw [hPos]; omega
    have hMiss : addr (.inr j) ∉ marks := hj.symm ▸ v.property
    unfold answer nativeSourceGraphUnusedReply
    rw [dif_neg hNo,order.symm_apply_apply,← hj]
    change (match addr.symm (addr (.inr j)) with
      | .inl _ => false
      | .inr k => if h : addr (.inr k) ∉ marks then (E comp).2 ⟨k,h⟩ else false) = _
    rw [addr.symm_apply_apply]
    simp only [dif_pos hMiss]
    exact (nativeSourceOriginalGraphPristineAnswerEquiv_unused hFit marks comp ⟨j,hMiss⟩).trans
      (congrArg comp (Subtype.ext hj))

/-- The fixed active marked word read from the original shared raw
cell supplies exactly the compatibility checks of graph reticketing.
The unmarked entries reproduce the canonical pristine first word. -/
theorem nativeSourceOriginalGraphAnswerTickets_raw {S : QFHEScheme} {κ L r m N : ℕ} [NeZero r]
    (P : Prover) (pick : ℕ → Bool) (marks : Finset (RSPTagVertex r))
    (hFull : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (hSlot : m ≤ (rspSourceKeepWindows pick (r*r) N).before.length) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hFull
    let hFit := hSlot.trans hFull.le
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun i : Fin m => addr (.inl i) ∈ marks)
    let E := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    ∀ {family : Fin windows.before.length → Option SourceDefectFamily}
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (path : NativeSourceLowFixedPath P S κ L windows family)
      (comp : NativeSourcePristineSite r marks → Bool),
    let word (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot)) (path.raw (j.val.castLE hSlot)).2 0
    let active (j : {i : Fin m // i ∉ marked}) :=
      (E comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let reply := nativeSourceComputationMarkedAnswers marked word active
    let unused (i : Fin windows.before.length) := nativeSourceGraphUnusedReply hFit marks (E comp).2 (order.symm i)
    let answer (i : Fin windows.before.length) := if hi : i.val < m then reply ⟨i.val,hi⟩ else unused i
    (∀ v : NativeSourcePristineSite r marks, answer (order v.val) = comp v) ∧
      (∀ j : Fin m, let i := j.castLE hSlot; (family i).isSome = true →
        nativeSourceLowActiveKeptLabel (family i) (path.raw i).2 0 = reply j) := by
  intro windows order hFit addr marked E family hMarked path comp word active reply unused answer
  refine ⟨nativeSourceOriginalGraphAnswerTickets_pristine pick hFull hFit marks word comp, ?_⟩
  intro j i hj
  have hAddr : order.symm i = addr (.inl j) := by
    apply order.injective
    rw [order.apply_symm_apply]
    apply Fin.ext
    change j.val = (rspTagVertexOrder r (addr (.inl j))).val
    rw [show addr = nativeSourceGraphPrefixAddresses hFit from rfl,nativeSourceGraphPrefixAddresses_active]
    rfl
  have hMem : j ∈ marked := by
    have h := (hMarked i).mp hj
    rw [hAddr] at h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩
  unfold reply nativeSourceComputationMarkedAnswers
  simp only [Equiv.piEquivPiSubtypeProd_symm_apply,dif_pos hMem]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOriginalGraphSeedMaskAverage


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11800
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

/-- The actual unnormalized sum over free source replies becomes the
uniform original analytic graph seed and untouched spectator average.
The sweep mask is included in the seed and the original marked-answer
indicator remains on the same physical first replies. -/
theorem nativeSourceOriginalGraphComputation_seedMaskAverage {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    {r m : ℕ} [NeZero r] (hFit : m ≤ r*r) (marks : Finset (RSPTagVertex r)) (mode : Fin m → Bool) :
    let addr := nativeSourceGraphPrefixAddresses hFit
    let marked := Finset.univ.filter (fun j : Fin m => addr (.inl j) ∈ marks)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // addr (.inr j) ∉ marks} → Bool
    let Keys := Fin m → Key
    let Mask := Qubits m
    let Seed := Keys × Mask
    ∀ (word : ↥marked → Bool) (read : Seed → Unused → Y),
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hFit marks
    let G := nativeSourceComputationKeyTableRegroup mode
    let active (c : Comp) (j : {j : Fin m // j ∉ marked}) := (F c).1 ⟨j.val,by
      simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let tickets (axis : Fin m → Qubits 2) (comp : Comp) (pad : Fin m → Qubits 4) :=
      fun j => ((axis j,nativeSourceComputationMarkedAnswers marked word (active comp) j),pad j)
    (Fintype.card (Fin m → Qubits 2) : ℂ)⁻¹ • ∑ axis : Fin m → Qubits 2, ∑ comp : Comp,
      (Fintype.card (Fin m → Qubits 4) : ℂ)⁻¹ • ∑ pad : Fin m → Qubits 4,
        (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, read ((G (tickets axis comp pad)).1,mask) (F comp).2 =
    ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ unused : Unused,
      (Fintype.card Seed : ℂ)⁻¹ • ∑ seed : Seed,
        if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = word then
          read seed unused else 0) := by
  intro addr marked Comp Unused Keys Mask Seed word read F G active tickets
  let allow (key : Keys) : Prop := (fun j : ↥marked =>
    (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = word
  let pay (key : Keys) (u : Unused) := (Fintype.card Mask : ℂ)⁻¹ • ∑ mask : Mask, read (key,mask) u
  have hMean := nativeSourceOriginalGraphComputation_seedAverage hFit marks mode word pay
  let c := (Fintype.card Comp : ℂ)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hScale := congrArg (c • ·) hMean
  let cA := (Fintype.card (Fin m → Qubits 2) : ℂ)⁻¹
  let cP := (Fintype.card (Fin m → Qubits 4) : ℂ)⁻¹
  let cU := (Fintype.card Unused : ℂ)⁻¹
  let cK := (Fintype.card Keys : ℂ)⁻¹
  let cell (axis : Fin m → Qubits 2) (comp : Comp) :=
    cP • ∑ pad : Fin m → Qubits 4, pay (G (tickets axis comp pad)).1 (F comp).2
  change c • (cA • ∑ axis, c⁻¹ • ∑ comp, cell axis comp) =
    c • ((2 : ℂ)^marked.card • (cU • ∑ u : Unused, cK • ∑ key : Keys, if allow key then pay key u else 0)) at hScale
  have hLeft : c • (cA • ∑ axis, c⁻¹ • ∑ comp, cell axis comp) =
      cA • ∑ axis, ∑ comp, cell axis comp := by
    simp only [← Finset.smul_sum,smul_smul]
    rw [show c*(cA*c⁻¹) = cA by rw [mul_left_comm,mul_inv_cancel₀ hc,mul_one]]
  have hSeed (u : Unused) :
      cK • (∑ key : Keys, if allow key then pay key u else 0) =
        (Fintype.card Seed : ℂ)⁻¹ • ∑ seed : Seed, if allow seed.1 then read seed u else 0 := by
    let raw (seed : Seed) := if allow seed.1 then read seed u else 0
    have hJoint := nativeMBQCUniform_reindex_split (Equiv.refl Seed) raw
      (fun key mask => raw (key,mask)) (fun _ _ => rfl)
    refine Eq.trans ?_ hJoint.symm
    apply congrArg (cK • ·)
    refine Finset.sum_congr rfl fun key _ => ?_
    by_cases h : allow key <;> simp only [raw,pay,h,if_true,if_false,Finset.sum_const_zero,smul_zero]
  rw [hLeft,smul_smul] at hScale
  exact hScale.trans (congrArg ((c*(2 : ℂ)^marked.card) • ·)
    (congrArg (cU • ·) (Finset.sum_congr rfl fun u _ => hSeed u)))

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end


