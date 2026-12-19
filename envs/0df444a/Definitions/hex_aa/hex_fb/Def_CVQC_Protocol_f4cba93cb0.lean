-- Prove2me | Definitions.hex_aa.hex_fb.Def_CVQC_Protocol_f4cba93cb0
-- name    : CVQC_Protocol_f4cba93cb0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:30:52.395874+00:00
-- url     : https://prove2.me/theorems/aafb961f-9706-50af-a82f-4ea29d04234c
-- title:
--   Front Output Replay
-- statement:
--   - **Front Output Replay.** After the original Bell word, the compact finish effect reads the same capped copy replies followed by the empty disclosure reply.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolFrontOutputReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFrontOutputReplay.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolFrontOutputReplay.lean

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

import Definitions.hex_b8.hex_1f.Def_CVQC_Protocol_f47b2c33c7
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_4d.hex_e5.Def_CVQC_StatePreparation_deaa8d9a3e



set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript _root_.QSampVerif.NativeEvalProgram HonestSourceEval
open RSPMBQCSharedReplay IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

/-- After the original Bell word, the compact finish effect reads the
same capped copy replies followed by the empty disclosure reply. -/
def protocolFinishRaw (cap : ℕ) (tr : Transcript) : List Str :=
  (tr.drop 1).map (fun row => row.2.take cap) ++ [[]]

/-- The guarded preparation effect represents the actual complete later
evaluation on every physical preparation state. The hypothesis for
rejection is the original verifier's prerequisite of successful preparation. -/
theorem rspFrontRetainedOutputEffect_afterDisclosure
    (S : QFHEScheme) (p : RSPPublicSetup) [NeZero p.side] (hValid : p.Valid)
    (front V : ClassicalVerifier) (x tape keyTape maskTape : Str) (plans : List MBQCCopyPlan)
    (Q : Prover) (rounds : ℕ) {core n : ℕ} (placed : Fin n ↪ Fin core)
    (embedInput : QState core → QState Q.n) (event : Finset Str)
    (hCap : V.msgBound x = front.msgBound x)
    (hRounds : 2*rspAttemptCount p.calibration p.modes.length p.defect+1 ≤ front.rounds x) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let next (q : Transcript) := (V.next (V.view x tape q)).take (V.msgBound x)
    let accept (q : Transcript) := acceptedEvent (V.output (V.view x tape q)) event
    (∀ hist : Transcript, hist.length = front.rounds x →
      let raw := (hist.take start).map (fun row => row.2.take (front.msgBound x))
      let decode := sourceFirstDecoder p.evalCode
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      let source := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw
      front.output (front.view x tape hist) =
        if source && validateCopies plans start keys maskTape front x hist then some [] else none) →
    (∀ hist : Transcript, hist.length = front.rounds x →
      front.output (front.view x tape hist) = none →
      ∀ rest : Transcript, rest.length = rounds → accept ((hist ++ [(next hist,[])]) ++ rest) = false) →
    ∀ finish : (Fin (p.side*p.side) → Fin 9 → Axis) → (Fin (p.side*p.side) → Qubits 9) →
        Transcript → Matrix (Qubits n) (Qubits n) ℂ,
      (∀ axes labels rel hist,
        ProtocolPreparedFinishHistory S p front V x (tape.drop sourceBits) (List.ofFn fun i => (axes i,labels i))
          (protocolFinishRaw (V.msgBound x) rel) (tape,hist) →
        ∀ ψ : QState core,
          runFrom (party next accept) Q (some [true]) (front.rounds x+1) rounds hist (embedInput ψ) =
            (finish axes labels rel * referenceMarginal placed (Matrix.vecMulVec ψ (star ψ))).trace.re) →
      ∀ hist : Transcript, hist.length = front.rounds x → ∀ ψ : QState core,
        runFrom (party next accept) Q (some [true]) (front.rounds x+1) rounds
          (hist ++ [(next hist,[])]) (embedInput ψ) =
          (quad (rspFrontRetainedOutputEffect S p hValid plans front x tape keyTape maskTape placed finish hist) ψ).re := by
  intro N start sourceBits next accept hOutput hReject finish hFinish hist hLen ψ
  let before := 2*N
  let later := hist.drop before
  let word := (later.headD ([],[])).2.take (front.msgBound x)
  let post := later.drop 1
  let old := (hist.take before).map (fun row => row.2.take (front.msgBound x))
  let raw := (hist.take start).map (fun row => row.2.take (front.msgBound x))
  let decode := sourceFirstDecoder p.evalCode
  let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape old
  let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
  let countPass := rspAttemptChecks p.calibration p.defect p.modes.length log
  let copyPass := rspTagReplyAccepted p.side log word && validateCopies plans start keys maskTape front x hist
  let history := hist ++ [(next hist,[])]
  let terminal := rspFrontRetainedOutputEffect S p hValid plans front x tape keyTape maskTape placed finish hist
  let decision := front.output (front.view x tape hist)
  have hEnough : start ≤ hist.length := hLen.symm ▸ hRounds
  obtain ⟨hLog,hSrc⟩ := rspFrontRetained_bellReplay S p front x tape hist hEnough
  have hDecision : decision = if countPass && copyPass then some [] else none := by
    have h := hOutput hist hLen
    dsimp only at h hLog hSrc
    rw [hLog,hSrc,Bool.and_assoc] at h
    exact h
  have rejected (hNo : decision = none) :
      runFrom (party next accept) Q (some [true]) (front.rounds x+1) rounds history (embedInput ψ) = 0 := by
    rw [runFrom_eq_adaptiveEffect,adaptiveEffect_zero_of_terminal_rejection Q next accept _ _ history (hReject hist hLen hNo)]
    simp [quad]
  change runFrom (party next accept) Q (some [true]) (front.rounds x+1) rounds history (embedInput ψ) =
    (quad terminal ψ).re
  by_cases hCount : countPass = true
  · let keep : p.side*p.side ≤ log.retained.length := hValid.2.2.2.2.symm.le.trans (rspAttemptChecks_kept_size hCount)
    by_cases hCopies : copyPass = true
    · let axes := RetainedContinuation.axes log keep
      let bits := RetainedContinuation.labels log keep
      let rel := ([],word)::post
      have hDecision' : decision = some [] := by rw [hDecision,hCount,hCopies]; rfl
      have hTag : rspTagReplyAccepted p.side log word = true := (Bool.and_eq_true_iff.mp hCopies).1
      have hAccept : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw = true := by
        exact hSrc.trans (by rw [show rspAttemptChecks p.calibration p.defect p.modes.length log = true from hCount,hTag]; rfl)
      have hBank : log.retained.length = p.side*p.side := by
        have h := rspVerifierAccepted_fullRetained S p.security p.depth p.bits p.calibration p.defect p.side
          p.modes decode tape raw hAccept
        exact (congrArg (fun l : RSPAttemptLog => l.retained.length) hLog).symm.trans (h.trans hValid.2.2.2.2)
      have hLabels : log.retainedLabels = List.ofFn (fun i => (axes i,bits i)) :=
        RetainedContinuation.banks_retainedLabels log hBank
      have hHistoryLen : history.length = front.rounds x+1 := by
        simp only [history,List.length_append,List.length_singleton,hLen]
      have hBefore : history.take (front.rounds x) = hist := by
        rw [← hLen]
        exact List.take_append_length
      have hInput : history.take start = hist.take start := by
        simp only [history,List.take_append,Nat.sub_eq_zero_of_le hEnough,List.take_zero,List.append_nil]
      have hPost : history.drop start = post ++ [(next hist,[])] := by
        simp only [history,List.drop_append,Nat.sub_eq_zero_of_le hEnough,List.drop_zero,post,later,List.drop_drop]
        rfl
      have hHistory : ProtocolPreparedFinishHistory S p front V x (tape.drop sourceBits)
          (List.ofFn fun i => (axes i,bits i)) (protocolFinishRaw (V.msgBound x) rel) (tape,history) := by
        refine ⟨hHistoryLen,?_,rfl,?_,?_⟩
        · rw [hBefore]
          change decision.isSome = true
          rw [hDecision']
          rfl
        · rw [hInput,hCap]
          exact (congrArg RSPAttemptLog.retainedLabels hLog).trans hLabels
        · change (history.drop start).map (fun row => row.2.take (V.msgBound x)) = protocolFinishRaw (V.msgBound x) rel
          rw [hPost]
          simp only [rel,protocolFinishRaw,List.drop_succ_cons,List.drop_zero,List.map_append,
            List.map_cons,List.map_nil,List.take_nil]
      have hTerminal : terminal = liftReferenceEffect placed (finish axes bits rel) := by
        unfold terminal rspFrontRetainedOutputEffect rspRetainedOutputFromLog
        rw [dif_pos (show rspAttemptChecks p.calibration p.defect p.modes.length log = true from hCount),
          if_pos (show copyPass = true from hCopies)]
      rw [hTerminal,quad_liftReferenceEffect]
      exact hFinish axes bits rel history hHistory ψ
    · have hNo : decision = none := by rw [hDecision,hCount,Bool.true_and,if_neg hCopies]
      have hZero : terminal = 0 := by
        unfold terminal rspFrontRetainedOutputEffect rspRetainedOutputFromLog
        rw [dif_pos (show rspAttemptChecks p.calibration p.defect p.modes.length log = true from hCount),
          if_neg (show ¬ copyPass = true from hCopies)]
      rw [hZero,rejected hNo]
      simp [quad]
  · have hNo : decision = none := by rw [hDecision,Bool.eq_false_iff.mpr hCount]; rfl
    have hZero : terminal = 0 := by
      unfold terminal rspFrontRetainedOutputEffect rspRetainedOutputFromLog
      rw [dif_neg (show ¬ rspAttemptChecks p.calibration p.defect p.modes.length log = true from hCount)]
    rw [hZero,rejected hNo]
    simp [quad]

end

end QSampVerif.HNTest.NativeMeasurement


