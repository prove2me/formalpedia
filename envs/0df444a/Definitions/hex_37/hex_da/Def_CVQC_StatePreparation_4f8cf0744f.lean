-- Prove2me | Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
-- name    : CVQC_StatePreparation_4f8cf0744f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:06:46.812042+00:00
-- url     : https://prove2.me/theorems/37dab742-5dcb-5b97-a141-d23e1f591d7f
-- title:
--   RSP Compiled Bell Controller
-- statement:
--   - **RSP Compiled Bell Controller.** After the original Bell reply, the clipped verifier message is the same command as the compact retained controller on the same raw suffix.
--   - **RSP Independent Marked Packet.** The original generator and encryption coin fields encrypt the new independent auxiliary plaintext. The diagnostic axes remain in the private verifier record beside the secret key.
--   - **RSP Independent Marked Run Compiler.** The same selected-control word drives both the encrypted public request and the private axes used after the original first response.
--   - **RSP Physical Front Continuation.** Expand a native round using its literal raw reports, retaining the same adaptive verifier and prover on all subsequent rounds.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPCompiledBellController](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCompiledBellController.lean), [Lem_QSampVerif_RSPIndependentMarkedPacket](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedPacket.lean), [Lem_QSampVerif_RSPIndependentMarkedRunCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentMarkedRunCompiler.lean), [Lem_QSampVerif_RSPPhysicalFrontContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPhysicalFrontContinuation.lean), [Lem_QSampVerif_RSPRetainedIdealController](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedIdealController.lean), [Lem_QSampVerif_RSPIndependentForcedTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPIndependentForcedTape.lean), [Lem_QSampVerif_RSPRetainedIdealMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedIdealMass.lean), [Lem_QSampVerif_RSPPhysicalFrontTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPhysicalFrontTape.lean), [Lem_QSampVerif_RSPRetainedFairCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedFairCompleteness.lean), [Lem_QSampVerif_RSPPhysicalFairCompleteness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPhysicalFairCompleteness.lean), [Lem_QSampVerif_RSPMBQCSelectedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMBQCSelectedOutput.lean), [Lem_QSampVerif_RSPCanonicalIdealBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCanonicalIdealBell.lean), [Lem_QSampVerif_RSPCanonicalIdealPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCanonicalIdealPaths.lean), [Lem_QSampVerif_RSPRetainedTerminalLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRetainedTerminalLaw.lean), [Lem_QSampVerif_RSPCanonicalCompactTerminalLaw](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCanonicalCompactTerminalLaw.lean), [Lem_QSampVerif_RSPPhysicalFrontOutputEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPPhysicalFrontOutputEffect.lean), [Lem_QSampVerif_RSPFrontRetainedLabels](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFrontRetainedLabels.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPCompiledBellController.lean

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

import Definitions.hex_6e.hex_5c.Def_CVQC_StatePreparation_1cf1d0a1de
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_d9.hex_5f.Def_CVQC_StatePreparation_528ec181bd
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c
import Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
import Definitions.hex_00.hex_b5.Def_CVQC_GraphState_db19dbc7b5
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCompiledBellController


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord

noncomputable section

private theorem cvqcPrivate1_retainedNext_length_le (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tail : Transcript) :
    (retainedNext plans keys mask V x tail).length ≤ 3 := by
  have hEdge (B : MBQCCopyReplay) (e : BrickworkEdge) : (B.edgeMessage e).length ≤ 3 := by
    cases e <;> simp only [MBQCCopyReplay.edgeMessage,List.length_nil,List.length_ofFn] <;> omega
  unfold retainedNext
  dsimp only
  split
  · exact hEdge _ _
  · simpa only [List.length_ofFn] using (by decide : 2 ≤ 3)

/-- After the original Bell reply, the clipped verifier message is the
same command as the compact retained controller on the same raw suffix. -/
theorem frontNext_afterBell_clipped (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (prior tail : Transcript) (log : RSPAttemptLog)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length)
    (hTime : tail.length < mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum)
    (hNext : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (V.next (V.view x tape (prior ++ tail)))) :
    (V.next (V.view x tape (prior ++ tail))).take (V.msgBound x) =
      retainedNext plans (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x tail := by
  have hMessage := frontNext_afterSource S setup V x tape keyTape maskTape p plans
    (fun tr => V.next (V.view x tape tr)) prior tail hCols hSetup hValid hPlans hModes hNext (hLog ▸ hKept) hTime
  dsimp only at hMessage
  rw [← hLog] at hMessage
  rw [hMessage,List.take_of_length_le]
  exact (cvqcPrivate1_retainedNext_length_le plans _ maskTape V x tail).trans hCap

/-- The clipped callback of the actual verifier induces the canonical
post-Bell effect on every compact incoming quantum state. The source
counter has passed, while the literal Bell comparison is part of this
conditional effect. -/
theorem frontEffect_afterBell_clipped (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (prior : Transcript) (raw : Str) (log : RSPAttemptLog)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum)
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (V.next (V.view x tape (prior ++ tail)))) :
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver (dimensions plans)
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let accept := fun tr => decide (V.output (V.view x tape tr) = some [])
    (∀ tail : Transcript, tail.length = k → accept (prior ++ tail) =
      (rspTagReplyAccepted p.side log raw && validateCopies plans prior.length keys maskTape V x (prior ++ tail))) →
    adaptiveEffect P next accept 0 k prior = adaptiveEffect P (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] := by
  intro keys T P axes labels next accept hOut
  have hCanonical := retainedController_effect_afterBell plans hM V x keyTape maskTape log hKeep raw k
  change adaptiveEffect P (T.next axes labels) (T.accept axes labels) 0 k [([],raw)] = _ at hCanonical
  rw [hCanonical]
  by_cases hPass : rspTagReplyAccepted p.side log raw = true
  · rw [if_pos hPass]
    apply adaptiveEffect_congr_prefix
    · intro tail hLen
      exact frontNext_afterBell_clipped S setup V x tape keyTape maskTape p plans prior tail log
        hCols hCap hSetup hValid hPlans hModes hLog hKept (hLen.trans_le hTime) (hNext tail)
    · intro tail hLen
      rw [hOut tail hLen,hPass,Bool.true_and,validateCopies_append]
      rfl
  · rw [if_neg hPass]
    apply adaptiveEffect_zero_of_terminal_rejection
    intro tail hLen
    rw [hOut tail hLen,Bool.eq_false_iff.mpr hPass,Bool.false_and]

/-- The real post-Bell copy commands and a retained terminal effect
can be evaluated entirely on the compact original reply paths. -/
theorem frontTerminalEffect_afterBell_clipped (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (prior : Transcript) (raw : Str) (log : RSPAttemptLog)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hSetup : setup (V.view x tape prior) = p.encode) (hValid : p.Valid)
    (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hLog : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (prior.map fun row => row.2.take (V.msgBound x)))
    (hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (k : ℕ) (hTime : k ≤ mbqcPlanEdgeRounds plans+((dimensions plans).map Prod.fst).sum)
    (hNext : ∀ tail, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail) prior.length p plans
      (V.next (V.view x tape (prior ++ tail)))) :
    let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver (dimensions plans)
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    ∀ finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      let physical (tr : Transcript) := if rspTagReplyAccepted p.side log raw &&
          validateCopies plans prior.length keys maskTape V x tr then finish (([],raw)::tr.drop prior.length) else 0
      let canonical (tr : Transcript) := if T.accept axes labels tr then finish tr else 0
      adaptiveTerminalEffect P next physical 0 k prior =
        adaptiveTerminalEffect P (T.next axes labels) canonical 0 k [([],raw)] := by
  intro keys T P axes labels next finish physical canonical
  apply adaptiveTerminalEffect_congr_prefix
  · intro tail hLen
    have hPhysical := frontNext_afterBell_clipped S setup V x tape keyTape maskTape p plans prior tail log
      hCols hCap hSetup hValid hPlans hModes hLog hKept (hLen.trans_le hTime) (hNext tail)
    have hCanonical := retainedNext_afterBell plans hM V x keyTape maskTape log hKeep raw tail
    exact hPhysical.trans hCanonical.symm
  · intro tail _
    change (if rspTagReplyAccepted p.side log raw && validateCopies plans prior.length keys maskTape V x
        (prior++tail) then finish (([],raw)::(prior++tail).drop prior.length) else 0) =
      if T.accept axes labels (([],raw)::tail) then finish (([],raw)::tail) else 0
    rw [List.drop_append_length,validateCopies_append,retainedAccept_afterBell]

/-- Relabeling the fixed successful verifier string as the Boolean true
outcome preserves exactly its mass, with literal capped transport. -/
theorem runFrom_front_accept (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    runFrom (V.party x tape) P (some []) i k tr ψ =
      runFrom (party (fun h => (V.next (V.view x tape h)).take (V.msgBound x))
        (fun h => decide (V.output (V.view x tape h) = some []))) P (some [true]) i k tr ψ :=
  (verifierAcceptedSuffix_dyad V P x tape [] i k tr ψ).symm.trans
    (nativeAcceptedOutput_dyad P _ _ i k tr ψ [])

/-- The literal Bell report carries the source decision without changing the
completed attempt log or its ordered retained key replay. -/
theorem frontLog_appendBell (S : QFHEScheme) (p : RSPPublicSetup) [NeZero p.side] (tape : Str)
    (pre : List Str) (raw : Str) (hLen : pre.length = 2*rspAttemptCount p.calibration p.modes.length p.defect) :
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape pre
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (pre ++ [raw]) = log ∧
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      (sourceFirstDecoder p.evalCode) tape (pre ++ [raw]) =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log raw) := by
  intro log
  constructor
  · let word := pre ++ [raw]
    have hTake : word.take (2*(word.length/2)) = pre := by
      have h : 2*(word.length/2) = pre.length := by
        dsimp only [word]
        rw [List.length_append,List.length_singleton,hLen]
        omega
      rw [h,List.take_append_length]
    have hLog := rspVerifierPrefixLog_take_even S p.security p.depth p.bits p.calibration p.defect
      p.modes (sourceFirstDecoder p.evalCode) tape word
    rw [hTake] at hLog
    exact hLog.symm
  · exact rspVerifierAccepted_appendBell S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape pre raw hLen

/-- Once a full prefix and its Bell report have been recorded, the actual
success flag checks the source counter, the original Bell word and the native
copy replay. Reports shorter than the cap pass to this check verbatim. -/
theorem frontAccept_appendBell (S : QFHEScheme) (V : ClassicalVerifier) (x tape keyTape maskTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan) (attemptTrace : Transcript)
    (message raw : Str) (tail : Transcript)
    (hLen : attemptTrace.length = 2*rspAttemptCount p.calibration p.modes.length p.defect) (hRaw : raw.length ≤ V.msgBound x) :
    let prior := attemptTrace ++ [(message,raw)]
    let tr := prior ++ tail
    let source := (tr.take prior.length).map fun row => row.2.take (V.msgBound x)
    let decode := sourceFirstDecoder p.evalCode
    let actual := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape source
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      (attemptTrace.map fun row => row.2.take (V.msgBound x))
    let accepted := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape source
    (V.output (V.view x tape tr) =
      if accepted && validateCopies plans prior.length (rspMBQCKeyList actual (mbqcPlanVertices plans) keyTape) maskTape V x tr
      then some [] else none) →
    decide (V.output (V.view x tape tr) = some []) =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log raw &&
        validateCopies plans prior.length (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x tr) := by
  intro prior tr source decode actual log accepted hOut
  let pre := attemptTrace.map fun row => row.2.take (V.msgBound x)
  have hSource : source = pre ++ [raw] := by
    dsimp only [source,tr,prior,pre]
    simp only [List.take_append_length,List.map_append,List.map_cons,List.map_nil,List.take_of_length_le hRaw]
  have h := frontLog_appendBell S p tape pre raw (by simpa only [pre,List.length_map] using hLen)
  have hActual : actual = log := by
    unfold actual
    rw [hSource]
    exact h.1
  have hAccepted : accepted = (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log raw) := by
    unfold accepted
    rw [hSource]
    exact h.2
  rw [hOut,hActual,hAccepted]
  split
  · rename_i h
    rw [h]
    decide
  · rename_i h
    rw [Bool.eq_false_iff.mpr h]
    decide

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedPacket


set_option autoImplicit false
set_option maxRecDepth 6300
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic

def independentMarkedFirstPacket {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (reference : Question 9) (policy : SourceSubstitution SourceDefectFamily)
    (fresh : Fin 8 → Axis) (r : RSPAttemptCoins S κ L bits) : Str :=
  let keys := S.gen κ L (List.ofFn r.keygen)
  let q := (independentMarkedFirstQuestion A reference policy fresh).fixedCode (Question.frameWidth 9)
  tup [keys.2,S.enc κ keys.1 q (List.ofFn r.encrypt)]

theorem independentMarkedFirstPacket_real {S : QFHEScheme} {κ L bits : ℕ} (A : RSPAttemptRequest)
    (reference : Question 9) (fresh : Fin 8 → Axis) (r : RSPAttemptCoins S κ L bits) :
    independentMarkedFirstPacket A reference .real fresh r = rspAttemptFirstPacket A r := by
  simp only [independentMarkedFirstPacket,independentMarkedFirstQuestion_real,rspAttemptFirstPacket]

/-- The original generator and encryption coin fields encrypt the new
independent auxiliary plaintext. The diagnostic axes remain in the
private verifier record beside the secret key. -/
theorem independentMarkedIndexedPacket_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (policy : SourceSubstitution SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let a := sampleRSPTagAxes bits fresh
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh) =
          tup [tup [sk,independentMarkedFirstPacket A reference policy a seed],
            A.secondMessage,independentMarkedDiagnosticAxes A policy a] := by
  obtain ⟨query, hQuery, hq⟩ := independentMarkedIndexedCodes_polytime hS reference
  obtain ⟨readCoins, hCoins, hc⟩ := rspIndexedCoinFields_polytime hS
  obtain ⟨encrypt, hEncrypt, he⟩ := rspEncryptedPacketWithKey_polytime hS
  choose field hField hF using (fun j : Fin 2 => tupField_polytime j)
  obtain ⟨original, hOriginal, hOrig⟩ := tupField_polytime (0 : Fin 3)
  choose getHeader hHeader hH using (fun j : Fin 7 => tupField_polytime j)
  choose getCoin hGetCoin hCoin using (fun j : Fin 6 => tupField_polytime j)
  let row := field 0 ∘ original
  let header := field 0 ∘ row
  let headerArg (j : Fin 7) := getHeader j ∘ header
  let coin (j : Fin 6) := getCoin j ∘ readCoins ∘ row
  let plain := field 0 ∘ field 0 ∘ query
  let second := field 1 ∘ query
  let axes := field 1 ∘ field 0 ∘ query
  have hRow := (hField 0).comp hOriginal
  have hPublic (j : Fin 7) : PolyTimeComputable (headerArg j) := (hHeader j).comp ((hField 0).comp hRow)
  have hCoinField (j : Fin 6) : PolyTimeComputable (coin j) := (hGetCoin j).comp (hCoins.comp hRow)
  let args (w : Str) := tup [headerArg 3 w, headerArg 4 w, coin 4 w, plain w, coin 5 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [headerArg 3,headerArg 4,coin 4,plain,coin 5]
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hPublic 3
    · exact hPublic 4
    · exact hCoinField 4
    · exact (hField 0).comp ((hField 0).comp hQuery)
    · exact hCoinField 5
  let result (w : Str) := tup [encrypt (args w),second w,axes w]
  have hResult : PolyTimeComputable result := by
    apply tuple_polytime [encrypt ∘ args,second,axes]
    intro f hf
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hEncrypt.comp hArgs
    · exact (hField 1).comp hQuery
    · exact (hField 1).comp ((hField 0).comp hQuery)
  refine ⟨result,hResult,?_⟩
  intro C₀ d κ L bits i modes tape policy fresh hC hd hK
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let w := independentMarkedIndexedInput C₀ d κ L bits i modes tape policy fresh
  let input := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let h := rspReplayHeader C₀ modes.length d κ L bits tape
  let record := tup [h,unary i]
  let a := sampleRSPTagAxes bits fresh
  let q := (independentMarkedFirstQuestion A reference policy a).fixedCode (Question.frameWidth 9)
  let s := A.secondMessage
  let z := independentMarkedDiagnosticAxes A policy a
  have hInp : original w = input := hOrig ![input,unary (markedPreparationChoice policy).val,List.ofFn fresh]
  have hRecord : row w = record := by
    change field 0 (original w) = _
    rw [hInp]
    exact hF 0 ![record,rspModeWord modes]
  have hHed : header w = h := by
    change field 0 (row w) = _
    rw [hRecord]
    exact hF 0 ![h,unary i]
  have hPublicEq (j : Fin 7) : headerArg j w =
      (![unary C₀,unary modes.length,unary d,unary κ,unary L,unary bits,tape] : Fin 7 → Str) j := by
    change getHeader j (header w) = _
    rw [hHed]
    exact hH j ![unary C₀,unary modes.length,unary d,unary κ,unary L,unary bits,tape]
  have hCoinEq (j : Fin 6) : coin j w = seed.fields j := by
    change getCoin j (readCoins (row w)) = _
    rw [hRecord,hc C₀ modes.length d κ L bits i tape,RSPAttemptCoins.encode_fields]
    exact hCoin j seed.fields
  have hCode : query w = tup [tup [q,z],s] := hq C₀ d κ L bits i modes tape policy fresh hC hd hK
  have hHead : field 0 (query w) = tup [q,z] := by
    rw [hCode]
    exact hF 0 ![tup [q,z],s]
  have hPlain : plain w = q := by
    change field 0 (field 0 (query w)) = _
    rw [hHead]
    exact hF 0 ![q,z]
  have hSecond : second w = s := by
    change field 1 (query w) = _
    rw [hCode]
    exact hF 1 ![tup [q,z],s]
  have hAxes : axes w = z := by
    change field 1 (field 0 (query w)) = _
    rw [hHead]
    exact hF 1 ![q,z]
  have hArgsEq : args w = tup [unary κ,unary L,List.ofFn seed.keygen,q,List.ofFn seed.encrypt] := by
    simp only [args,hPublicEq,hCoinEq,hPlain]
    rfl
  change tup [encrypt (args w),second w,axes w] = _
  rw [hArgsEq,hSecond,hAxes,he]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentMarkedRunCompiler


set_option autoImplicit false
set_option maxRecDepth 6400
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic NativeTapeTemplate

def independentMarkedRuntimeInput (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
    (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)) : Str :=
  tup [rspIndexedRequestInput C₀ d κ L bits i modes tape,rspMarkedPolicyWord prior d marked family,List.ofFn fresh]

/-- The same selected-control word drives both the encrypted public
request and the private axes used after the original first response. -/
theorem independentMarkedRuntimeRecord_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let policy := sourceSubstitution prior d marked family
        let a := sampleRSPTagAxes bits fresh
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        f (independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh) =
          tup [tup [sk,independentMarkedFirstPacket A reference policy a seed],
            A.secondMessage,independentMarkedDiagnosticAxes A policy a] := by
  obtain ⟨compile,hCompile,he⟩ := independentMarkedIndexedPacket_polytime hS reference
  obtain ⟨policy,hPolicy,hp⟩ := rspMarkedPolicyFunction_polytime (fun s => unary (markedPreparationChoice s).val)
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  let args (w : Str) := tup [field 0 w,policy (field 1 w),field 2 w]
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [field 0,policy ∘ field 1,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hField 0
    · exact hPolicy.comp (hField 1)
    · exact hField 2
  refine ⟨compile ∘ args,hCompile.comp hArgs,?_⟩
  intro C₀ d κ L bits i prior modes tape marked family fresh hC hd hK
  let original := rspIndexedRequestInput C₀ d κ L bits i modes tape
  let w := independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh
  let selected := sourceSubstitution prior d marked family
  have hRead (j : Fin 3) : field j w =
      (![original,rspMarkedPolicyWord prior d marked family,List.ofFn fresh] : Fin 3 → Str) j :=
    hF j ![original,rspMarkedPolicyWord prior d marked family,List.ofFn fresh]
  have hArgsVal : args w = independentMarkedIndexedInput C₀ d κ L bits i modes tape selected fresh := by
    simp only [args,hRead]
    change tup [original,policy (rspMarkedPolicyWord prior d marked family),List.ofFn fresh] = _
    rw [hp]
    rfl
  change compile (args w) = _
  rw [hArgsVal]
  exact he C₀ d κ L bits i modes tape selected fresh hC hd hK

def independentMarkedRuntimeMessage {S : QFHEScheme} (κ L bits C₀ d round prior : ℕ) (modes : List RSPComputationMode)
    (tape : Str) (reference : Question 9) (marked : Bool) (family : Option SourceDefectFamily)
    (fresh : Qubits (tagSampleBits bits)) : Str :=
  let i := round / 2
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  if round % 2 = 0 then independentMarkedFirstPacket A reference (sourceSubstitution prior d marked family)
    (sampleRSPTagAxes bits fresh) seed else A.secondMessage

/-- The outgoing message splits off the opaque ciphertext envelope.
Neither the diagnosis axes nor the secret key is supplied to the prover. -/
theorem independentMarkedRuntimeMessage_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits round prior : ℕ) (modes : List RSPComputationMode) (tape : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        f (tup [unary (round % 2),independentMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes tape marked family fresh]) =
          independentMarkedRuntimeMessage (S := S) κ L bits C₀ d round prior modes tape reference marked family fresh := by
  obtain ⟨pack,hPack,hp⟩ := independentMarkedRuntimeRecord_polytime hS reference
  choose field hField hRead using (fun j : Fin 3 => tupField_polytime j)
  obtain ⟨pub,hPub,hP⟩ := tupField_polytime (1 : Fin 2)
  let first := pub ∘ field 0 ∘ pack
  let second := field 1 ∘ pack
  let word : Fin 2 → Str → Str := ![first,second]
  have hWord (j : Fin 2) : PolyTimeComputable (word j) := by
    fin_cases j
    · exact hPub.comp ((hField 0).comp hPack)
    · exact (hField 1).comp hPack
  obtain ⟨f,hf,h⟩ := finiteProgramChoice_polytime word hWord
  refine ⟨f,hf,?_⟩
  intro C₀ d κ L bits round prior modes tape marked family fresh hC hd hK
  let i := round / 2
  let w := independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh
  let j : Fin 2 := ⟨round % 2,Nat.mod_lt _ (by decide)⟩
  let A := rspIndexedRequest C₀ d modes (fun k => rspAttemptCoinsAt S κ L bits k tape) i
  let r := rspAttemptCoinsAt S κ L bits i tape
  let a := sampleRSPTagAxes bits fresh
  let policy := sourceSubstitution prior d marked family
  let sk := (S.gen κ L (List.ofFn r.keygen)).1
  let msg := independentMarkedFirstPacket A reference policy a r
  let axes := independentMarkedDiagnosticAxes A policy a
  have hPackEq : pack w = tup [tup [sk,msg],A.secondMessage,axes] :=
    hp C₀ d κ L bits i prior modes tape marked family fresh hC hd hK
  change f (tup [unary j.val,w]) = _
  rw [h]
  by_cases hEven : round % 2 = 0
  · have hj : j = 0 := Fin.ext hEven
    rw [hj]
    change pub (field 0 (pack w)) = _
    rw [hPackEq,show field 0 (tup [tup [sk,msg],A.secondMessage,axes]) = tup [sk,msg] from hRead 0 ![_,_,_],
      show pub (tup [sk,msg]) = msg from hP ![_,_]]
    simp only [independentMarkedRuntimeMessage,hEven,if_true]
    rfl
  · have hj : j = 1 := Fin.ext (show round % 2 = 1 by omega)
    rw [hj]
    change field 1 (pack w) = _
    rw [hPackEq,show field 1 (tup [tup [sk,msg],A.secondMessage,axes]) = A.secondMessage from hRead 1 ![_,_,_]]
    simp only [independentMarkedRuntimeMessage,hEven,if_false]
    rfl

/-- The extra field is wired as a separate bank. The original runtime
packet and marked policy still use their original source coordinates. -/
def independentMarkedRuntimeTemplate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width)
    (C₀ d κ L bits round : ℕ) (modes : List RSPComputationMode)
    (fresh : Fin (tagSampleBits bits) ↪ Fin width) : Template width :=
  let original := (rspIndexedRequestTemplate size C₀ d κ L bits (round / 2) modes).map (Sum.map id tape)
  let policy := [Sum.inr budget,Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))
  tuple [literal (unary (round % 2)),tuple [original,policy,List.ofFn (Sum.inr ∘ fresh)]]

theorem independentMarkedRuntimeTemplate_instantiate {size width : ℕ} (tape : Fin size ↪ Fin width)
    (budget mark : Fin width) (family : Fin 121 → Fin width) (C₀ d κ L bits round prior : ℕ)
    (modes : List RSPComputationMode) (fresh : Fin (tagSampleBits bits) ↪ Fin width) (x : Qubits width)
    (f : Option SourceDefectFamily) (hBudget : x budget = decide (prior < d))
    (hFamily : ∀ i, x (family i) = decide (sourceDefectFamilyIndex f = i)) :
    instantiate x (independentMarkedRuntimeTemplate tape budget mark family C₀ d κ L bits round modes fresh) =
      tup [unary (round % 2),independentMarkedRuntimeInput C₀ d κ L bits (round / 2) prior modes
        (List.ofFn (x ∘ tape)) (x mark) f (x ∘ fresh)] := by
  have hPlace (w : Template size) : instantiate x (w.map (Sum.map id tape)) = instantiate (x ∘ tape) w := by
    simp only [instantiate,List.map_map]
    apply congrArg (fun f => w.map f)
    funext y
    cases y <;> rfl
  have hFlags : instantiate x
      ([Sum.inr budget,Sum.inr mark] ++ List.ofFn (fun i => Sum.inr (family i))) =
      rspMarkedPolicyWord prior d (x mark) f := by
    simp only [instantiate,List.map_append,List.map_cons,List.map_nil,Sum.elim_inr,hBudget,List.map_ofFn,
      rspMarkedPolicyWord]
    congr 1
    apply congrArg List.ofFn
    exact funext hFamily
  have hFresh : instantiate x (List.ofFn (Sum.inr ∘ fresh)) = List.ofFn (x ∘ fresh) := by
    simp only [instantiate,List.map_ofFn]
    rfl
  simp only [independentMarkedRuntimeTemplate,instantiate_tuple,List.map_cons,List.map_nil,instantiate_literal,
    hPlace,rspIndexedRequestTemplate_instantiate,hFlags,hFresh,independentMarkedRuntimeInput]

/-- Decode the raw first response with the very same private
key/ciphertext record and copy the diagnosis axes selected when that
ciphertext was generated. -/
theorem independentMarkedRuntimeDiagnosis_polytime {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits)),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        let a := sampleRSPTagAxes bits fresh
        let policy := sourceSubstitution prior d marked family
        let sk := (S.gen κ L (List.ofFn seed.keygen)).1
        let msg := independentMarkedFirstPacket A reference policy a seed
        f (tup [independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh,code,raw]) =
          independentMarkedDiagnosticAxes A policy a ++ markedDefectLabelCode (decodeFirstReply S sk code msg raw) := by
  obtain ⟨pack,hPack,hp⟩ := independentMarkedRuntimeRecord_polytime hS reference
  obtain ⟨decode,hDecode,hd⟩ := decodeFirstReply_polytime hS
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let record := pack ∘ field 0
  let packet := field 0 ∘ record
  let key := pair 0 ∘ packet
  let opaquePacket := pair 1 ∘ packet
  let axes := field 2 ∘ record
  let args (w : Str) := tup [key w,field 1 w,opaquePacket w,field 2 w]
  have hRecord := hPack.comp (hField 0)
  have hPacket := (hField 0).comp hRecord
  have hArgs : PolyTimeComputable args := by
    apply tuple_polytime [key,field 1,opaquePacket,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    · exact (hPair 0).comp hPacket
    · exact hField 1
    · exact (hPair 1).comp hPacket
    · exact hField 2
  refine ⟨fun w => axes w ++ markedDefectLabelCode (decode (args w)),
    ((hField 2).comp hRecord).append (markedDefectLabelCode_polytime.comp (hDecode.comp hArgs)),?_⟩
  intro C₀ d κ L bits i prior modes tape code raw marked family fresh hC hp₀ hK
  let seed := rspAttemptCoinsAt S κ L bits i tape
  let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
  let a := sampleRSPTagAxes bits fresh
  let policy := sourceSubstitution prior d marked family
  let keys := S.gen κ L (List.ofFn seed.keygen)
  let cipher := S.enc κ keys.1
    ((independentMarkedFirstQuestion A reference policy a).fixedCode (Question.frameWidth 9)) (List.ofFn seed.encrypt)
  let msg := tup [keys.2,cipher]
  let z := independentMarkedDiagnosticAxes A policy a
  let input := independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh
  let w := tup [input,code,raw]
  have hRead (j : Fin 3) : field j w = (![input,code,raw] : Fin 3 → Str) j := hF j ![input,code,raw]
  have hRec : record w = tup [tup [keys.1,msg],A.secondMessage,z] := by
    change pack (field 0 w) = _
    rw [show field 0 w = input from hRead 0]
    exact hp C₀ d κ L bits i prior modes tape marked family fresh hC hp₀ hK
  have hPkt : packet w = tup [keys.1,msg] := by
    change field 0 (record w) = _
    rw [hRec]
    exact hF 0 ![tup [keys.1,msg],A.secondMessage,z]
  have hAxes : axes w = z := by
    change field 2 (record w) = _
    rw [hRec]
    exact hF 2 ![tup [keys.1,msg],A.secondMessage,z]
  have hKey : key w = keys.1 := by
    change pair 0 (packet w) = _
    rw [hPkt]
    exact hP 0 ![keys.1,msg]
  have hPub : opaquePacket w = msg := by
    change pair 1 (packet w) = _
    rw [hPkt]
    exact hP 1 ![keys.1,msg]
  have hArgsVal : args w = tup [keys.1,code,msg,raw] := by
    simp only [args,hKey,hPub,hRead]
    rfl
  change axes w ++ markedDefectLabelCode (decode (args w)) = z ++ markedDefectLabelCode (decodeFirstReply S keys.1 code msg raw)
  rw [hAxes,hArgsVal]
  exact congrArg (fun t => z ++ markedDefectLabelCode t) (hd keys.1 code keys.2 cipher raw)

/-- A successful kept attempt produces the literal native thirty-six
bit G/B record from its independent inner axes and original raw reply. -/
theorem independentMarkedRuntimeDiagnosis_payload {S : QFHEScheme} (hS : S.Efficient) (reference : Question 9) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (C₀ d κ L bits i prior : ℕ) (modes : List RSPComputationMode) (tape code raw : Str)
        (marked : Bool) (family : Option SourceDefectFamily) (fresh : Qubits (tagSampleBits bits))
        (W : SourceAxisRequest),
        1 ≤ C₀ → 0 < d → d ≤ modes.length →
        let seed := rspAttemptCoinsAt S κ L bits i tape
        let A := rspIndexedRequest C₀ d modes (fun j => rspAttemptCoinsAt S κ L bits j tape) i
        A = .prepare W →
        let a := sampleRSPTagAxes bits fresh
        let policy := sourceSubstitution prior d marked family
        let msg := independentMarkedFirstPacket A reference policy a seed
        let lab := decodeFirstReply S (S.gen κ L (List.ofFn seed.keygen)).1 code msg raw
        f (tup [independentMarkedRuntimeInput C₀ d κ L bits i prior modes tape marked family fresh,code,raw]) =
          markedDefectPayload
            (independentMarkedAxes (markedPreparationChoice policy) W a,markedDefectLabels lab) := by
  obtain ⟨f,hf,h⟩ := independentMarkedRuntimeDiagnosis_polytime hS reference
  refine ⟨f,hf,?_⟩
  intro C₀ d κ L bits i prior modes tape code raw marked family fresh W hC hd hK seed A hA a policy msg lab
  rw [h C₀ d κ L bits i prior modes tape code raw marked family fresh hC hd hK]
  change independentMarkedDiagnosticAxes A policy a ++ markedDefectLabelCode lab = _
  rw [hA]
  rfl

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPhysicalFrontContinuation


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- Expand a native round using its literal raw reports, retaining the same
adaptive verifier and prover on all subsequent rounds. -/
theorem runFrom_some_rawReports (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) (s : RoundStep P.n) (hStep : P.steps[i]? = some s) :
    runFrom (party next accept) P (some [true]) i (k+1) tr ψ =
      ∑ a : Qubits s.outW.length, runFrom (party next accept) P (some [true]) (i+1) k
        (tr ++ [(next tr,List.ofFn a)]) (rawResponse (some s) (next tr) (List.ofFn a) ψ) := by
  have hCoin (z : ℝ) : (∑ _ : Qubits 0, z) = z := by simp
  let continuation (raw : Str) (φ : QState P.n) := runFrom (party next accept) P (some [true])
    (i+1) k (tr ++ [(next tr,raw)]) φ
  change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
    | none => continuation [] ψ
    | some step => ∑ a : Qubits step.outW.length, continuation (List.ofFn a)
        (project step.outW a (runLayered step.circ (loadX step.inW (padEnc (next tr)) ψ)))) = _
  simp only [pow_zero,inv_one,one_mul,hStep,hCoin]
  apply Finset.sum_congr rfl
  intro a _
  rw [show rawResponse (some s) (next tr) (List.ofFn a) ψ = response (some s) (next tr) ψ a from
    rawResponse_reply (some s) (next tr) a ψ]
  rfl

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The actual compiled verifier after passing the source counter has the
canonical retained acceptance mass on the same physical input and wires.
This includes the routed interpreter, all Bell outcomes, and the full
adaptive copy replay on each outcome. -/
theorem rspPublicRoutedSchedule_tagAndCopies (params : PublicSource) (hK : 11 ≤ params.circuit.k)
    (hCompiler : RoutedTagCompilerCorrect f) (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (tr : Transcript) (hLen : tr.length = 2*rspAttemptCount p.calibration p.modes.length p.defect)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hReport : 8*p.side^2 ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (hSetup : ∀ q : Transcript, setup (V.view x tape q) = p.encode)
    (hNext : ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape q))) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params p.side N hK
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N hK copies hM
    let srcRaw := tr.map fun row => row.2.take (V.msgBound x)
    let decode := sourceFirstDecoder p.evalCode
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw
    let next := fun q => (V.next (V.view x tape q)).take (V.msgBound x)
    let accept := fun q => decide (V.output (V.view x tape q) = some [])
    let Q := routedSourceMBQCProver A d copies hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    ∀ (hCount : log.attempts = N) (_hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
      (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup),
    let keep : RSPTagVertex p.side ↪ Fin d.attempts := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let fit : d.attempts*d.tag.stride+p.side*p.side ≤ d.tag.pipeline.data := le_rfl
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let E := CanonicalMBQC.honestPlacement A d copies fit keep
    let C := remapProver ⟨CanonicalMBQC.width p.side copies,T.steps⟩ E
    next tr = rspVerifierTagMessage p.side log →
    (∀ raw : Str, raw.length ≤ V.msgBound x → ∀ tail : Transcript, tail.length = k →
      let prior := tr ++ [(next tr,raw)]
      accept (prior ++ tail) = (rspTagReplyAccepted p.side log raw && validateCopies plans prior.length
        (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x (prior ++ tail))) →
    ∀ ψ : QState (d.tag.width A), TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    let φ := appendZeroState ψ (mbqcVertexCount copies*7)
    runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr φ =
      runFrom (party (T.next axes labels) (T.accept axes labels)) C (some [true]) 0 (k+1) [] φ := by
  intro N A d copies hData srcRaw decode log next accept Q T k hCount hKept hKeep hb hn keep fit axes labels E C hPacket hAccept ψ hReady φ
  let n := d.tag.width A
  let scratch := mbqcVertexCount copies*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let literal := CanonicalMBQC.honestLiteralTag A d fit keep
  let first := remapStep lift literal
  let data := routedComputationBase A d
  let hFit := routedComputationBase_fits A d copies hData
  let steps := placedMBQCSteps (n := n+scratch) data n copies hFit (Nat.le_refl _)
  let front := ((d.sourceSteps A) ++ [d.tag.step A]).map (remapStep lift)
  let send := T.next axes labels
  let flag := T.accept axes labels
  have hC : C.steps = first :: (steps.1 ++ steps.2) := CanonicalMBQC.honestPlacement_steps A d copies hM fit keep
  have hFront : front.length = 2*N+1 := by
    unfold front
    rw [List.length_map,List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  have hSend : send [] = [] := rfl
  have hWidth : (d.tag.step A).outW.length = first.outW.length := by
    unfold first remapStep
    rw [List.length_map,d.tag.step_reportLength A]
    symm
    exact rspTagNativeStep_report_length p.side _
  let liftReport : Qubits (d.tag.step A).outW.length ≃ Qubits first.outW.length :=
    Equiv.arrowCongr (finCongr hWidth) (Equiv.refl Bool)
  have hRawWord (a : Qubits (d.tag.step A).outW.length) : List.ofFn (liftReport a) = List.ofFn a := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hWidth.symm
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      rfl
  have hRawLen (a : Qubits (d.tag.step A).outW.length) : (List.ofFn a).length ≤ V.msgBound x := by
    rw [List.length_ofFn,d.tag.step_reportLength A]
    exact hReport
  rw [rspPublicRoutedSchedule_tagContinuation M B params hK hCompiler N log hCount hKeep hb hn copies hM next accept tr hPacket k ψ hReady]
  rw [runFrom_some_rawReports C send flag 0 k [] φ (show RoundStep C.n from first) (by rw [hC]; rfl)]
  let term (b : Qubits first.outW.length) := runFrom (party send flag) C (some [true]) 1 k [([],List.ofFn b)]
    (rawResponse (some first) [] (List.ofFn b) φ)
  have hReindex : (∑ b, term b) = ∑ a, term (liftReport a) := (liftReport.sum_comp term).symm
  rw [hSend]
  change _ = ∑ b, term b
  rw [hReindex]
  apply Finset.sum_congr rfl
  intro a _
  let raw := List.ofFn a
  let prior := tr ++ [(next tr,raw)]
  let post := appendZeroState (rawResponse (some literal) [] raw ψ) scratch
  have hPrior : prior.length = 2*N+1 := by
    unfold prior
    rw [List.length_append,List.length_singleton,hLen]
  have hSource : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      (prior.map fun row => row.2.take (V.msgBound x)) := by
    change _ = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      ((tr ++ [(next tr,raw)]).map fun row => row.2.take (V.msgBound x))
    simp only [List.map_append,List.map_cons,List.map_nil]
    rw [List.take_of_length_le (show raw.length ≤ V.msgBound x from hRawLen a)]
    exact (frontLog_appendBell S p tape srcRaw raw (by simpa only [srcRaw,List.length_map] using hLen)).1.symm
  have hMessage (tail : Transcript) : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail)
      prior.length p plans (V.next (V.view x tape (prior ++ tail))) := by rw [hPrior]; exact hNext _
  have hEffect := frontEffect_afterBell_clipped S setup V x tape keyTape maskTape p plans prior raw log
    hCols hCap (hSetup prior) hValid hPlans hModes hSource hKept hKeep hM k le_rfl hMessage (hAccept raw (hRawLen a))
  have hProjection : rawResponse (some first) [] raw φ = post := rawResponse_appendZero scratch literal [] raw ψ
  change runFrom (party next accept) Q (some [true]) (2*N+1) k prior post =
    runFrom (party send flag) C (some [true]) 1 k [([],List.ofFn (liftReport a))]
      (rawResponse (some first) [] (List.ofFn (liftReport a)) φ)
  rw [hRawWord,hProjection]
  change runFrom (party next accept) ⟨n+scratch,front ++ (steps.1 ++ steps.2)⟩ (some [true]) (2*N+1) k prior post =
    runFrom (party send flag) ⟨n+scratch,C.steps⟩ (some [true]) 1 k [([],raw)] post
  rw [hC,← hFront]
  have hA := runFrom_placedMBQC_marginal_after_prefix data n copies hFit le_rfl front next accept k prior post
  have hB := runFrom_placedMBQC_marginal_after_prefix data n copies hFit le_rfl [first] send flag k [([],raw)] post
  exact hA.trans ((congrArg (fun effect => (effect * referenceMarginal (mbqcSplitPlacement (mbqcVertexCount copies) data n
    hFit le_rfl) (Matrix.vecMulVec post (star post))).trace.re) hEffect).trans hB.symm)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedIdealController


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord
open MBQCSharedRecords

noncomputable section

/-- The retained controller dispatches the original edge and terminal
commands on every subsequent raw transcript. -/
theorem retainedNext_dispatch (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (tr : Transcript) :
    CopyReplayDispatch plans keys mask V x tr 0 (retainedNext plans keys mask V x tr) := by
  let copies := mbqcVerifierCopies 0 0 0 plans
  let E := mbqcPlanEdgeRounds plans
  unfold CopyReplayDispatch
  dsimp only
  simp only [Nat.zero_add,Nat.sub_zero]
  constructor
  · intro _ hBefore
    let sizes := copies.map MBQCVerifierCopy.rounds
    have hSizes : sizes.sum = E := by
      dsimp only [sizes,copies,E,mbqcPlanEdgeRounds]
      rw [mbqcVerifierCopies_orderedRounds]
    have hFit : tr.length < sizes.sum := hSizes.symm ▸ hBefore
    obtain ⟨j,hIndex,hRound⟩ := mbqcCopyAtRound_within hFit
    let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
    let es := brickworkEdges copies[i].layout.rows copies[i].layout.columns
    let slot := mbqcCopyAtRound sizes tr.length
    have hLocal : slot.2 < es.length := by
      change slot.2 < (copies.map MBQCVerifierCopy.rounds)[j.val]'j.isLt at hRound
      rw [List.getElem_map] at hRound
      exact hRound
    let e := es[slot.2]
    have hAt := List.getElem?_eq_getElem hLocal
    refine ⟨i,e,hIndex,hAt,?_⟩
    unfold retainedNext
    dsimp only
    rw [if_pos hBefore]
    have hGet (z : MBQCVerifierCopy) : copies.getD slot.1 z = copies[i] := by
      rw [hIndex,List.getD_eq_getElem _ _ i.isLt]
      rfl
    change ((copies.getD slot.1 _).layout.replay (copies.getD slot.1 _).choice keys mask V x tr).edgeMessage
      ((brickworkEdges (copies.getD slot.1 _).layout.rows (copies.getD slot.1 _).layout.columns).getD slot.2 (.vertical 0 0)) = _
    rw [hGet]
    change _ = (copies[i].layout.replay copies[i].choice keys mask V x tr).edgeMessage e
    rw [List.getD_eq_getElem _ _ hLocal]
  · intro hAfter hWithin
    let sizes := copies.map MBQCVerifierCopy.terminalRounds
    obtain ⟨j,hIndex,_⟩ := mbqcCopyAtRound_within (show tr.length-E < sizes.sum from hWithin)
    let i : Fin copies.length := ⟨j.val,by simpa only [sizes,List.length_map] using j.isLt⟩
    let slot := mbqcCopyAtRound sizes (tr.length-E)
    refine ⟨i,slot.2,Prod.ext hIndex rfl,?_⟩
    unfold retainedNext
    dsimp only
    rw [if_neg (Nat.not_lt.mpr hAfter)]
    have hGet (z : MBQCVerifierCopy) : copies.getD slot.1 z = copies[i] := by
      rw [hIndex,List.getD_eq_getElem _ _ i.isLt]
      rfl
    change List.ofFn ((bitsEquivFin 2).symm ((ZMod.finEquiv 4).symm
      (downgradeCommand (((copies.getD slot.1 _).layout.replay (copies.getD slot.1 _).choice keys mask V x tr).outputKey
        (copies.getD slot.1 _).layout.columns slot.2).1
        (((copies.getD slot.1 _).layout.replay (copies.getD slot.1 _).choice keys mask V x tr).outputKey
          (copies.getD slot.1 _).layout.columns slot.2).2))) = _
    rw [hGet]

/-- Every compact path of the retained controller executes the ordered
edge and terminal commands reconstructed from its own raw reports. -/
theorem retainedNext_compact_records (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    let next := retainedNext plans keys mask V x
    let hData : 0+mbqcVertexCount copies ≤ m := Nat.zero_add _ ▸ le_rfl
    let hWork : m+mbqcVertexCount copies*7 ≤ P.n := le_rfl
    let bank := MBQCCopyBanks.bank 0 m copies hData hWork
    ∀ a : Path P 0 k,
      let actual := adaptiveRecords P next 0 k a []
      actual = placedRecords bank (jobs copies (replay plans 0 keys mask V x (actual.map Prod.snd))) := by
  intro copies m P k next hData hWork bank a
  refine adaptiveRecords_eq_of_dispatch plans keys mask V x P (retainedNext plans keys mask V x) 0 [] 0 m hData hWork
    hCols hCap (fun past _ => retainedNext_dispatch plans keys mask V x past) a ?_
  intro placed j hj
  let fields := replay plans 0 keys mask V x ((adaptiveRecords P (retainedNext plans keys mask V x) 0 k a []).map Prod.snd)
  have hLen := congrArg List.length (steps_match 0 m copies hData hWork fields)
  change ((placedRecords bank (jobs copies fields)).map Prod.fst).length = ((placed.1 ++ placed.2).map some).length at hLen
  simp only [List.length_map,placedRecords_length copies bank fields hCols] at hLen
  have hj' : j < (placed.1 ++ placed.2).length := hLen ▸ hj
  let steps := placed.1 ++ placed.2
  change (steps.map some)[j]? = some (steps[0+j]?)
  rw [Nat.zero_add,List.getElem?_map,List.getElem?_eq_getElem hj']
  rfl

/-- The compact prover's step list ends exactly after the last terminal command. -/
theorem retainedNext_compact_clock (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x : Str)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    (compactMBQCProver (dimensions plans)).steps.length =
      mbqcPlanEdgeRounds plans + ((dimensions plans).map Prod.fst).sum := by
  let copies := dimensions plans
  let m := mbqcPlanVertices plans
  let P := compactMBQCProver copies
  let hData : 0+mbqcVertexCount copies ≤ m := Nat.zero_add _ ▸ le_rfl
  let hWork : m+mbqcVertexCount copies*7 ≤ P.n := le_rfl
  let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies hData hWork
  let B := replay plans 0 [] [] V x []
  have hLen := congrArg List.length (steps_match 0 m copies hData hWork B)
  change ((placedRecords bank (jobs copies B)).map Prod.fst).length = (P.steps.map some).length at hLen
  change P.steps.length = (copies.map MBQCDimensions.edgeRounds).sum + (copies.map Prod.fst).sum
  simpa only [List.length_map,placedRecords_length copies bank B hCols] using hLen.symm

/-- The retained-key controller accepts an ideal product copy input with
unit probability, independently of the source transcript that supplied
its keys. -/
theorem retainedNext_compact_acceptMass (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    let copies := dimensions plans
    let _m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    runFrom (party (retainedNext plans keys mask V x) (validateCopies plans 0 keys mask V x)) P (some [true]) 0 k [] initial =
      bornWeight initial := by
  intro copies m P k initial
  exact compact_checks_acceptMass plans keys mask V x (retainedNext plans keys mask V x) [] k
    (retainedNext_compact_records plans keys mask V x hCap hCols)

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPIndependentForcedTape


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 950000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativePacket NativeTapeTemplate
open scoped Classical

/-- The original private tape is followed by one new independently
uniform eight-axis field per original attempt. -/
def independentForcedTapeEquiv (original attempts bits : ℕ) :
    Qubits (original + attempts * tagSampleBits bits) ≃
      Qubits original × (Fin attempts → Qubits (tagSampleBits bits)) :=
  (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ Bool).trans
      (Equiv.prodCongr (Equiv.refl _) (rspCoinTapeBlocks attempts (tagSampleBits bits))))

/-- The placed old tape does not include any fresh forced draw. -/
def independentForcedOriginalWires {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) : Fin original ↪ Fin m :=
  (coreWire original (attempts * tagSampleBits bits)).trans e

/-- Select only the new field for the current original attempt. -/
def independentForcedAttemptWires {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (i : Fin attempts) :
    Fin (tagSampleBits bits) ↪ Fin m :=
  let index : Fin (tagSampleBits bits) ↪ Fin (attempts * tagSampleBits bits) :=
    ⟨fun j => finProdFinEquiv (i,j),fun _ _ h => (Prod.mk.inj (finProdFinEquiv.injective h)).2⟩
  index.trans ((packetWire original (attempts * tagSampleBits bits)).trans e)

theorem independentForcedTapeEquiv_original {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (x : Qubits m) :
    (independentForcedTapeEquiv original attempts bits (x ∘ e)).1 =
      x ∘ independentForcedOriginalWires e := rfl

theorem independentForcedTapeEquiv_current {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (i : Fin attempts) (x : Qubits m) :
    (independentForcedTapeEquiv original attempts bits (x ∘ e)).2 i =
      x ∘ independentForcedAttemptWires e i := rfl

theorem independentForcedAttemptWires_disjoint {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m) (i : Fin attempts)
    (j : Fin original) (a : Fin (tagSampleBits bits)) :
    independentForcedOriginalWires e j ≠ independentForcedAttemptWires e i a := by
  intro he
  have h := congrArg Fin.val (e.injective he)
  change j.val = original + (finProdFinEquiv (i,a)).val at h
  have hj := j.isLt
  omega

/-- Hadamards on the joint private tape give exactly independent fair
original and auxiliary fields. The body may depend on them and on all
other reports, provided it preserves the tape itself. -/
theorem independentForcedTape_event {m original attempts bits : ℕ}
    (e : Fin (original + attempts * tagSampleBits bits) ↪ Fin m)
    (body : Layered m) (event : Qubits m → Bool)
    (preserved : ∀ a x, runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x ≠ 0 → x ∘ e = a) :
    let ψ := runLayered body (runLayered (fairTapeCircuit e) (zeroState m))
    let tape := independentForcedTapeEquiv original attempts bits
    let branch (orig : Qubits original) (fresh : Fin attempts → Qubits (tagSampleBits bits)) :=
      runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) (tape.symm (orig,fresh))))
    (∑ x : Qubits m, if event x then ‖ψ x‖^2 else 0) =
      (2 ^ original : ℝ)⁻¹ * (2 ^ (attempts * tagSampleBits bits) : ℝ)⁻¹ *
        ∑ orig : Qubits original, ∑ fresh : Fin attempts → Qubits (tagSampleBits bits),
          ∑ x : Qubits m, if event x then ‖branch orig fresh x‖^2 else 0 := by
  intro ψ tape branch
  have h := fairTapeCircuit_event e body (fun x => x ∘ e) event preserved
  dsimp only at h
  rw [h]
  let value (t : Qubits original × (Fin attempts → Qubits (tagSampleBits bits))) :=
    ∑ x : Qubits m, if event x then ‖branch t.1 t.2 x‖^2 else 0
  have hSum : (∑ a, value (tape a)) = ∑ orig, ∑ fresh, value (orig,fresh) := by
    rw [tape.sum_comp value,Fintype.sum_prod_type]
  have hValue (a : Qubits (original + attempts * tagSampleBits bits)) : value (tape a) =
      ∑ x : Qubits m, if event x then
        ‖runLayered body (basisAmplitudes (Steane.replaceBits e (fun _ => false) a)) x‖^2 else 0 := by
    simp only [value,branch,Prod.eta,Equiv.symm_apply_apply]
  simp_rw [← hValue]
  rw [hSum,pow_add,mul_inv_rev]
  change ((2 : ℝ) ^ (attempts * tagSampleBits bits))⁻¹ * ((2 : ℝ)^original)⁻¹ *
      (∑ orig, ∑ fresh, value (orig,fresh)) =
    ((2 : ℝ)^original)⁻¹ * ((2 : ℝ) ^ (attempts * tagSampleBits bits))⁻¹ *
      (∑ orig, ∑ fresh, value (orig,fresh))
  ring

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedIdealMass


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement HonestSourceEval MBQCPadWord
open NativeRoundSerializer IndependentEnsembleHybrid
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

omit [NeZero r] in
theorem tagLabelLog_banks (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Str) :
    let log := rspTagLabelLog r axes labels
    (∀ p ∈ log.retained, p.attempt < log.attempts) ∧ (log.retained.map RSPRetainedPreparation.attempt).Nodup := by
  intro log
  constructor
  · simp only [log,rspTagLabelLog,List.mem_reverse,List.mem_map]
    rintro p ⟨i,_,rfl⟩
    exact i.isLt
  · simp only [log,rspTagLabelLog,List.map_reverse,List.nodup_reverse,List.map_map]
    exact (List.nodup_finRange _).map Fin.val_injective

private theorem cvqcPrivate7_ofFn_getD {n : ℕ} (b : Qubits n) (i : Fin n) : (List.ofFn b).getD i.val false = b i := by
  rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),List.getElem_ofFn]

private theorem cvqcPrivate7_runFrom_remap_equiv (P : Prover) {n : ℕ} (e : Fin P.n ≃ Fin n)
    (next : Transcript → Str) (accept : Transcript → Bool) (i k : ℕ) (tr : Transcript) (ψ : QState n) :
    runFrom (party next accept) (remapProver P e.toEmbedding) (some [true]) i k tr ψ =
      runFrom (party next accept) P (some [true]) i k tr (fun y => ψ (y ∘ e.symm)) := by
  let split := wireSubsetBasisEquiv e.toEmbedding
  let Out := {j : Fin n // j ∉ Set.range e.toEmbedding}
  let _ : IsEmpty Out := ⟨fun j => j.property (e.surjective j.val)⟩
  let s : Out → Bool := fun _ => false
  have hFiber (u : Qubits P.n) : split.symm (u,s) = u ∘ e.symm := by
    funext j
    obtain ⟨j,rfl⟩ := e.surjective j
    have h := congrArg Prod.fst (split.apply_symm_apply (u,s))
    change (split.symm (u,s)) ∘ e = u at h
    simpa only [Function.comp_apply,Equiv.symm_apply_apply] using congrFun h j
  have h := runFrom_remapProver P e.toEmbedding next accept i k tr ψ
  change _ = ∑ z : Out → Bool, runFrom (party next accept) P (some [true]) i k tr (fun u => ψ (split.symm (u,z))) at h
  rw [h,Finset.sum_eq_single s]
  · have hφ : (fun u => ψ (split.symm (u,s))) = fun y => ψ (y ∘ e.symm) := by
      funext u
      rw [hFiber]
    rw [hφ]
  · intro j _ hj
    exact (hj (Subsingleton.elim _ _)).elim
  · exact fun h => (h (Finset.mem_univ s)).elim

/-- An ideal chronological retained product passes the complete canonical
Bell and MBQC experiment, provided its source axes have the announced
copy modes. The scalar covers both normalized and weighted ideal branches. -/
theorem retainedController_ideal_product (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9) (scale : ℂ)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let ψ : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r, sourceBankAmplitude (axes (rspTagVertexOrder r v))
      (labels (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))) * scale
    (quad (T.effect log) ψ).re = bornWeight ψ := by
  intro log T ψ
  let copies := dimensions plans
  let m := mbqcPlanVertices plans
  let n := r*r*9+r*r
  let scratch := m*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let equiv : Fin (CanonicalMBQC.width r copies) ≃ Fin (n+scratch) := finCongr (Nat.add_assoc _ _ _).symm
  let E := equiv.toEmbedding
  let words := fun i => List.ofFn (labels i)
  let hKeep : r*r ≤ log.retained.length := tagLabelLog_keep axes words
  let b := tagLabelLog_banks axes words
  let keep := rspTagChosenAttempts r log hKeep b.1 b.2
  let bank : (Fin log.attempts × Fin 9) ↪ Fin n := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ _))
  let output : RSPTagVertex r ↪ Fin n := (rspTagVertexOrder r).toEmbedding.trans (wireOffset (r*r*9) le_rfl)
  have hApart (i : Fin log.attempts × Fin 9) (v : RSPTagVertex r) : bank i ≠ output v := by
    intro h
    have hn := congrArg Fin.val h
    have hi : (finProdFinEquiv i).val < r*r*9 := (finProdFinEquiv i).isLt
    change (finProdFinEquiv i).val = r*r*9 + (rspTagVertexOrder r v).val at hn
    omega
  have hKeepIndex (v : RSPTagVertex r) : keep v = rspTagVertexOrder r v := by
    apply Fin.ext
    change (keptAtTagVertex r log hKeep v).attempt = (rspTagVertexOrder r v).val
    rw [tagLabelLog_entry]
  let unused : QState n := fun y => scale * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
  have hUnused (y : Qubits n) (v : RSPTagVertex r) (j : Fin 9) (c : Bool) :
      unused (Function.update y (bank (keep v,j)) c) = unused y := by
    have hOff (t : Fin (r*r)) : Fin.natAdd (r*r*9) t ≠ bank (keep v,j) := by
      intro h
      have hv := congrArg Fin.val h
      have hb : (finProdFinEquiv (keep v,j)).val < r*r*9 := (finProdFinEquiv (keep v,j)).isLt
      change r*r*9+t.val = (finProdFinEquiv (keep v,j)).val at hv
      omega
    have he : Function.update y (bank (keep v,j)) c ∘ Fin.natAdd (r*r*9) = y ∘ Fin.natAdd (r*r*9) := by
      funext t
      exact Function.update_of_ne (hOff t) c y
    unfold unused
    rw [he]
  let input := chronologicalBankInput r log hKeep b.1 b.2 bank unused
  have hInput : input = appendZeroState ψ (r*r) := by
    funext y
    have hBank (v : RSPTagVertex r) (j : Fin 9) : bank (keep v,j) = Fin.castAdd (r*r) (rspTagReferenceOrder r (v,j)) := by
      rw [hKeepIndex]
      rfl
    change (∏ v : RSPTagVertex r, sourceBankAmplitude (keptAtTagVertex r log hKeep v).axes (keptAtTagVertex r log hKeep v).label
      (fun j => y (bank (keep v,j)))) * unused y = ψ (y ∘ Fin.castAdd (r*r)) * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
    simp only [hBank,unused,ψ,Function.comp_apply,mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [show keptAtTagVertex r log hKeep v = _ from tagLabelLog_entry axes words v]
    simp only [words,cvqcPrivate7_ofFn_getD]
  let low := rspTagRoutedStep bank keep output hApart
  let canon := CanonicalMBQC.tag r copies
  let high := remapStep E canon
  have hHigh : remapStep lift low = high := by
    unfold low high canon CanonicalMBQC.tag
    rw [rspTagRoutedStep_remap,rspTagRoutedStep_remap]
    have hOutput : output.trans lift = (CanonicalMBQC.output r copies).trans E := by
      apply Function.Embedding.ext
      intro v
      apply Fin.ext
      rfl
    have hRef (v : RSPTagVertex r) (j : Fin 9) : (bank.trans lift) (keep v,j) =
        ((CanonicalMBQC.original r copies).trans E) (rspTagVertexOrder r v,j) := by
      rw [hKeepIndex]
      apply Fin.ext
      rfl
    exact rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOutput _ _ hRef
  let send := T.next (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
  let flag := T.accept (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
  let P := remapProver ⟨CanonicalMBQC.width r copies,T.steps⟩ E
  let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
  have hData : r*r*9+mbqcVertexCount copies ≤ n := Nat.add_le_add_left hM _
  let steps := placedMBQCSteps (n := n+scratch) (r*r*9) n copies hData (Nat.le_refl _)
  have hSteps : P.steps = high :: (steps.1 ++ steps.2) := by
    have hApart (a : Fin (r*r) × Fin 9) (v : RSPTagVertex r) :
        ((CanonicalMBQC.original r copies).trans E) a ≠ ((CanonicalMBQC.output r copies).trans E) v := by
      intro hv
      have hx := congrArg Fin.val hv
      have ha := (finProdFinEquiv a).isLt
      change (finProdFinEquiv a).val = r*r*9+(rspTagVertexOrder r v).val at hx
      omega
    have hWork : n+mbqcVertexCount copies*7 ≤ CanonicalMBQC.width r copies := by
      dsimp only [n,CanonicalMBQC.width,CanonicalMBQC.work]
      omega
    have hSplit : (mbqcSplitPlacement (n := CanonicalMBQC.width r copies) (mbqcVertexCount copies)
        (r*r*9) n hData hWork).trans E =
        mbqcSplitPlacement (n := n+scratch) (mbqcVertexCount copies) (r*r*9) n hData le_rfl := by
      apply Function.Embedding.ext
      intro j
      apply Fin.ext
      change (mbqcSplitPlacement (n := CanonicalMBQC.width r copies) (mbqcVertexCount copies)
        (r*r*9) n hData hWork j).val = (mbqcSplitPlacement _ _ _ hData le_rfl j).val
      rw [mbqcSplitPlacement_val,mbqcSplitPlacement_val]
    have hh := canonicalMBQC_steps_remap copies hM E (r*r*9) n hData le_rfl hApart hSplit
    dsimp only at hh
    refine hh.trans (congrArg (· :: (steps.1 ++ steps.2)) ?_)
    exact (rspTagRoutedStep_remap E _ _ _ _).symm
  have hTail : (steps.1 ++ steps.2).length = k := by
    have h := placedMBQCSteps_length (n := n+scratch) (r*r*9) n copies hData le_rfl
    change steps.1.length = _ ∧ steps.2.length = _ at h
    rw [List.length_append,h.1,h.2]
    congr 1
    congr 1
    apply List.ext_getElem
    · simp only [List.length_map]
    · intro j hj _
      have hi : j < copies.length := by simpa only [List.length_map] using hj
      have hPos : 0 < (copies[j]'hi).2 := hCols ⟨j,hi⟩
      simp only [List.getElem_map,MBQCDimensions.terminalRounds,if_pos hPos]
  have hTotal : T.steps.length = k+1 := by
    have hp : P.steps.length = T.steps.length := List.length_map ..
    rw [← hp,hSteps,List.length_cons,hTail]
  have hInit : (fun y => appendZeroState input scratch (y ∘ equiv.symm)) =
      appendZeroState ψ (CanonicalMBQC.work r copies) := by
    funext y
    rw [hInput]
    change (ψ ((y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.castAdd (r*r)) *
        zeroState (r*r) ((y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.natAdd (r*r*9))) *
      zeroState scratch ((y ∘ equiv.symm) ∘ Fin.natAdd n) = _
    have hLeft : (y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.castAdd (r*r) = y ∘ Fin.castAdd (r*r+scratch) := by
      funext j
      apply congrArg y
      apply Fin.ext
      rfl
    have hMiddle : (y ∘ equiv.symm ∘ Fin.castAdd scratch) ∘ Fin.natAdd (r*r*9) =
        (y ∘ Fin.natAdd (r*r*9)) ∘ Fin.castAdd scratch := by
      funext j
      apply congrArg y
      apply Fin.ext
      rfl
    have hRight : (y ∘ equiv.symm) ∘ Fin.natAdd n = (y ∘ Fin.natAdd (r*r*9)) ∘ Fin.natAdd (r*r) := by
      funext j
      apply congrArg y
      apply Fin.ext
      change (r*r*9+r*r)+j.val = r*r*9+(r*r+j.val)
      rw [Nat.add_assoc]
    rw [hLeft,hMiddle,hRight,mul_assoc]
    change ψ (y ∘ Fin.castAdd (r*r+scratch)) * appendZeroState (zeroState (r*r)) scratch (y ∘ Fin.natAdd (r*r*9)) = _
    rw [appendZeroState_zeroState]
    rfl
  have hMode : ∀ i : Fin m, ∃ c : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis c := by
    intro i
    rw [tagLabelLog_entry]
    simp only [Equiv.apply_symm_apply]
    exact hModes i
  let compact := compactMBQCProver copies
  let initial : QState compact.n := appendZeroState (rspMBQCPaddedInput log m keyTape) scratch
  have hInitial : initial = TrapCopy.wireProduct (inputKet (n := compact.n) plans (rspMBQCKeyList log m keyTape)) :=
    appendZeroState_inputKet log plans hKeep hM keyTape scratch hMode
  have hNorm : bornWeight initial = 1 := (appendZeroState_bornWeight _ _).trans (rspMBQCPaddedInput_bornWeight log hKeep hM keyTape)
  have hCompact (raw : Str) : runFrom (party send flag) compact (some [true]) 0 k [([],raw)] initial =
      if rspTagReplyAccepted r log raw then 1 else 0 := by
    rw [runFrom_eq_adaptiveEffect]
    have h := retainedController_effect_afterBell plans hM V x keyTape maskTape log hKeep raw k
    change adaptiveEffect compact send flag 0 k [([],raw)] = _ at h
    rw [h]
    by_cases hRaw : rspTagReplyAccepted r log raw = true
    · rw [if_pos hRaw,if_pos hRaw,← runFrom_eq_adaptiveEffect,hInitial]
      have hAccept := retainedNext_compact_acceptMass plans (rspMBQCKeyList log m keyTape) maskTape V x hCap hCols
      exact hAccept.trans ((congrArg bornWeight hInitial).symm.trans hNorm)
    · rw [if_neg hRaw,if_neg hRaw]
      simp [quad]
  have hBranch (raw : Str) : runFrom (party send flag) P (some [true]) 1 k [([],raw)]
      (rawResponse (some high) [] raw (appendZeroState input scratch)) =
        if rspTagReplyAccepted r log raw then bornWeight (rawResponse (some low) [] raw input) else 0 := by
    have hProj : rawResponse (some high) [] raw (appendZeroState input scratch) =
        appendZeroState (rawResponse (some low) [] raw input) scratch := by
      rw [← hHigh]
      exact rawResponse_appendZero scratch low [] raw input
    have h := rspIdealRoutedReply_MBQCContinuation log hKeep b.1 b.2 bank output hApart (r*r*9)
      (fun _ => rfl) unused hUnused raw keyTape copies hM (Nat.add_le_add_left hM _) [high] send flag k [([],raw)]
    let projected := rawResponse (some low) [] raw input
    change runFrom (party send flag) P (some [true]) 1 k [([],raw)] _ = _
    rw [hProj]
    have hLoad : loadX [] (padEnc []) input = input := by
      unfold loadX
      have hm (i : Fin n) : xmask [] (padEnc []) i = false := rfl
      simp only [hm,Bool.xor_false]
    have hp : projected = (fun y => if low.outW.map y = raw then runLayered low.circ input y else 0) := by
      change (fun y => if low.outW.map y = raw then runLayered low.circ (loadX [] (padEnc []) input) y else 0) = _
      rw [hLoad]
    change runFrom (party send flag) ⟨n+scratch,P.steps⟩ (some [true]) 1 k [([],raw)] (appendZeroState projected scratch) = _
    rw [hSteps]
    rw [hp]
    refine h.trans ?_
    rw [← hp]
    change bornWeight projected * runFrom (party send flag) compact (some [true]) 0 k [([],raw)] initial = _
    rw [hCompact]
    split <;> simp [projected]
  have hEff := T.effect_run log hKeep ψ
  change (quad (T.effect log) ψ).re = runFrom (party send flag) ⟨CanonicalMBQC.width r copies,T.steps⟩
    (some [true]) 0 T.steps.length [] (appendZeroState ψ (CanonicalMBQC.work r copies)) at hEff
  have hh := cvqcPrivate7_runFrom_remap_equiv ⟨CanonicalMBQC.width r copies,T.steps⟩ equiv send flag 0 T.steps.length [] (appendZeroState input scratch)
  rw [hInit] at hh
  rw [hEff,← hh,hTotal,runFrom_some_rawReports P send flag 0 k [] (appendZeroState input scratch) high (by rw [hSteps]; rfl)]
  have hSend : send [] = [] := rfl
  simp only [hSend,Nat.zero_add,List.nil_append,hBranch]
  let lifted := outcomeRemap lift low
  have hWord (a : Qubits low.outW.length) : List.ofFn (lifted a) = List.ofFn a := outcomeRemap_word lift low a
  rw [← hHigh]
  let term (a : Qubits (remapStep lift low).outW.length) :=
    if rspTagReplyAccepted r log (List.ofFn a) then bornWeight (rawResponse (some low) [] (List.ofFn a) input) else 0
  change (∑ a, term a) = _
  rw [← lifted.sum_comp term]
  have hTerm (a : Qubits low.outW.length) : term (lifted a) =
      if rspTagReplyAccepted r log (List.ofFn a) then bornWeight (response (some low) [] input a) else 0 := by
    unfold term
    rw [hWord]
    exact if_congr Iff.rfl (congrArg bornWeight (rawResponse_reply (some low) [] a input)) rfl
  simp only [hTerm]
  change (∑ a : Qubits low.outW.length, if rspTagReplyAccepted r log (List.ofFn a) then
    bornWeight (project low.outW a (runLayered low.circ (loadX low.inW (padEnc []) input))) else 0) = _
  rw [← nativeRoundEffect_evaluate low [] (rspTagReplyAccepted r log) input]
  rw [rspTagRoutedStep_effect]
  let ports := rspTagIncidenceWire r bank keep
  let tag := rspTagNativeStep r ports
  have hAccepted (a : Qubits tag.outW.length) :
      rspTagReplyAccepted r log (List.ofFn a) = false → response (some tag) [] input a = 0 := by
    intro hBad
    have hLoad : loadX [] (padEnc []) input = input := by
      unfold loadX
      have hm (i : Fin n) : xmask [] (padEnc []) i = false := rfl
      simp only [hm,Bool.xor_false]
    funext y
    rw [← rawResponse_reply (some tag) [] a input]
    change (if tag.outW.map y = List.ofFn a then runLayered tag.circ (loadX [] (padEnc []) input) y else 0) = _
    rw [hLoad]
    split
    · rename_i hy
      by_contra hn
      have hh := chronologicalTagReport_accepted r log hKeep b.1 b.2 bank unused hUnused y hn
      change rspTagReplyAccepted r log (tag.outW.map y) = true at hh
      rw [hy,hBad] at hh
      exact Bool.noConfusion hh
    · rfl
  rw [nativeRoundEffect_evaluate]
  trans ∑ a : Qubits tag.outW.length, bornWeight (response (some tag) [] input a)
  · apply Finset.sum_congr rfl
    intro a _
    cases he : rspTagReplyAccepted r log (List.ofFn a)
    · have hResult : bornWeight (response (some tag) [] input a) = 0 := by
        rw [hAccepted a he]
        simp [bornWeight]
      simp only [Bool.false_eq_true,if_false,hResult]
    · rfl
  · change ∑ a : Qubits tag.outW.length, bornWeight (project tag.outW a (runLayered tag.circ (loadX tag.inW (padEnc []) input))) = _
    rw [bornWeight_sum_project]
    exact (runLayered_preserves_born_weight _ _).trans ((bornWeight_loadX _ _ _).trans
      ((congrArg bornWeight hInput).trans (appendZeroState_bornWeight _ _)))

/-- The entire retained native preparation suffix accepts the ideal
labeled nine-qubit ensemble with probability one. -/
theorem retainedController_ideal (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    (Ensemble.sequence (r*r) (fun i => idealPreparationEnsemble (axes i))).evaluate (rspRetainedTest T.effect axes) = 1 := by
  intro T
  let e (i : Fin (r*r)) := idealPreparationEnsemble (axes i)
  let ensemble := Ensemble.sequence (r*r) e
  let One (_ : RSPAttemptLog) : Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ := 1
  have hOne : rspRetainedTest One axes = fun _ => 1 := by
    funext word
    ext a b
    simp [rspRetainedTest,One,Matrix.one_apply,Matrix.submatrix_apply,(rspTagPowerBasis r).injective.eq_iff]
  have hMass : ensemble.mass = 1 := sequence_mass _ _ (fun i => idealPreparationEnsemble_mass (axes i))
  change ensemble.evaluate (rspRetainedTest T.effect axes) = _
  calc
    _ = ensemble.evaluate (rspRetainedTest One axes) := by
      unfold ensemble
      rw [rspRetainedTest_evaluate,rspRetainedTest_evaluate]
      apply Finset.sum_congr rfl
      intro labels _
      let ψ (u : Qubits (r*r*9)) := ∏ v : RSPTagVertex r,
        (e (rspTagVertexOrder r v)).vec (labels (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))
      let c : ℂ := Real.sqrt (((2 : ℝ)^9)⁻¹)
      let scale := c^(r*r)
      have hVec : ψ = fun u => (∏ v : RSPTagVertex r, sourceBankAmplitude (axes (rspTagVertexOrder r v))
          (labels (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))) * scale := by
        funext u
        unfold ψ e
        simp only [idealPreparationEnsemble_vec,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib]
        rw [mul_comm,Finset.prod_const,Finset.card_univ,Fintype.card_congr (rspTagVertexOrder r),Fintype.card_fin]
      let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
      change (quad (T.effect log) ψ).re = (quad 1 ψ).re
      have hWeight : (quad 1 ψ).re = bornWeight ψ := by
        simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight,
          Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
      rw [hWeight,hVec]
      exact retainedController_ideal_product plans hM V x keyTape maskTape hCap hCols axes labels scale hModes
    _ = 1 := by rw [hOne,Ensemble.evaluate_one,hMass,Complex.one_re]

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPhysicalFrontTape


set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- All raw words on a native path survive a cap covering the scheduled
report widths. This applies to every branch, including zero-mass ones. -/
theorem pathTranscript_take_reports (P : Prover) (message : ℕ → Str) (cap : ℕ)
    (hReport : ∀ s ∈ P.steps, s.outW.length ≤ cap) (i k : ℕ) (a : Path P i k) :
    (pathTranscript P message i k a).map (fun row => row.2.take cap) =
      (pathTranscript P message i k a).map Prod.snd := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    obtain ⟨head,tail⟩ := a
    have hLen (s : Option (RoundStep P.n)) (he : P.steps[i]? = s) (a : Outcome s) : (reply s a).length ≤ cap := by
      cases s with
      | none => exact Nat.zero_le _
      | some s =>
        change Qubits s.outW.length at a
        change (List.ofFn a).length ≤ cap
        rw [List.length_ofFn]
        exact hReport s (List.mem_of_getElem? he)
    change (reply P.steps[i]? head).take cap :: _ = reply P.steps[i]? head :: _
    rw [List.take_of_length_le (hLen _ rfl head),ih]

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing IndependentEnsembleHybrid
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

theorem bankState_tagReady {r : ℕ} (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (states : Fin d.attempts → QState d.attempt.n) :
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) (d.bankState A states) := by
  apply d.tagInterpreterReady A
  intro y hy j hj
  have h : ∀ w, (¬∃ i k, d.attemptWire A i k = w) → y w = false := by
    by_contra hh
    apply hy
    unfold HonestRSPSchedule.bankState
    rw [if_neg hh,mul_zero]
  apply h j
  rintro ⟨i,k,rfl⟩
  exact hj (d.attemptWire_in_data A i k)

theorem routedSourceMBQC_tag_lookup {r : ℕ} (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
    (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data) :
    let scratch := mbqcVertexCount copies*7
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) scratch)
    (routedSourceMBQCProver A d copies hData).steps[2*d.attempts]? = some (remapStep lift (d.tag.step A)) := by
  intro scratch lift
  let core := d.sourceSteps A ++ [d.tag.step A]
  have hLen : core.length = 2*d.attempts+1 := by
    unfold core
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
  let placed := placedMBQCSteps (n := d.tag.width A+scratch) (routedComputationBase A d) (d.tag.width A) copies
    (routedComputationBase_fits A d copies hData) (Nat.le_refl _)
  change ((core.map (remapStep lift)) ++ (placed.1 ++ placed.2))[2*d.attempts]? = _
  rw [List.getElem?_append_left (by rw [List.length_map,hLen]; omega),List.getElem?_map]
  have hAt : core[2*d.attempts]? = some (d.tag.step A) := by
    unfold core
    rw [← d.sourceSteps_length A,List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  rw [hAt]
  rfl

private theorem cvqcPrivate8_runFrom_terminal_false (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) (h : ∀ tail : Transcript, tail.length = k → accept (tr ++ tail) = false) :
    runFrom (party next accept) P (some [true]) i k tr ψ = 0 := by
  rw [runFrom_eq_adaptiveEffect,adaptiveEffect_zero_of_terminal_rejection P next accept i k tr h]
  simp [quad]

/-- The complete fixed-tape honest preparation experiment is exactly the
accepted retained-bank mass summed over the actual source outcomes. Terms
for failed counters vanish. The remaining terms use the canonical bounded
retained effect on the physical attempt products. -/
theorem rspPublicRoutedSchedule_fixedTape (params : PublicSource) (hK : 11 ≤ params.circuit.k)
    (hCompiler : RoutedTagCompilerCorrect f) (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hFit : SourcePacketsFit S p.security p.depth params.packetSize params.data params.gates params.reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) params.packetSize params.reports ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (hSetup : ∀ q : Transcript, setup (V.view x tape q) = p.encode)
    (hNext : ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape q)))
    (hOut : ∀ q : Transcript, 2*rspAttemptCount p.calibration p.modes.length p.defect+1+mbqcPlanEdgeRounds plans ≤ q.length →
      let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
      let raw := (q.take start).map fun row => row.2.take (V.msgBound x)
      let decode := sourceFirstDecoder p.evalCode
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw
      let src := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      V.output (V.view x tape q) = if src && validateCopies plans start keys maskTape V x q then some [] else none) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params p.side N hK
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N hK copies hM
    let Q := routedSourceMBQCProver A d copies hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    let message := rspIndexedMessage S p.security p.depth p.bits p.calibration p.defect p.modes tape
    let decode := sourceFirstDecoder p.evalCode
    let coins := fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape
    runParty (V.party x tape) Q (2*N+(k+1)) (some []) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let replies := fun j => (rawAttemptReplies d a).getD j ([],[])
        let log := rspIndexedLog decode p.calibration p.defect p.modes coins replies N
        if h : rspAttemptChecks p.calibration p.defect p.modes.length log = true then
          let hKeep : p.side*p.side ≤ log.retained.length := hValid.2.2.2.2 ▸ rspAttemptChecks_kept_size h
          let hb := rspIndexedLog_retained_banks p.calibration p.defect p.modes decode coins replies N
          let keep := rspTagChosenAttempts p.side log hKeep hb.1 hb.2
          let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
          (∏ i : Outside keep, bornWeight (states i.val)) * ∑ s : RSPTagVertex p.side → d.AttemptSpectator,
            (quad (T.effect log) (d.retainedProduct keep states s)).re
        else 0 := by
  intro N A d copies hData Q T k message decode coins
  let P := d.prover A
  let scratch := mbqcVertexCount copies*7
  let next := fun q => (V.next (V.view x tape q)).take (V.msgBound x)
  let accept := fun q => decide (V.output (V.view x tape q) = some [])
  have hFirst (tr : Transcript) (hLen : tr.length < 2*N) : next tr = message tr.length :=
    rspFront_indexedMessage_eq S setup V x tape keyTape maskTape p plans tr params.packetSize params.data params.gates
      params.reports hFit hCap hValid (hSetup tr) hLen (hNext tr)
  have hRun := HonestRSPSchedule.routedMBQC_prefix_outcomes A d copies hData next accept message hFirst (k+1)
  change runFrom (V.party x tape) Q (some []) 0 (2*N+(k+1)) [] (zeroState Q.n) = _
  rw [runFrom_front_accept V Q x tape,show runFrom (party next accept) Q (some [true]) 0 (2*N+(k+1)) [] (zeroState Q.n) = _ from hRun]
  have hFits (s : RoundStep P.n) (hs : s ∈ P.steps) : s.outW.length ≤ V.msgBound x := by
    let source := params.bounds B
    have hSource := sourceSchedule_report_fits A B.toTM2ComputableAux d.tag N source questionCap hK
      le_rfl rfl (Nat.le_add_right _ _) params.packetSize
    exact (hSource s hs).trans hCap
  have hCap3 : 3 ≤ V.msgBound x := by
    unfold rspHonestMessageCap at hCap
    omega
  have hReport : 8*p.side^2 ≤ V.msgBound x := by
    unfold rspHonestMessageCap at hCap
    omega
  apply Finset.sum_congr rfl
  intro a _
  let path := d.sourcePaths A a
  let tr := pathTranscript P message 0 (2*N) path
  let srcRaw := tr.map fun row => row.2.take (V.msgBound x)
  let replies := fun j => (rawAttemptReplies d a).getD j ([],[])
  let indexed := rspIndexedLog decode p.calibration p.defect p.modes coins replies N
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  let ψ := d.bankState A states
  let φ := appendZeroState ψ scratch
  have hLen : tr.length = 2*N := pathTranscript_length P message 0 (2*N) path
  have hClipped : srcRaw = tr.map Prod.snd := pathTranscript_take_reports P message (V.msgBound x) hFits 0 (2*N) path
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw = indexed := by
    rw [hClipped]
    exact d.sourcePaths_log A S p.security p.depth p.bits p.calibration p.defect p.modes decode tape message a
  have hOut' (raw : Str) (hRaw : raw.length ≤ V.msgBound x) (tail : Transcript) (hTail : tail.length = k) :
      let prior := tr ++ [(next tr,raw)]
      accept (prior ++ tail) = (rspAttemptChecks p.calibration p.defect p.modes.length indexed && rspTagReplyAccepted p.side indexed raw &&
        validateCopies plans prior.length (rspMBQCKeyList indexed (mbqcPlanVertices plans) keyTape) maskTape V x (prior ++ tail)) := by
    let prior := tr ++ [(next tr,raw)]
    have hPrior : prior.length = 2*N+1 := by simp only [prior,List.length_append,List.length_singleton,hLen]
    have hi : 2*N+1+mbqcPlanEdgeRounds plans ≤ (prior ++ tail).length := by
      rw [List.length_append,hPrior,hTail]
      dsimp only [k]
      omega
    have ho := hOut (prior ++ tail) hi
    dsimp only at ho
    have hm := frontAccept_appendBell S V x tape keyTape maskTape p plans tr (next tr) raw tail hLen hRaw
    dsimp only at hm
    rw [← hPrior] at ho
    have h := hm ho
    change accept (prior ++ tail) = (rspAttemptChecks p.calibration p.defect p.modes.length _ && _ && _) at h
    change _ = _
    rw [← hLog]
    exact h
  by_cases hPass : rspAttemptChecks p.calibration p.defect p.modes.length indexed = true
  · rw [dif_pos hPass]
    have hKept : p.modes.length ≤ indexed.retained.length := rspAttemptChecks_kept_size hPass
    have hKeep : p.side*p.side ≤ indexed.retained.length := hValid.2.2.2.2 ▸ hKept
    have hCounts := rspIndexedLog_retained_banks p.calibration p.defect p.modes decode coins replies N
    let keep := rspTagChosenAttempts p.side indexed hKeep hCounts.1 hCounts.2
    have hPacket : next tr = rspVerifierTagMessage p.side indexed := by
      have hSpec := rspFront_sourceMessage_eq S setup V x tape keyTape maskTape p plans tr params.packetSize params.data params.gates
        params.reports hFit hCap hValid (hSetup tr) (by omega) (hNext tr)
      change next tr = _ at hSpec
      have hMsg := rspVerifierNext_tag S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape srcRaw
        (by simpa only [srcRaw,List.length_map] using hLen)
      change next tr = _
      exact hSpec.trans (hMsg.trans (by rw [hLog,hPass]; rfl))
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw
    let mass (log : RSPAttemptLog) (hCount : log.attempts = N) (hKeep : p.side*p.side ≤ log.retained.length)
        (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup) :=
      let picked := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
      (∏ i : Outside picked, bornWeight (states i.val)) * ∑ s : RSPTagVertex p.side → d.AttemptSpectator,
        (quad (T.effect log) (d.retainedProduct picked states s)).re
    have hPost (log : RSPAttemptLog) (hEq : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw)
        (hCount : log.attempts = N) (hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
        (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup)
        (hp : next tr = rspVerifierTagMessage p.side log)
        (hAccept : ∀ raw : Str, raw.length ≤ V.msgBound x → ∀ tail : Transcript, tail.length = k →
          let prior := tr ++ [(next tr,raw)]
          accept (prior ++ tail) = (rspTagReplyAccepted p.side log raw && validateCopies plans prior.length
            (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x (prior ++ tail))) :
        runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr φ = mass log hCount hKeep hb hn := by
      subst log
      have h := rspPublicRoutedSchedule_tagAndCopies B M params hK hCompiler S setup V x tape keyTape maskTape p plans tr hLen
        hValid hPlans hModes hCols hCap3 hReport hM hSetup hNext hCount hKept hKeep hb hn hp hAccept ψ (bankState_tagReady A d states)
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw
      let picked := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
      have hLenT : T.steps.length = k+1 := by
        let step := CanonicalMBQC.tail copies hM
        change (CanonicalMBQC.tag p.side copies :: (step.1 ++ step.2)).length = _
        have hmFits : mbqcVertexCount copies ≤ p.side*p.side := hM
        have hl := placedMBQCSteps_length (n := CanonicalMBQC.width p.side copies)
          (p.side*p.side*9) (p.side*p.side*9+p.side*p.side) copies
          (by omega) (by unfold CanonicalMBQC.width CanonicalMBQC.work; omega)
        change step.1.length = _ ∧ step.2.length = _ at hl
        rw [List.length_cons,List.length_append,hl.1,hl.2]
        have ht : (copies.map MBQCDimensions.terminalRounds).sum = (copies.map Prod.fst).sum := by
          congr 1
          apply List.ext_getElem
          · simp only [List.length_map]
          · intro j hj hj'
            have hIndex : j < copies.length := by simpa only [List.length_map] using hj
            have hPositive : 0 < (copies[j]'hIndex).2 := hCols ⟨j,hIndex⟩
            simp only [List.getElem_map,MBQCDimensions.terminalRounds,if_pos hPositive]
        rw [ht]
        rfl
      have hm := CanonicalMBQC.honestPlacement_mass A d copies (show d.attempts*d.tag.stride+p.side*p.side ≤ d.tag.pipeline.data from le_rfl)
        T log hKeep picked states
      dsimp only at h hm
      rw [hLenT] at hm
      exact h.trans hm
    have hh := hPost indexed hLog.symm rfl hKept hKeep hCounts.1 hCounts.2 hPacket (fun raw hr tail ht => by
      have hh := hOut' raw hr tail ht
      simpa only [hPass,Bool.true_and] using hh)
    exact hh
  · rw [dif_neg hPass]
    change runFrom (party next accept) Q (some [true]) (2*N) (k+1) tr φ = 0
    let lift := Fin.castLEEmb (Nat.le_add_right (d.tag.width A) scratch)
    let first := remapStep lift (d.tag.step A)
    have hAt : Q.steps[2*N]? = some first := routedSourceMBQC_tag_lookup A d copies hData
    rw [runFrom_some_rawReports Q next accept (2*N) k tr φ first hAt]
    apply Finset.sum_eq_zero
    intro y _
    let raw := List.ofFn y
    have hRaw : raw.length ≤ V.msgBound x := by
      change (List.ofFn y).length ≤ V.msgBound x
      rw [List.length_ofFn]
      have hWidth : first.outW.length = (d.tag.step A).outW.length := List.length_map ..
      exact hWidth.le.trans ((d.tag.step_reportLength A).le.trans hReport)
    apply cvqcPrivate8_runFrom_terminal_false
    intro tail ht
    have h := hOut' raw hRaw tail ht
    exact h.trans (by rw [Bool.eq_false_iff.mpr hPass]; rfl)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedFairCompleteness


set_option autoImplicit false
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript IndependentEnsembleHybrid
open RSPMBQCSharedReplay BoundedStackExecution Turing
open scoped MatrixOrder ComplexOrder Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {r : ℕ} [NeZero r] {S : QFHEScheme}
variable {f tagFn : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id tagFn) [∀ k, Fintype (M.tm.Γ k)]

private theorem cvqcPrivate9_retainedTapeMass_nonneg {κ L bits : ℕ} (d : HonestRSPSchedule r) (cal depth : ℕ)
    (modes : List RSPComputationMode) (hGrid : r*r ≤ modes.length)
    (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (tape : Str) :
    0 ≤ d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) cal depth modes hGrid effect tape := by
  unfold HonestRSPSchedule.retainedTapeMass
  apply Finset.sum_nonneg
  intro a _
  dsimp only
  split
  · exact mul_nonneg (Finset.prod_nonneg fun _ _ => by unfold bornWeight; positivity) (Finset.sum_nonneg fun _ _ =>
      (Complex.nonneg_iff.mp ((hEffect _).1.dotProduct_mulVec_nonneg _)).1)
  · exact le_rfl

include M in
/-- Counter concentration and the retained-source QFHE hybrid preserve a
lower bound for any bounded retained output event. -/
theorem honestRetainedEventCompleteness_of_ideal (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r*r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCompiler : SourceCompilerCorrect S f)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (hLabel : RSPRetainedEffectDependsOnLabels effect)
    (ideal : ℝ) (hProbability : ideal ≤ 1)
    (hIdeal : ∀ axes : Fin (r*r) → Fin 9 → Axis,
      (∀ i : Fin (r*r), ∃ c : Fin 4, axes i 0 = (modes.getD i.val .computational).axis c) →
      ideal ≤ (Ensemble.sequence (r*r) (fun i => idealPreparationEnsemble (axes i))).evaluate (rspRetainedTest effect axes)) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    ideal - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S κ L bits) =>
        d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect (List.ofFn tape)) := by
  intro N B₀ src d
  let A := M.toTM2ComputableAux
  let ref : Fin 11 ↪ Fin d.attempt.n := attachedReference B₀ src questionCap
  let γ := ideal - (r*r : ℕ)*ε
  let post (tape : Str) := d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect tape
  have hCal := rspCalibrationNumerator_pos C₀ modes.length depth hC₀ hd hdK
  have hRef : d.reference = nineReference ref := by
    apply Function.Embedding.ext
    intro i
    rfl
  have hPrep := sourceAttemptPreparation_draw (S := S) (κ := κ) (L := L) (bits := bits) B₀ tag N src questionCap
    (by exact le_rfl) hStride hBase hData C₀ depth modes
  have hPass (setup : Fin N → RSPAttemptSetupCoins bits)
      (hKeep : r*r ≤ (rspKeptIndices (d.attemptSetupChoice C₀ depth modes.length setup) modes.length N).length)
      (o : Outside (d.setupKept C₀ depth modes.length setup hKeep) → d.AttemptDraw S κ L) :
      γ * (((2 : ℝ)^S.genCoins κ L)*((2 : ℝ)^S.encCoins κ (Question.frameWidth 9)))^(r*r) ≤
        d.selectedContinuationSum C₀ depth modes setup hKeep o effect := by
    apply d.retained_continuation_unscale C₀ depth modes setup hKeep o ref hRef effect hLabel (hPrep setup hKeep) γ
    let axes := fun i => d.setupKeptAxes C₀ depth modes setup hKeep ((rspTagVertexOrder r).symm i)
    have hMode (i : Fin (r*r)) : ∃ c : Fin 4, axes i 0 = (modes.getD i.val .computational).axis c := by
      refine ⟨bitsEquivFin 2 (setup (d.setupKept C₀ depth modes.length setup hKeep ((rspTagVertexOrder r).symm i))).2,?_⟩
      unfold axes HonestRSPSchedule.setupKeptAxes
      rw [Equiv.apply_symm_apply]
      rfl
    have hBound := rspRetainedPreparationExperimentWith_lower B κ L packetSize data gates reports hFit hPackets hCompiler
      σ ε hCorrect hDepth hSize axes effect hEffect
    dsimp only at hBound
    exact (sub_le_sub_right (hIdeal axes hMode) _).trans hBound
  have hLower := d.fairTape_continuation_lower M C₀ depth modes post
    (cvqcPrivate9_retainedTapeMass_nonneg d C₀ depth modes hGrid effect hEffect) effect
    (d.retainedTapeMass_cipher_sum C₀ depth modes hGrid effect) rfl hGrid hCal γ hPrep hPass
  have hScores := honestSampledCliffordScore_ge B κ L bits packetSize data gates reports hFit hPackets hCompiler σ ε
    hCorrect hDepth hSize
  dsimp only at hScores
  apply honestSourceEventCompleteness_of_lower A d S κ L bits C₀ depth modes rfl hC₀ hd hdK ε hε _ _ ideal hProbability hLower
  have hScore : (22+Real.sqrt 2)/24 - ε - ((2 : ℝ)^bits)⁻¹ ≤
      sampledCliffordScore S κ L (bits+120) (d.localStep 0) (d.localStep 1) (zeroState d.attempt.n)
        (sourceFirstDecoder sourceCircuit.code) := hScores
  linarith only [hScore]

include M in
/-- The full accepted event specializes the retained-source bound to an
ideal probability of one. -/
theorem honestRetainedCompleteness_of_ideal (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r*r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCompiler : SourceCompilerCorrect S f)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (effect : RSPAttemptLog → Matrix (Qubits (r*r*9)) (Qubits (r*r*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (hLabel : RSPRetainedEffectDependsOnLabels effect)
    (hIdeal : ∀ axes : Fin (r*r) → Fin 9 → Axis,
      (∀ i : Fin (r*r), ∃ c : Fin 4, axes i 0 = (modes.getD i.val .computational).axis c) →
      (Ensemble.sequence (r*r) (fun i => idealPreparationEnsemble (axes i))).evaluate (rspRetainedTest effect axes) = 1) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    1 - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S κ L bits) =>
        d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid effect (List.ofFn tape)) :=
  honestRetainedEventCompleteness_of_ideal B M κ L bits C₀ depth modes packetSize data gates reports hFit tag
    hStride hBase hData hC₀ hd hdK hGrid hPackets hCompiler σ ε hε hCorrect hDepth hSize effect hEffect hLabel
    1 le_rfl (fun axes hAxes => (hIdeal axes hAxes).ge)

include M in
/-- Specialize the retained QFHE hybrid to the actual graph-copy replay.
The source modes match the prescribed real and trap copy modes in the
original order, followed by the public square padding. -/
theorem honestRetainedMBQCCompleteness (κ L bits C₀ depth : ℕ) (modes : List RSPComputationMode)
    (packetSize data gates reports : ℕ) (hFit : 11 ≤ data) (tag : TagRoundBounds r)
    (hStride : scheduleWidth B.toTM2ComputableAux ((sourcePublic packetSize data gates reports hFit).bounds B)
      questionCap ≤ tag.stride)
    (hBase : tag.base = ((sourcePublic packetSize data gates reports hFit).bounds B).pipeline.width B.toTM2ComputableAux)
    (hData : rspAttemptCount C₀ modes.length depth * tag.stride ≤ tag.pipeline.data)
    (hC₀ : 1 ≤ C₀) (hd : 0 < depth) (hdK : depth ≤ modes.length) (hGrid : r*r ≤ modes.length)
    (hPackets : SourcePacketsFit S κ L packetSize data gates reports) (hCompiler : SourceCompilerCorrect S f)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin κ L σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ L) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < ((dimensions plans).get i).2)
    (hModes : modes = rspPaddedModes depth (rspCopyModes (plans.map MBQCCopyPlan.shape))) :
    let N := rspAttemptCount C₀ modes.length depth
    let B₀ := B.toTM2ComputableAux
    let src := (sourcePublic packetSize data gates reports hFit).bounds B
    let d := HonestRSPSchedule.fromSource B₀ tag N src questionCap (by exact le_rfl) hStride hBase hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    1 - (Real.exp (-(depth : ℝ)/8) + Real.exp (-(9*(modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^bits)⁻¹) + (r*r : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S κ L bits) =>
        d.retainedTapeMass (S := S) (κ := κ) (L := L) (bits := bits) C₀ depth modes hGrid T.effect (List.ofFn tape)) := by
  intro N B₀ src d T
  refine honestRetainedCompleteness_of_ideal B M κ L bits C₀ depth modes packetSize data gates reports hFit tag hStride hBase hData
    hC₀ hd hdK hGrid hPackets hCompiler σ ε hε hCorrect hDepth hSize T.effect T.effect_bounded T.effect_dependsOnLabels ?_
  intro axes hAxes
  apply retainedController_ideal plans hM V x keyTape maskTape hCap hCols axes
  intro i
  obtain ⟨c,hc⟩ := hAxes (Fin.castLE hM i)
  refine ⟨c,hc.trans ?_⟩
  have hArea : (rspCopyModes (plans.map MBQCCopyPlan.shape)).length = mbqcPlanVertices plans := by
    rw [mbqcSourceModes_width]
    simp only [mbqcPlanVertices,List.map_map,Function.comp_def,MBQCCopyPlan.dimensions]
  have hGet : modes.getD (Fin.castLE hM i).val .computational =
      (rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational := by
    rw [Fin.val_castLE,hModes,rspPaddedModes,List.getD_append _ _ _ _ (hArea.symm ▸ i.isLt)]
  rw [hGet]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPhysicalFairCompleteness


set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript

/-- A uniformly sampled fixed-width tape can be split into its independent
source and later verifier coin segments. -/
theorem rspFairAverage_append {a b : ℕ} (f : Qubits (a+b) → ℝ) :
    rspFairAverage f = rspFairAverage (fun suffix : Qubits b =>
      rspFairAverage (fun source : Qubits a => f (Fin.append source suffix))) := by
  let e := qubitsAppendEquiv a b
  let f' (p : Qubits a × Qubits b) := f (e.symm p)
  have hSum : (∑ x, f x) = ∑ y : Qubits b, ∑ x : Qubits a, f (Fin.append x y) := by
    rw [← e.symm.sum_comp f]
    change (∑ x, f' x) = _
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  unfold rspFairAverage
  simp only [hSum,pow_add,mul_inv_rev,← Finset.mul_sum,mul_assoc]

/-- A uniform lower bound on each fixed later tape remains valid on the
whole verifier tape. -/
theorem rspFairAverage_append_lower {a b : ℕ} (f : Qubits (a+b) → ℝ) (p : ℝ)
    (h : ∀ suffix : Qubits b, p ≤ rspFairAverage (fun source : Qubits a => f (Fin.append source suffix))) :
    p ≤ rspFairAverage f := by
  rw [rspFairAverage_append,← rspFairAverage_const b p]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => h j) (by positivity)

namespace NativeMeasurement

open RSPMBQCSharedReplay HonestSourceEval BoundedStackExecution Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- Against the actual compiled preparation verifier, conditioning on the
later private tape gives the full honest physical acceptance bound over
all source coins. The retained Bell and MBQC continuation is included. -/
theorem honestRoutedMBQCFairCompleteness (packetSize data gates reports : ℕ) (hFit : 11 ≤ data)
    (S : QFHEScheme) (hSource : SourceCompilerCorrect S g) (hCompiler : RoutedTagCompilerCorrect f) (setup : Str → Str) (V : ClassicalVerifier) (x suffix keyTape maskTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan) (hCode : p.evalCode = sourceCircuit.code)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < ((dimensions plans).get i).2)
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) packetSize reports ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin p.security p.depth σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ p.depth) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (hSetupTrace : ∀ tape : Str, tape.length = rspAttemptCount p.calibration p.modes.length p.defect *
      rspAttemptCoinWidth S p.security p.depth p.bits → ∀ q : Transcript, setup (V.view x (tape++suffix) q) = p.encode)
    (hNext : ∀ tape : Str, tape.length = rspAttemptCount p.calibration p.modes.length p.defect *
      rspAttemptCoinWidth S p.security p.depth p.bits → ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x (tape++suffix) keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x (tape++suffix) q)))
    (hOut : ∀ tape : Str, tape.length = rspAttemptCount p.calibration p.modes.length p.defect *
      rspAttemptCoinWidth S p.security p.depth p.bits → ∀ q : Transcript,
      2*rspAttemptCount p.calibration p.modes.length p.defect+1+mbqcPlanEdgeRounds plans ≤ q.length →
      let start := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
      let raw := (q.take start).map fun row => row.2.take (V.msgBound x)
      let decode := sourceFirstDecoder p.evalCode
      let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode (tape++suffix) raw
      let src := rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode (tape++suffix) raw
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      V.output (V.view x (tape++suffix) q) = if src && validateCopies plans start keys maskTape V x q then some [] else none) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let params := sourcePublic packetSize data gates reports hFit
    let d := rspPublicRoutedSchedule B M params p.side N (by exact le_rfl)
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N (by exact le_rfl) copies hM
    let Q := routedSourceMBQCProver A d copies hData
    let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
    1 - (Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S p.security p.depth p.bits) =>
        runParty (V.party x (List.ofFn tape++suffix)) Q (2*N+(k+1)) (some [])) := by
  intro N A params d copies hData Q k
  let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
  have hGrid : p.side*p.side ≤ p.modes.length := hValid.2.2.2.2.ge
  let effect (tape : Str) := d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
    p.calibration p.defect p.modes hGrid T.effect tape
  have hBound : 1 - (Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S p.security p.depth p.bits) => effect (List.ofFn tape)) :=
    honestRetainedMBQCCompleteness B M p.security p.depth p.bits p.calibration p.defect p.modes packetSize data gates reports hFit
      d.tag le_rfl rfl (Nat.le_add_right ..) hValid.1 hValid.2.1 hValid.2.2.1 hGrid hPackets hSource σ ε hε hCorrect hDepth hSize
      plans hM V x keyTape maskTape (by unfold rspHonestMessageCap at hCap; omega) hCols hModes
  refine hBound.trans_eq (congrArg rspFairAverage (funext fun tape => ?_))
  let source := List.ofFn tape
  have hCoin : source.length = d.attempts*rspAttemptCoinWidth S p.security p.depth p.bits := List.length_ofFn
  have hFull := rspPublicRoutedSchedule_fixedTape B M params (by exact le_rfl) hCompiler S setup V x (source++suffix) keyTape maskTape
    p plans hValid hPlans hModes hCols hPackets hCap hM (hSetupTrace source hCoin) (hNext source hCoin) (hOut source hCoin)
  have h := d.retainedTapeMass_append (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
    p.calibration p.defect p.modes hGrid T.effect source suffix hCoin
  refine h.symm.trans ?_
  dsimp only at hFull
  rw [hCode] at hFull
  exact hFull.symm

end

end NativeMeasurement

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMBQCSelectedOutput


set_option autoImplicit false

namespace QSampVerif.HNTest.RSPMBQCSharedReplay

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeMeasurement MBQCSharedRecords MBQCPadWord
open MBQCRecordedCopy MBQCCopyOutputMarginal
open scoped Matrix Classical

noncomputable section

theorem dimensions_at (plans : List MBQCCopyPlan) (i : Fin (dimensions plans).length) :
    (dimensions plans)[i] = (planAt plans i).dimensions := by
  change (plans.map MBQCCopyPlan.dimensions)[i.val]'i.isLt = _
  rw [List.getElem_map]

/-- The compact honest trajectory outputs the ordered joint Pauli-keyed
resource state on the selected real copy banks. The original branch
Born mass includes every unselected copy and its recorded reports. -/
theorem compact_selected_output_dependent {K total : ℕ} {width : Fin K → ℕ} (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (select : Fin K ↪ Fin (dimensions plans).length) (gates : ∀ j, List (Option (Instr (width j))))
    (hPlan : ∀ j, planAt plans (select j) = fixedGateSlotCopyPlan (gates j) none)
    (order : Fin total ≃ (j : Fin K) × Fin (dimensions plans)[select j].1)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let hSep := MBQCCopyBanks.bank_disjoint (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    let actual := adaptiveRecords P next 0 k a sourceTrace
    let B := replay plans sourceTrace.length keys mask V x (sourceTrace ++ actual.map Prod.snd)
    let hD (j : Fin K) : copies[select j] = (fixedGateSlotCopyPlan (gates j) none).dimensions :=
      (dimensions_at plans (select j)).trans (congrArg MBQCCopyPlan.dimensions (hPlan j))
    let localOut (j : Fin K) := terminalAddress copies[select j] (by rw [hD]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan])
    let out := outputWires bank hSep select localOut order
    let result := outputProduct order (fun j => fixedTarget copies[select j] (by rw [hD]; rfl) (B (select j)) (gates j))
    let initial := TrapCopy.wireProduct (inputKet (n := P.n) plans keys)
    let final := (adaptivePath P next 0 k a sourceTrace initial).2
    actual = placedRecords bank (jobs copies B) →
    referenceMarginal out (Matrix.vecMulVec final (star final)) =
      (bornWeight final : ℂ) • Matrix.vecMulVec result (star result) := by
  intro copies m P bank hSep actual B hD localOut out result initial final hRecords
  let full := sourceTrace ++ actual.map Prod.snd
  let ket := inputKet (n := P.n) plans keys
  let localKet (j : Fin copies.length) := ket ∘ bank j
  let spectator := unusedProduct bank ket
  let v (j : Fin copies.length) := TrapCopy.wireProduct (localKet j)
  let evolved := localRecords v (jobs copies B)
  let target (j : Fin K) := fixedTarget copies[select j] (by rw [hD]; rfl) (B (select j)) (gates j)
  have hSplit : initial = copyProduct bank v spectator := preparation_split bank hSep ket
  have hPassive (j : Fin copies.length) (u w : Qubits P.n)
      (h : ∀ q, q ∉ Set.range (bank j) → u q = w q) : spectator u = spectator w :=
    unusedProduct_independent bank ket j u w h
  have hFinal : final = copyProduct bank evolved spectator := by
    change (adaptivePath P next 0 k a sourceTrace initial).2 = _
    rw [hSplit]
    exact adaptivePath_copyProducts P next 0 k a sourceTrace bank hSep v spectator hPassive (jobs copies B) hRecords
  have hEach (j : Fin K) : bornWeight (target j) = 1 ∧ ∃ discard : QState copies[select j].coreWidth,
      (∀ u, evolved (select j) u = target j (u ∘ localOut j) * discard u) ∧
      (∀ u w : Qubits copies[select j].coreWidth, (∀ q, q ∉ Set.range (localOut j) → u q = w q) → discard u = discard w) := by
    let i := select j
    let d := copies[i]
    let hCols : 0 < d.2 := by rw [show d = _ from hD j]; simp [MBQCCopyPlan.dimensions,fixedGateSlotCopyPlan]
    let L : MBQCQuantumGrid d.1 d.2 d.coreWidth := MBQCQuantumGrid.affine d.1 d.2
    obtain ⟨hData,hWork⟩ := local_inputKet plans sourceTrace.length m le_rfl (show m+m*7 ≤ P.n from le_rfl) keys mask V x full i
    have hReal (r : Fin d.1) (c : Fin d.2) : localKet i (L.data (r,c)) = MBQCRealTrajectory.freshKet (B i) r c := by
      have he := hData r c
      change localKet i (L.data (r,c)) = padXT ((B i).initial r.val c.val).1 ((B i).initial r.val c.val).2 *ᵥ
        (RSPCopyShape.inputMode (planAt plans i).shape.trapColor r.val c.val).plain at he
      rw [hPlan j] at he
      exact he
    have hRows : (B i).rows = d.1 := copy_rows plans sourceTrace.length i
    have hChoice : (B i).choice = (fixedGateSlotCopyPlan (gates j) none).choice :=
      (replay_choice plans sourceTrace.length keys mask V x full i).trans (congrArg MBQCCopyPlan.choice (hPlan j))
    have hLocal : evolved i = (terminalRecords L (B i) ⟨d.2-1,by omega⟩).foldl replayRecord
        ((edgeRecords L (B i)).foldl replayRecord (v i)) := by
      rw [show evolved i = _ from localRecord_eq copies B v i]
      have hTerm : localTerminal copies B i = terminalRecords L (B i) ⟨d.2-1,by omega⟩ := dif_pos hCols
      rw [hTerm]
      rfl
    obtain ⟨hNorm,discard,hFactor,hOff⟩ := affine_fixed_output d (B i) hRows (gates j) (hD j) hChoice (localKet i) hReal hWork
    exact ⟨hNorm,discard,fun u => (congrFun hLocal u).trans (hFactor u),hOff⟩
  choose discard hFactor hDiscard using fun j => (hEach j).2
  rw [hFinal]
  exact copyProduct_outputMarginal bank hSep select localOut order evolved spectator hPassive target
    (fun j => (hEach j).1) discard hFactor hDiscard

abbrev compact_selected_output {n K total : ℕ} (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (next : Transcript → Str) (sourceTrace : Transcript)
    (select : Fin K ↪ Fin (dimensions plans).length) (gates : Fin K → List (Option (Instr n)))
    (hPlan : ∀ j, planAt plans (select j) = fixedGateSlotCopyPlan (gates j) none)
    (order : Fin total ≃ (j : Fin K) × Fin (dimensions plans)[select j].1)
    (k : ℕ) (a : Path (compactMBQCProver (dimensions plans)) 0 k) :=
  compact_selected_output_dependent (width := fun _ => n) plans keys mask V x next sourceTrace select gates hPlan order k a

end

end QSampVerif.HNTest.RSPMBQCSharedReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCanonicalIdealBell


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript NativeEvalProgram
open HNTest.RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private theorem cvqcPrivate12_rawResponse_remapEquiv {n m : ℕ} (e : Fin n ≃ Fin m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState n) :
    rawResponse (some (remapStep e.toEmbedding s)) msg raw (fun x => ψ (x ∘ e)) =
      fun x => rawResponse (some s) msg raw ψ (x ∘ e) := by
  funext x
  rw [rawResponse_remapStep_apply]
  have hFiber : (fun y => ψ (Steane.replaceBits e.toEmbedding x y ∘ e)) = ψ := by
    funext y
    exact congrArg ψ (funext fun i => Steane.replaceBits_inside e.toEmbedding x y i)
  exact congrArg (fun u => rawResponse (some s) msg raw u (x ∘ e)) hFiber

private theorem cvqcPrivate12_referenceMarginal_castFin {n m k : ℕ} (h : n=m) (place : Fin k ↪ Fin n) (ψ : QState n) :
    referenceMarginal (place.trans (finCongr h).toEmbedding)
      (Matrix.vecMulVec (fun x => ψ (x ∘ finCongr h)) (star (fun x => ψ (x ∘ finCongr h)))) =
    referenceMarginal place (Matrix.vecMulVec ψ (star ψ)) := by
  subst m
  rfl

private theorem cvqcPrivate12_appendZeroState_assoc {n : ℕ} (ψ : QState n) (m k : ℕ) :
    (fun y => appendZeroState ψ (m+k) (y ∘ finCongr (Nat.add_assoc n m k).symm)) =
      appendZeroState (appendZeroState ψ m) k := by
  funext y
  let e : Fin (n+(m+k)) ≃ Fin (n+m+k) := finCongr (Nat.add_assoc n m k).symm
  have hLeft : (y ∘ e ∘ Fin.castAdd (m+k)) = (y ∘ Fin.castAdd k) ∘ Fin.castAdd m := by
    funext j
    exact congrArg y (Fin.ext rfl)
  have hMiddle : (y ∘ e ∘ Fin.natAdd n) ∘ Fin.castAdd k = (y ∘ Fin.castAdd k) ∘ Fin.natAdd n := by
    funext j
    exact congrArg y (Fin.ext rfl)
  have hRight : (y ∘ e ∘ Fin.natAdd n) ∘ Fin.natAdd m = y ∘ Fin.natAdd (n+m) := by
    funext j
    apply congrArg y
    apply Fin.ext
    change n+(m+j.val) = n+m+j.val
    rw [Nat.add_assoc]
  change ψ (y ∘ e ∘ Fin.castAdd (m+k)) * zeroState (m+k) (y ∘ e ∘ Fin.natAdd n) = _
  rw [← appendZeroState_zeroState m k,hLeft]
  change ψ _ * (zeroState m ((y ∘ e ∘ Fin.natAdd n) ∘ Fin.castAdd k) *
    zeroState k ((y ∘ e ∘ Fin.natAdd n) ∘ Fin.natAdd m)) = _
  rw [hMiddle,hRight,← mul_assoc]
  rfl

variable {r : ℕ} [NeZero r]

/-- The canonical Bell round initializes the compact MBQC input on its
actual data and work coordinates. The scalar is the mass of the original
Bell report, which is unchanged by the scratch and wire relabeling. -/
theorem idealBell_compactMarginal (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9)
    (scale : ℂ) (raw keyTape : Str) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
    let ψ : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r,
      sourceBankAmplitude (axes (rspTagVertexOrder r v)) (labels (rspTagVertexOrder r v))
        (fun j => u (rspTagReferenceOrder r (v,j)))) * scale
    let m := mbqcVertexCount copies
    let place := mbqcSplitPlacement (n := width r copies) m (r*r*9) (r*r*9+r*r)
      (by omega) (by unfold width work; omega)
    let branch := rawResponse (some (tag r copies)) [] raw (appendZeroState ψ (work r copies))
    let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
    referenceMarginal place (Matrix.vecMulVec branch (star branch)) =
      (bornWeight branch : ℂ) • Matrix.vecMulVec initial (star initial) := by
  intro log ψ m place branch initial
  let n := r*r*9+r*r
  let scratch := m*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let shape : Fin (width r copies) ≃ Fin (n+scratch) := finCongr (Nat.add_assoc _ _ _).symm
  let words := fun i => List.ofFn (labels i)
  let hKeep : r*r ≤ log.retained.length := tagLabelLog_keep axes words
  let b := tagLabelLog_banks axes words
  let keep := rspTagChosenAttempts r log hKeep b.1 b.2
  let bank : (Fin log.attempts × Fin 9) ↪ Fin n :=
    finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb (Nat.le_add_right _ _))
  let out : RSPTagVertex r ↪ Fin n := (rspTagVertexOrder r).toEmbedding.trans (wireOffset (r*r*9) le_rfl)
  have hApart (i : Fin log.attempts × Fin 9) (v : RSPTagVertex r) : bank i ≠ out v := by
    intro h
    have hn := congrArg Fin.val h
    have hi : (finProdFinEquiv i).val < r*r*9 := (finProdFinEquiv i).isLt
    change (finProdFinEquiv i).val = r*r*9+(rspTagVertexOrder r v).val at hn
    omega
  have hIndex (v : RSPTagVertex r) : keep v = rspTagVertexOrder r v := by
    apply Fin.ext
    change (keptAtTagVertex r log hKeep v).attempt = (rspTagVertexOrder r v).val
    rw [tagLabelLog_entry]
  let unused : QState n := fun y => scale * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
  have hUnused (y : Qubits n) (v : RSPTagVertex r) (j : Fin 9) (c : Bool) :
      unused (Function.update y (bank (keep v,j)) c) = unused y := by
    have hOff (t : Fin (r*r)) : Fin.natAdd (r*r*9) t ≠ bank (keep v,j) := by
      intro h
      have hv := congrArg Fin.val h
      have hb : (finProdFinEquiv (keep v,j)).val < r*r*9 := (finProdFinEquiv (keep v,j)).isLt
      change r*r*9+t.val = (finProdFinEquiv (keep v,j)).val at hv
      omega
    have he : Function.update y (bank (keep v,j)) c ∘ Fin.natAdd (r*r*9) = y ∘ Fin.natAdd (r*r*9) := by
      funext t
      exact Function.update_of_ne (hOff t) c y
    unfold unused
    rw [he]
  let input := chronologicalBankInput r log hKeep b.1 b.2 bank unused
  have hInput : input = appendZeroState ψ (r*r) := by
    funext y
    have hBank (v : RSPTagVertex r) (j : Fin 9) :
        bank (keep v,j) = Fin.castAdd (r*r) (rspTagReferenceOrder r (v,j)) := by rw [hIndex]; rfl
    change (∏ v : RSPTagVertex r, sourceBankAmplitude (keptAtTagVertex r log hKeep v).axes
      (keptAtTagVertex r log hKeep v).label (fun j => y (bank (keep v,j)))) * unused y =
      ψ (y ∘ Fin.castAdd (r*r)) * zeroState (r*r) (y ∘ Fin.natAdd (r*r*9))
    simp only [hBank,unused,ψ,Function.comp_apply,mul_assoc]
    congr 1
    apply Finset.prod_congr rfl
    intro v _
    rw [show keptAtTagVertex r log hKeep v = _ from tagLabelLog_entry axes words v]
    congr 1
    funext j
    change (List.ofFn (labels (rspTagVertexOrder r v))).getD j.val false = labels (rspTagVertexOrder r v) j
    rw [List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using j.isLt),List.getElem_ofFn]
  let low := rspTagRoutedStep bank keep out hApart
  have hStep : remapStep shape.toEmbedding (tag r copies) = remapStep lift low := by
    unfold tag low
    rw [rspTagRoutedStep_remap,rspTagRoutedStep_remap]
    have hOutput : (output r copies).trans shape.toEmbedding = out.trans lift := by
      apply Function.Embedding.ext
      intro v
      apply Fin.ext
      rfl
    have hRef (v : RSPTagVertex r) (j : Fin 9) :
        ((original r copies).trans shape.toEmbedding) (rspTagVertexOrder r v,j) = (bank.trans lift) (keep v,j) := by
      rw [hIndex]
      apply Fin.ext
      rfl
    exact rspTagRoutedStep_congrSelected _ _ _ _ _ _ hOutput _ _ hRef
  let lowBranch := rawResponse (some low) [] raw input
  have hChoice : (fun y => branch (y ∘ shape)) = appendZeroState lowBranch scratch := by
    have he : (fun y => appendZeroState ψ (work r copies) (y ∘ shape)) = appendZeroState input scratch := by
      rw [hInput]
      exact cvqcPrivate12_appendZeroState_assoc ψ (r*r) scratch
    have hh := cvqcPrivate12_rawResponse_remapEquiv shape (tag r copies) [] raw (appendZeroState ψ (work r copies))
    rw [hStep,he,rawResponse_appendZero] at hh
    exact hh.symm
  have hFit : r*r*9+m ≤ n := Nat.add_le_add_left hM _
  have hPlace : place.trans shape.toEmbedding = appendScratchPlacement (wireOffset (r*r*9) hFit) scratch := by
    rw [mbqcSplitPlacement_appendScratch]
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (mbqcSplitPlacement (n := width r copies) m (r*r*9) n hFit
      (by unfold width work; dsimp only [m]; omega) i).val =
      (mbqcSplitPlacement (n := n+scratch) m (r*r*9) n hFit (Nat.le_refl _) i).val
    rw [mbqcSplitPlacement_val,mbqcSplitPlacement_val]
  have hActive : (Fin.castLEEmb hM).trans ((rspTagVertexOrder r).symm.toEmbedding.trans out) = wireOffset (r*r*9) hFit := by
    apply Function.Embedding.ext
    intro i
    apply Fin.ext
    change (out ((rspTagVertexOrder r).symm (Fin.castLE hM i))).val = r*r*9+i.val
    change r*r*9+(rspTagVertexOrder r ((rspTagVertexOrder r).symm (Fin.castLE hM i))).val = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hLow := rspIdealRoutedReply_activeMBQC log hKeep hM b.1 b.2 bank out hApart unused hUnused raw keyTape
  have hLowBranch : lowBranch = fun x => if low.outW.map x = raw then runLayered low.circ input x else 0 := by
    have hLoad : loadX [] (padEnc []) input = input := by
      funext x
      change input (fun j => xor (x j) false) = input x
      simp
    unfold lowBranch rawResponse
    change (fun x => if low.outW.map x = raw then runLayered low.circ (loadX [] (padEnc []) input) x else 0) = _
    rw [hLoad]
  have hLow' : referenceMarginal (wireOffset (r*r*9) hFit) (Matrix.vecMulVec lowBranch (star lowBranch)) =
      (bornWeight lowBranch : ℂ) • Matrix.vecMulVec (rspMBQCPaddedInput log m keyTape) (star (rspMBQCPaddedInput log m keyTape)) := by
    rw [hLowBranch,← hActive]
    exact hLow
  have hWide := referenceMarginal_appendZero_rankOne (wireOffset (r*r*9) hFit) scratch lowBranch _ _ hLow'
  have hMass : bornWeight branch = bornWeight lowBranch := by
    calc
      _ = bornWeight (fun y => branch (y ∘ shape)) := ((Equiv.arrowCongr shape.symm (Equiv.refl Bool)).sum_comp
        (fun x => ‖branch x‖^2)).symm
      _ = _ := by rw [hChoice,appendZeroState_bornWeight]
  rw [← cvqcPrivate12_referenceMarginal_castFin (Nat.add_assoc _ _ _).symm,hPlace,hChoice,hMass]
  exact hWide

end

end QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCanonicalIdealPaths


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

variable {r : ℕ} [NeZero r]

/-- The ordered compact data and scratch bank used by the canonical
retained computation. -/
def compactPlacement (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r) :
    Fin (compactMBQCProver copies).n ↪ Fin (width r copies) :=
  mbqcSplitPlacement (mbqcVertexCount copies) (r*r*9) (r*r*9+r*r)
    (Nat.add_le_add_left hM _) (by unfold width work; omega)

theorem steps_eq_placedTail (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r) :
    steps r copies hM =
      (placedTail (compactMBQCProver copies) (compactPlacement copies hM) [tag r copies]).steps := by
  change tag r copies :: ((tail copies hM).1 ++ (tail copies hM).2) =
    tag r copies :: ((compactMBQCProver copies).steps.map (remapStep (compactPlacement copies hM)))
  exact congrArg (tag r copies :: ·)
    (placedMBQCSteps_full_remap (r*r*9) (r*r*9+r*r) copies (Nat.add_le_add_left hM _)
      (by unfold width work; omega))

@[simp] theorem steps_length (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r) :
    (steps r copies hM).length = (compactMBQCProver copies).steps.length+1 := by
  rw [steps_eq_placedTail copies hM]
  change (tag r copies :: (compactMBQCProver copies).steps.map (remapStep (compactPlacement copies hM))).length = _
  simp

private theorem cvqcPrivate13_bornWeight_of_marginal {n k : ℕ} (place : Fin k ↪ Fin n) (ψ : QState n)
    (u : QState k) (c : ℝ)
    (h : referenceMarginal place (Matrix.vecMulVec ψ (star ψ)) =
      (c : ℂ) • Matrix.vecMulVec u (star u)) :
    bornWeight ψ = c * bornWeight u := by
  have hBorn {m : ℕ} (z : QState m) :
      (quad (1 : Matrix (Qubits m) (Qubits m) ℂ) z).re = bornWeight z := by
    simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,Complex.re_sum,bornWeight,
      Complex.star_def,← Complex.normSq_eq_conj_mul_self,Complex.ofReal_re,Complex.sq_norm]
  have hTrace := congrArg Complex.re (referenceMarginal_quad_trace place (1 : Matrix (Qubits k) (Qubits k) ℂ) ψ)
  let split := wireSubsetBasisEquiv place
  simp only [Complex.re_sum,hBorn,Matrix.one_mul,h] at hTrace
  have hWeight : (∑ s : {j : Fin n // j ∉ Set.range place} → Bool,
      bornWeight (fun x => ψ (split.symm (x,s)))) = bornWeight ψ := by
    unfold bornWeight
    rw [Finset.sum_comm,← Fintype.sum_prod_type (fun p => ‖ψ (split.symm p)‖^2)]
    exact split.symm.sum_comp (fun x => ‖ψ x‖^2)
  rw [hWeight] at hTrace
  rw [hTrace]
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,Pi.star_apply]
  have hSquare (z : ℂ) : z * star z = (‖z‖^2 : ℝ) := by
    rw [Complex.star_def,Complex.mul_conj,Complex.sq_norm]
  simp only [hSquare,← Finset.mul_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.re_sum,bornWeight]

/-- Split each literal canonical path into its original Bell report and
the compact MBQC path. Both refer to the same transcript and reduced
state, with the latter scaled by the Born weight of that Bell report. -/
theorem idealPaths_compactMarginal (copies : List MBQCDimensions) (hM : mbqcVertexCount copies ≤ r*r)
    (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Qubits 9)
    (scale : ℂ) (keyTape : Str) (next : Transcript → Str) (hNext : next [] = []) (count : ℕ) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (labels i))
    let ψ : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r,
      sourceBankAmplitude (axes (rspTagVertexOrder r v)) (labels (rspTagVertexOrder r v))
        (fun j => u (rspTagReferenceOrder r (v,j)))) * scale
    let m := mbqcVertexCount copies
    let place := compactPlacement copies hM
    let first := tag r copies
    let firstState := appendZeroState ψ (work r copies)
    let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
    let compact := compactMBQCProver copies
    let full : Prover := ⟨width r copies,steps r copies hM⟩
    ∃ index : Qubits first.outW.length × Path compact 0 count ≃ Path full 0 (count+1),
      ∀ bell : Qubits first.outW.length, ∀ a : Path compact 0 count,
        let raw := List.ofFn bell
        let weight := bornWeight (rawResponse (some first) [] raw firstState)
        let actual := adaptivePath full next 0 (count+1) (index (bell,a)) [] firstState
        let expected := adaptivePath compact next 0 count a [([],raw)] initial
        actual.1 = expected.1 ∧
          referenceMarginal place (Matrix.vecMulVec actual.2 (star actual.2)) =
            (weight : ℂ) • Matrix.vecMulVec expected.2 (star expected.2) ∧
          bornWeight actual.2 = weight * bornWeight expected.2 := by
  intro log ψ m place first firstState initial compact full
  have hFor (rounds : List (RoundStep (width r copies)))
      (hRounds : (placedTail compact place [first]).steps = rounds) :
      let P : Prover := ⟨width r copies,rounds⟩
      ∃ index : Qubits first.outW.length × Path compact 0 count ≃ Path P 0 (count+1),
        ∀ bell : Qubits first.outW.length, ∀ a : Path compact 0 count,
          let raw := List.ofFn bell
          let weight := bornWeight (rawResponse (some first) [] raw firstState)
          let actual := adaptivePath P next 0 (count+1) (index (bell,a)) [] firstState
          let expected := adaptivePath compact next 0 count a [([],raw)] initial
          actual.1 = expected.1 ∧
            referenceMarginal place (Matrix.vecMulVec actual.2 (star actual.2)) =
              (weight : ℂ) • Matrix.vecMulVec expected.2 (star expected.2) ∧
            bornWeight actual.2 = weight * bornWeight expected.2 := by
    subst rounds
    intro P
    let index : Qubits first.outW.length × Path compact 0 count ≃ Path P 0 (count+1) :=
      (Equiv.refl _).prodCongr (placedTailPath compact place [first] 0 count)
    refine ⟨index,?_⟩
    intro bell a raw weight actual expected
    let post := rawResponse (some first) [] raw firstState
    have hActual : actual = adaptivePath P next 1 count (placedTailPath compact place [first] 0 count a)
        [([],raw)] post := by
      change adaptivePath P next 1 count (placedTailPath compact place [first] 0 count a)
        [(next [],raw)] (response (some first) (next []) firstState bell) = _
      rw [hNext,← rawResponse_reply (some first) [] bell firstState]
      rfl
    have hBell : referenceMarginal place (Matrix.vecMulVec post (star post)) =
        (weight : ℂ) • Matrix.vecMulVec initial (star initial) :=
      idealBell_compactMarginal copies hM axes labels scale raw keyTape
    rw [hActual]
    obtain ⟨hTrace,hDensity⟩ := placedTailPath_of_rankOne compact place [first] next 0 count [([],raw)] a
      post initial (weight : ℂ) hBell
    exact ⟨hTrace,hDensity,cvqcPrivate13_bornWeight_of_marginal place _ _ weight hDensity⟩
  exact hFor full.steps (steps_eq_placedTail copies hM).symm

end

end QSampVerif.HNTest.NativeMeasurement.CanonicalMBQC

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRetainedTerminalLaw


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open HNTest.RSPMBQCSharedReplay
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

/-- A terminal event with fixed conditional probability on each accepted
preparation branch multiplies the original accepted preparation mass. -/
theorem RetainedContinuation.effectWithFinal_mul_acceptedMass {q m : ℕ} (T : RetainedContinuation r q)
    (active : Fin m ↪ Fin (r*r*9+q))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (log : RSPAttemptLog) (hKeep : r*r ≤ log.retained.length) (ψ : QState (r*r*9)) (probability : ℝ)
    (hValue : let axes := RetainedContinuation.axes log hKeep
      let labels := RetainedContinuation.labels log hKeep
      let P : Prover := ⟨r*r*9+q,T.steps⟩
      ∀ a : Path P 0 T.steps.length,
        let branch := adaptivePath P (T.next axes labels) 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
        T.accept axes labels branch.1 = true →
          (finish axes labels branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re =
            probability * bornWeight branch.2) :
    (quad (T.effectWithFinal active finish log) ψ).re = probability * (quad (T.effect log) ψ).re := by
  let axes := RetainedContinuation.axes log hKeep
  let labels := RetainedContinuation.labels log hKeep
  let P : Prover := ⟨r*r*9+q,T.steps⟩
  let next := T.next axes labels
  let accept := T.accept axes labels
  let output (tr : Transcript) := some [accept tr]
  rw [T.effectWithFinal_quad active finish log hKeep,T.effect_run log hKeep]
  change _ = probability * runFrom (adaptiveParty next output) P (some [true]) 0 T.steps.length T.startTranscript (appendZeroState ψ q)
  rw [runFrom_eq_adaptivePaths,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  let branch := adaptivePath P next 0 T.steps.length a T.startTranscript (appendZeroState ψ q)
  have hOut : output branch.1 = some [true] ↔ accept branch.1 = true := by simp [output]
  change (if accept branch.1 then _ else 0) = probability * (if output branch.1 = some [true] then _ else 0)
  rw [if_congr hOut rfl rfl]
  split_ifs with h
  · exact hValue a h
  · rw [mul_zero]

/-- The ideal retained preparation has unit accepted mass. A fixed
conditional output law on its accepting branches is therefore its full
output law, retaining the source's original private labels in the test. -/
theorem retainedController_ideal_terminal (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice)
    {m : ℕ} (active : Fin m ↪ Fin (CanonicalMBQC.width r (dimensions plans)))
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript → Matrix (Qubits m) (Qubits m) ℂ)
    (probability : ℝ) :
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let e (i : Fin (r*r)) := idealPreparationEnsemble (axes i)
    (∀ bits : Fin (r*r) → Qubits 9,
      let log := rspTagLabelLog r axes (fun i => (e i).label (bits i))
      let ψ : QState (r*r*9) := fun u => ∏ v : RSPTagVertex r,
        (e (rspTagVertexOrder r v)).vec (bits (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))
      ∀ a : Path ⟨CanonicalMBQC.width r (dimensions plans),T.steps⟩ 0 T.steps.length,
        let hKeep := tagLabelLog_keep axes (fun i => (e i).label (bits i))
        let w := RetainedContinuation.axes log hKeep
        let b := RetainedContinuation.labels log hKeep
        let branch := adaptivePath ⟨CanonicalMBQC.width r (dimensions plans),T.steps⟩ (T.next w b) 0 T.steps.length
          a T.startTranscript (appendZeroState ψ (CanonicalMBQC.work r (dimensions plans)))
        T.accept w b branch.1 = true →
          (finish w b branch.1 * referenceMarginal active (Matrix.vecMulVec branch.2 (star branch.2))).trace.re =
            probability * bornWeight branch.2) →
    (Ensemble.sequence (r*r) e).evaluate (rspRetainedTest (T.effectWithFinal active finish) axes) = probability := by
  intro T e hValue
  have hBase : (Ensemble.sequence (r*r) e).evaluate (rspRetainedTest T.effect axes) = 1 :=
    retainedController_ideal plans hM V x keyTape maskTape hCap hCols axes hModes
  calc
    _ = probability * (Ensemble.sequence (r*r) e).evaluate (rspRetainedTest T.effect axes) := by
      rw [rspRetainedTest_evaluate,rspRetainedTest_evaluate,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro bits _
      exact T.effectWithFinal_mul_acceptedMass active finish _ (tagLabelLog_keep axes _) _ probability (hValue bits)
    _ = _ := by rw [hBase,mul_one]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPCanonicalCompactTerminalLaw


set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript IndependentEnsembleHybrid
open HNTest.RSPMBQCSharedReplay MBQCSharedRecords
open scoped Matrix Classical

noncomputable section

variable {r : ℕ} [NeZero r]

theorem CanonicalMBQC.tag_reportLength (copies : List MBQCDimensions) :
    (CanonicalMBQC.tag r copies).outW.length = 8*r^2 := by
  unfold CanonicalMBQC.tag rspTagRoutedStep
  exact rspTagNativeStep_report_length r _

/-- The protected label log used by the retained effect gives back the
same complete axis and result banks as the ideal ensemble. -/
theorem retainedTagLog_banks (axes : Fin (r*r) → Fin 9 → Axis) (bits : Fin (r*r) → Qubits 9) :
    let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
    let hKeep := tagLabelLog_keep axes (fun i => List.ofFn (bits i))
    RetainedContinuation.axes log hKeep = axes ∧ RetainedContinuation.labels log hKeep = bits := by
  intro log hKeep
  constructor
  · funext i
    unfold RetainedContinuation.axes
    rw [tagLabelLog_entry,Equiv.apply_symm_apply]
  · funext i j
    unfold RetainedContinuation.labels
    rw [tagLabelLog_entry,Equiv.apply_symm_apply]
    change (List.ofFn (bits i)).getD j.val false = bits i j
    rw [List.getD_eq_getElem?_getD,List.getElem?_ofFn,dif_pos j.isLt]
    rfl

/-- The keyed Bell output is the per-wire input of the original compact
copy programs, including their fresh scratch. -/
theorem retainedTagLog_compactInput (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (keyTape : Str) (axes : Fin (r*r) → Fin 9 → Axis) (labels : Fin (r*r) → Str)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice) :
    let P := compactMBQCProver (dimensions plans)
    let m := mbqcPlanVertices plans
    let log := rspTagLabelLog r axes labels
    let initial := appendZeroState (rspMBQCPaddedInput log m keyTape) (m*7)
    initial = TrapCopy.wireProduct (inputKet (n := P.n) plans (rspMBQCKeyList log m keyTape)) ∧
      bornWeight initial = 1 := by
  intro P m log initial
  let hKeep := tagLabelLog_keep axes labels
  have hMode : ∀ i : Fin m, ∃ choice : Fin 4,
      (keptAtTagVertex r log hKeep ((rspTagVertexOrder r).symm (Fin.castLE hM i))).axes 0 =
        ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice := by
    intro i
    rw [tagLabelLog_entry]
    simpa only [Equiv.apply_symm_apply] using hModes i
  exact ⟨appendZeroState_inputKet log plans hKeep hM keyTape (m*7) hMode,
    (appendZeroState_bornWeight _ _).trans (rspMBQCPaddedInput_bornWeight log hKeep hM keyTape)⟩

/-- The physical compact path has exactly the received records of the
replayed copy jobs at the original terminal clock. -/
theorem retainedNext_compact_fullRecords (plans : List MBQCCopyPlan) (keys : List MBQCPadWord.Key) (mask : Str)
    (V : ClassicalVerifier) (x : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2) :
    let copies := dimensions plans
    let m := mbqcPlanVertices plans
    let P := compactMBQCProver copies
    let bank := MBQCCopyBanks.bank (n := P.n) 0 m copies (Nat.zero_add _ ▸ le_rfl) le_rfl
    ∀ a : Path P 0 P.steps.length,
      let actual := adaptiveRecords P (retainedNext plans keys mask V x) 0 P.steps.length a []
      actual = placedRecords bank (jobs copies (replay plans 0 keys mask V x (actual.map Prod.snd))) := by
  intro copies m P bank
  let k := mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum
  have hCount : P.steps.length = k := retainedNext_compact_clock plans V x hCols
  have hReplay (rounds : ℕ) (hRound : rounds = k) (a : Path P 0 rounds) :
      let actual := adaptiveRecords P (retainedNext plans keys mask V x) 0 rounds a []
      actual = placedRecords bank (jobs copies (replay plans 0 keys mask V x (actual.map Prod.snd))) := by
    subst rounds
    exact retainedNext_compact_records plans keys mask V x hCap hCols a
  exact hReplay P.steps.length hCount

/-- The ideal retained computation can be checked wholly on the compact
MBQC paths. They use the original raw copy reports and their original
terminal keys, starting from the ideal product prepared by the Bell round. -/
theorem retainedController_ideal_compactTerminal (plans : List MBQCCopyPlan) (hM : mbqcPlanVertices plans ≤ r*r)
    (V : ClassicalVerifier) (x keyTape maskTape : Str) (hCap : 1 ≤ V.msgBound x)
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (axes : Fin (r*r) → Fin 9 → Axis)
    (hModes : ∀ i : Fin (mbqcPlanVertices plans), ∃ choice : Fin 4,
      axes (Fin.castLE hM i) 0 = ((rspCopyModes (plans.map MBQCCopyPlan.shape)).getD i.val .computational).axis choice)
    (finish : (Fin (r*r) → Fin 9 → Axis) → (Fin (r*r) → Qubits 9) → Transcript →
      Matrix (Qubits (compactMBQCProver (dimensions plans)).n) (Qubits (compactMBQCProver (dimensions plans)).n) ℂ)
    (probability : ℝ) :
    let copies := dimensions plans
    let P := compactMBQCProver copies
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let e (i : Fin (r*r)) := idealPreparationEnsemble (axes i)
    (∀ (bits : Fin (r*r) → Qubits 9) (raw : Str),
      let log := rspTagLabelLog r axes (fun i => List.ofFn (bits i))
      let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
      let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
      ∀ a : Path P 0 P.steps.length,
        let branch := adaptivePath P (retainedNext plans keys maskTape V x) 0 P.steps.length a [] initial
        raw.length = (CanonicalMBQC.tag r copies).outW.length →
        rspTagReplyAccepted r log raw = true →
        validateCopies plans 0 keys maskTape V x branch.1 = true →
        (finish axes bits (([],raw)::branch.1) * Matrix.vecMulVec branch.2 (star branch.2)).trace.re =
          probability * bornWeight branch.2) →
    (Ensemble.sequence (r*r) e).evaluate
      (rspRetainedTest (T.effectWithFinal (CanonicalMBQC.compactPlacement copies hM) finish) axes) = probability := by
  intro copies P T e hCompact
  apply retainedController_ideal_terminal plans hM V x keyTape maskTape hCap hCols axes hModes
    (CanonicalMBQC.compactPlacement copies hM) finish probability
  intro bits log ψ a hKeep w b branch hAccept
  let normalized := ∏ v : RSPTagVertex r, (Real.sqrt (((2 : ℝ)^9)⁻¹) : ℂ)
  let ideal : QState (r*r*9) := fun u => (∏ v : RSPTagVertex r, sourceBankAmplitude (axes (rspTagVertexOrder r v))
    (bits (rspTagVertexOrder r v)) (fun j => u (rspTagReferenceOrder r (v,j)))) * normalized
  have hIdeal : ψ = ideal := by
    funext u
    simp only [ψ,ideal,idealPreparationEnsemble_vec,Pi.smul_apply,smul_eq_mul,Finset.prod_mul_distrib,normalized]
    exact mul_comm _ _
  have hCount : T.steps.length = P.steps.length+1 := CanonicalMBQC.steps_length copies hM
  let send := T.next w b
  have hNil : send [] = [] := rfl
  obtain ⟨index,hIndex⟩ := CanonicalMBQC.idealPaths_compactMarginal copies hM axes bits normalized keyTape send hNil P.steps.length
  have hPath : ∃ (bell : Qubits (CanonicalMBQC.tag r copies).outW.length) (q : Path P 0 P.steps.length),
      let raw := List.ofFn bell
      let first := CanonicalMBQC.tag r copies
      let weight := bornWeight (rawResponse (some first) [] raw
        (appendZeroState ideal (CanonicalMBQC.work r copies)))
      let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
      let result := adaptivePath P send 0 P.steps.length q [([],raw)] initial
      branch.1 = result.1 ∧
        referenceMarginal (CanonicalMBQC.compactPlacement copies hM) (Matrix.vecMulVec branch.2 (star branch.2)) =
          (weight : ℂ) • Matrix.vecMulVec result.2 (star result.2) ∧
        bornWeight branch.2 = weight * bornWeight result.2 := by
    let full : Prover := ⟨CanonicalMBQC.width r copies,T.steps⟩
    have transport (clock : ℕ) (hc : clock = P.steps.length+1) (p : Path full 0 clock) :
        let actual := adaptivePath full send 0 clock p [] (appendZeroState ideal (CanonicalMBQC.work r copies))
        ∃ (bell : Qubits (CanonicalMBQC.tag r copies).outW.length) (q : Path P 0 P.steps.length),
          let raw := List.ofFn bell
          let weight := bornWeight (rawResponse (some (CanonicalMBQC.tag r copies)) [] raw
            (appendZeroState ideal (CanonicalMBQC.work r copies)))
          let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
          let result := adaptivePath P send 0 P.steps.length q [([],raw)] initial
          actual.1 = result.1 ∧
            referenceMarginal (CanonicalMBQC.compactPlacement copies hM) (Matrix.vecMulVec actual.2 (star actual.2)) =
              (weight : ℂ) • Matrix.vecMulVec result.2 (star result.2) ∧
            bornWeight actual.2 = weight * bornWeight result.2 := by
      subst clock
      obtain ⟨⟨bell,q⟩,rfl⟩ := index.surjective p
      exact ⟨bell,q,hIndex bell q⟩
    dsimp only [branch]
    rw [hIdeal]
    exact transport T.steps.length hCount a
  obtain ⟨bell,q,hTrace,hDensity,hWeight⟩ := hPath
  let raw := List.ofFn bell
  let initial := appendZeroState (rspMBQCPaddedInput log (mbqcPlanVertices plans) keyTape) (mbqcPlanVertices plans*7)
  let next := retainedNext plans (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x
  obtain ⟨tail,φ,_,hFrom,hTo⟩ := adaptivePath_sharedSuffix P send next 0 P.steps.length [([],raw)] [] q initial
    (fun tail _ => retainedNext_afterBell plans hM V x keyTape maskTape log hKeep raw tail)
  rw [hFrom] at hTrace hDensity hWeight
  change T.accept w b branch.1 = true at hAccept
  rw [hTrace,List.singleton_append,retainedAccept_afterBell plans hM V x keyTape maskTape log hKeep raw tail,
    Bool.and_eq_true] at hAccept
  have hChecked : validateCopies plans 0 (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x
      (adaptivePath P next 0 P.steps.length q [] initial).1 = true := by
    rw [hTo,List.nil_append]
    exact hAccept.2
  have hResult :
      (finish w b (([],raw)::(adaptivePath P next 0 P.steps.length q [] initial).1) *
        Matrix.vecMulVec (adaptivePath P next 0 P.steps.length q [] initial).2
          (star (adaptivePath P next 0 P.steps.length q [] initial).2)).trace.re =
        probability * bornWeight (adaptivePath P next 0 P.steps.length q [] initial).2 :=
    by
      obtain ⟨hAxes,hBits⟩ := retainedTagLog_banks axes bits
      change w = axes at hAxes
      change b = bits at hBits
      rw [hAxes,hBits]
      exact hCompact bits raw q List.length_ofFn hAccept.1 hChecked
  rw [hTo,List.nil_append] at hResult
  change
    (finish w b branch.1 * referenceMarginal (CanonicalMBQC.compactPlacement copies hM)
      (Matrix.vecMulVec branch.2 (star branch.2))).trace.re = probability * bornWeight branch.2
  rw [hTrace,hDensity,hWeight,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul,Complex.re_ofReal_mul]
  simp only [List.singleton_append] at hResult ⊢
  rw [hResult]
  ring

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPPhysicalFrontOutputEffect


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing IndependentEnsembleHybrid
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- On a passing source branch, the original compiled Bell round and
copy schedule carry an arbitrary terminal effect to the same compact
paths as the canonical placed continuation. The original raw replies,
clipping, Bell check, and copy checks are all retained. -/
theorem rspPublicRoutedSchedule_tagCopy_terminalEffect (params : PublicSource) (hK : 11 ≤ params.circuit.k)
    (hCompiler : RoutedTagCompilerCorrect f) (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (tr : Transcript) (hLen : tr.length = 2*rspAttemptCount p.calibration p.modes.length p.defect)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hCap : 3 ≤ V.msgBound x) (hReport : 8*p.side^2 ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (hSetup : ∀ q : Transcript, setup (V.view x tape q) = p.encode)
    (hNext : ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape q))) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params p.side N hK
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N hK copies hM
    let srcRaw := tr.map fun row => row.2.take (V.msgBound x)
    let decode := sourceFirstDecoder p.evalCode
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape srcRaw
    let next := fun q => (V.next (V.view x tape q)).take (V.msgBound x)
    let Q := routedSourceMBQCProver A d copies hData
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let P := compactMBQCProver copies
    let k := P.steps.length
    ∀ (hCount : log.attempts = N) (_hKept : p.modes.length ≤ log.retained.length) (hKeep : p.side*p.side ≤ log.retained.length)
      (hb : ∀ q ∈ log.retained, q.attempt < log.attempts) (hn : (log.retained.map RSPRetainedPreparation.attempt).Nodup),
    let keep : RSPTagVertex p.side ↪ Fin d.attempts := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let fit : d.attempts*d.tag.stride+p.side*p.side ≤ d.tag.pipeline.data := le_rfl
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let E := CanonicalMBQC.honestPlacement A d copies fit keep
    let C := remapProver ⟨CanonicalMBQC.width p.side copies,T.steps⟩ E
    let active := CanonicalMBQC.compactPlacement copies hM
    let placed := mbqcSplitPlacement (mbqcVertexCount copies) (routedComputationBase A d) (d.tag.width A)
      (routedComputationBase_fits A d copies hData) le_rfl
    next tr = rspVerifierTagMessage p.side log →
    ∀ (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ)
      (ψ : QState (d.tag.width A)),
    TagInterpreterReady (d.tag.pipeline.compilerWires A) (fun _ => false) ψ →
    let φ := appendZeroState ψ (mbqcVertexCount copies*7)
    let actual (q : Transcript) :=
      let rel := q.drop tr.length
      let raw := (rel.headD ([],[])).2.take (V.msgBound x)
      if rspTagReplyAccepted p.side log raw &&
        validateCopies plans (tr.length+1) (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x q
      then finish (([],raw)::rel.drop 1) else 0
    let canonical (q : Transcript) := if T.accept axes labels q then finish q else 0
    (quad (adaptiveTerminalEffect Q next (fun q => liftReferenceEffect placed (actual q))
      (2*N) (k+1) tr) φ).re =
      (quad (adaptiveTerminalEffect C (T.next axes labels)
        (fun q => liftReferenceEffect (active.trans E) (canonical q)) 0 (k+1) []) φ).re := by
  intro N A d copies hData srcRaw decode log next Q T P k hCount hKept hKeep hb hn
    keep fit axes labels E C active placed hPacket finish ψ hReady φ actual canonical
  let n := d.tag.width A
  let scratch := mbqcVertexCount copies*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let literal := CanonicalMBQC.honestLiteralTag A d fit keep
  let first := remapStep lift literal
  let real := remapStep lift (d.tag.step A)
  let data := routedComputationBase A d
  let hFit := routedComputationBase_fits A d copies hData
  let front := ((d.sourceSteps A) ++ [d.tag.step A]).map (remapStep lift)
  let send := T.next axes labels
  have hFront : front.length = 2*N+1 := by
    unfold front
    rw [List.length_map,List.length_append,d.sourceSteps_length A,List.length_singleton]
    rfl
  have hPlaced : active.trans E = placed := CanonicalMBQC.honestPlacement_compact A d copies hM fit keep
  have hMapped : (remapProver P placed).steps =
      let steps := placedMBQCSteps (n := n+scratch) data n copies hFit le_rfl
      steps.1 ++ steps.2 :=
    (placedMBQCSteps_full_remap data n copies hFit le_rfl).symm
  have hQ : Q.steps = front ++ (remapProver P placed).steps := by
    change (front ++ _) = front ++ (remapProver P placed).steps
    rw [hMapped]
    rfl
  have hC : C.steps = first :: (remapProver P placed).steps :=
    (CanonicalMBQC.honestPlacement_steps A d copies hM fit keep).trans (congrArg (first :: ·) hMapped.symm)
  have hReal : Q.steps[2*N]? = some real := routedSourceMBQC_tag_lookup A d copies hData
  have hFirst : C.steps[0]? = some first := by rw [hC]; rfl
  have hSend : send [] = [] := rfl
  have hWidth : real.outW.length = first.outW.length := by
    change ((d.tag.step A).outW.map lift).length = (literal.outW.map lift).length
    rw [List.length_map,List.length_map,d.tag.step_reportLength A]
    exact (rspTagNativeStep_report_length p.side _).symm
  let W : Qubits real.outW.length ≃ Qubits first.outW.length :=
    Equiv.arrowCongr (finCongr hWidth) (Equiv.refl Bool)
  have hWord (a : Qubits real.outW.length) : List.ofFn (W a) = List.ofFn a := by
    apply List.ext_getElem
    · simpa only [List.length_ofFn] using hWidth.symm
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  rw [hPlaced,adaptiveTerminalEffect_first Q next _ _ k tr φ real hReal,
    adaptiveTerminalEffect_first C send _ 0 k [] φ first hFirst,hSend]
  let g (a : Qubits first.outW.length) :=
    (quad (adaptiveTerminalEffect C send (fun q => liftReferenceEffect placed (canonical q)) 1 k [([],List.ofFn a)])
      (rawResponse (some first) [] (List.ofFn a) φ)).re
  change _ = ∑ a, g a
  rw [← W.sum_comp g]
  apply Finset.sum_congr rfl
  intro a _
  let raw := List.ofFn a
  let prior := tr ++ [(next tr,raw)]
  let realState := rawResponse (some (d.tag.step A)) (rspVerifierTagMessage p.side log) raw ψ
  let directState := rawResponse (some literal) [] raw ψ
  let realPost := appendZeroState realState scratch
  let directPost := appendZeroState directState scratch
  have hPrior : prior.length = 2*N+1 := by
    unfold prior
    rw [List.length_append,List.length_singleton,hLen]
  have hRawLen : raw.length ≤ V.msgBound x := by
    have hLenReal : real.outW.length = (d.tag.step A).outW.length := List.length_map ..
    exact List.length_ofFn.le.trans (hLenReal.le.trans ((d.tag.step_reportLength A).le.trans hReport))
  have hSource : log = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      (prior.map fun row => row.2.take (V.msgBound x)) := by
    change _ = rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape
      ((tr ++ [(next tr,raw)]).map fun row => row.2.take (V.msgBound x))
    simp only [List.map_append,List.map_cons,List.map_nil]
    rw [List.take_of_length_le hRawLen]
    exact (frontLog_appendBell S p tape srcRaw raw (by simpa only [srcRaw,List.length_map] using hLen)).1.symm
  have hMessage (tail : Transcript) : RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape (prior ++ tail)
      prior.length p plans (V.next (V.view x tape (prior ++ tail))) := by rw [hPrior]; exact hNext _
  have hClock : k = mbqcPlanEdgeRounds plans + (copies.map Prod.fst).sum :=
    retainedNext_compact_clock plans V x hCols
  have hEffect := frontTerminalEffect_afterBell_clipped S setup V x tape keyTape maskTape p plans prior raw log
    hCols hCap (hSetup prior) hValid hPlans hModes hSource hKept hKeep hM k hClock.le hMessage finish
  have hActual : adaptiveTerminalEffect P next actual 0 k prior =
      adaptiveTerminalEffect P send canonical 0 k [([],raw)] := by
    refine (adaptiveTerminalEffect_congr_prefix P next next actual _ 0 k prior prior (fun _ _ => rfl) ?_).trans hEffect
    intro tail _
    have hDrop : (prior++tail).drop tr.length = (next tr,raw)::tail := by
      unfold prior
      rw [List.append_assoc,List.drop_append_length]
      rfl
    have hPriorLen : prior.length = tr.length+1 := by simp only [prior,List.length_append,List.length_singleton]
    simp only [actual,hDrop,hPriorLen,List.headD_cons,List.drop_succ_cons,List.drop_zero,List.take_of_length_le hRawLen]
    have hTail : (prior++tail).drop (tr.length+1) = tail := by rw [← hPriorLen,List.drop_append_length]
    rw [hTail]
  have hTag := rspPublicRoutedSchedule_tag_marginal M B params hK hCompiler N log hCount hKeep hb hn ψ hReady raw
  have hMarginal : referenceMarginal placed (Matrix.vecMulVec realPost (star realPost)) =
      referenceMarginal placed (Matrix.vecMulVec directPost (star directPost)) := by
    let e := dataWire (d.tag.pipeline.layout A)
    let selected := wireOffset (d.attempts*d.tag.stride) hData
    have h := referenceMarginal_appendScratch_congr e selected scratch realState directState hTag
    rw [routedComputation_dataWire A d copies hData,mbqcSplitPlacement_appendScratch] at h
    exact h
  have hRealPost : rawResponse (some real) (next tr) raw φ = realPost := by
    rw [hPacket]
    exact rawResponse_appendZero scratch (d.tag.step A) _ raw ψ
  have hDirectPost : rawResponse (some first) [] raw φ = directPost :=
    rawResponse_appendZero scratch literal [] raw ψ
  change
    (quad (adaptiveTerminalEffect ⟨n+scratch,Q.steps⟩ next (fun q => liftReferenceEffect placed (actual q)) (2*N+1) k prior)
      (rawResponse (some real) (next tr) raw φ)).re =
    (quad (adaptiveTerminalEffect ⟨n+scratch,C.steps⟩ send (fun q => liftReferenceEffect placed (canonical q)) 1 k [([],List.ofFn (W a))])
      (rawResponse (some first) [] (List.ofFn (W a)) φ)).re
  rw [show List.ofFn (W a) = raw from hWord a,hRealPost,hDirectPost,hQ,hC,← hFront]
  have hA := adaptiveTerminalEffect_placedTail_marginal P placed front next actual 0 k prior realPost
  have hB := adaptiveTerminalEffect_placedTail_marginal P placed [first] send canonical 0 k [([],raw)] directPost
  rw [Nat.add_zero] at hA hB
  exact hA.trans (by rw [hActual,hMarginal]; exact hB.symm)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFrontRetainedLabels


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval RSPMBQCSharedReplay

/-- On a full retained bank, the compact axes and answer bits enumerate
the original chronological protected labels. -/
theorem RetainedContinuation.banks_retainedLabels {r : ℕ} [NeZero r]
    (log : RSPAttemptLog) (hLength : log.retained.length = r*r) :
    let keep := hLength.ge
    log.retainedLabels = List.ofFn (fun i => (RetainedContinuation.axes log keep i,
      RetainedContinuation.labels log keep i)) := by
  intro keep
  apply List.ext_getElem
  · simp only [RSPAttemptLog.retainedLabels,List.length_map,List.length_reverse,List.length_ofFn,hLength]
  · intro i hi hj
    simp only [RSPAttemptLog.retainedLabels,List.getElem_map,List.getElem_ofFn,
      RetainedContinuation.axes,RetainedContinuation.labels,keptAtTagVertex,Equiv.apply_symm_apply,
      List.get_eq_getElem]

/-- At the original cut, reading the capped source words and Bell word
separately preserves the original accepted flag and full retained log. -/
theorem rspFrontRetained_bellReplay (S : QFHEScheme) (p : RSPPublicSetup) [NeZero p.side]
    (V : ClassicalVerifier) (x tape : Str) (history : Transcript)
    (hLen : 2*rspAttemptCount p.calibration p.modes.length p.defect+1 ≤ history.length) :
    let source := 2*rspAttemptCount p.calibration p.modes.length p.defect
    let old := (history.take source).map (fun row => row.2.take (V.msgBound x))
    let word := ((history.drop source).headD ([],[])).2.take (V.msgBound x)
    let raw := (history.take (source+1)).map (fun row => row.2.take (V.msgBound x))
    let decode := sourceFirstDecoder p.evalCode
    let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape old
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw = log ∧
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape raw =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log word) := by
  intro source old word raw decode log
  have hSource : source < history.length := hLen
  have hWord : (history.drop source).headD ([],[]) = history[source] := by
    have hHead (rows : Transcript) : rows.headD ([],[]) = rows[0]?.getD ([],[]) := by cases rows <;> rfl
    rw [hHead,List.getElem?_drop,Nat.add_zero,List.getElem?_eq_getElem hSource]
    rfl
  have hRaw : raw = old ++ [word] := by
    unfold raw old word
    rw [List.take_succ_eq_append_getElem hSource,hWord,List.map_append,List.map_cons,List.map_nil]
  rw [hRaw]
  apply frontLog_appendBell S p tape old word
  simp only [old,List.length_map,List.length_take,Nat.min_eq_left hSource.le,source]

end QSampVerif.HNTest.NativeMeasurement

end


