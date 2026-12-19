-- Prove2me | Definitions.hex_4d.hex_e5.Def_CVQC_StatePreparation_deaa8d9a3e
-- name    : CVQC_StatePreparation_deaa8d9a3e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:08:21.146437+00:00
-- url     : https://prove2.me/theorems/4de5589a-d5f8-5dbe-a9fa-4f759f422e83
-- title:
--   RSP Front Retained Output Mass
-- statement:
--   - **RSP Front Retained Output Mass.** Apply the terminal effect using the retained source log and the original capped Bell and copy replies.
--   - **RSP Routed Retained Event Bound.** Apply the retained-source concentration and QFHE hybrid to any bounded output event on the original public routed schedule.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPFrontRetainedOutputMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFrontRetainedOutputMass.lean), [Lem_QSampVerif_RSPRoutedRetainedEventBound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPRoutedRetainedEventBound.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFrontRetainedOutputMass.lean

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

import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_98.hex_5b.Def_CVQC_StatePreparation_30f8d8805c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPFrontRetainedOutputMass


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open NativeEvalProgram HonestSourceEval BoundedStackExecution Turing IndependentEnsembleHybrid
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Apply the terminal effect using the retained source log and the
original capped Bell and copy replies. -/
def rspRetainedOutputFromLog (p : RSPPublicSetup) [NeZero p.side]
    (hValid : p.Valid) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x keyTape maskTape : Str)
    {ambient n : ℕ} (placed : Fin n ↪ Fin ambient)
    (finish : (Fin (p.side*p.side) → Fin 9 → Axis) → (Fin (p.side*p.side) → Qubits 9) →
      Transcript → Matrix (Qubits n) (Qubits n) ℂ) (source : ℕ) (log : RSPAttemptLog) (history : Transcript) :
    Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let after := history.drop source
  let raw := (after.headD ([],[])).2.take (V.msgBound x)
  let keys := rspMBQCKeyList log (mbqcPlanVertices plans) keyTape
  if h : rspAttemptChecks p.calibration p.defect p.modes.length log = true then
    if rspTagReplyAccepted p.side log raw && validateCopies plans (source+1) keys maskTape V x history then
      let hKeep : p.side*p.side ≤ log.retained.length :=
        hValid.2.2.2.2.symm.le.trans (rspAttemptChecks_kept_size h)
      liftReferenceEffect placed (finish (RetainedContinuation.axes log hKeep) (RetainedContinuation.labels log hKeep)
        (([],raw)::after.drop 1))
    else 0
  else 0

/-- The guarded physical terminal effect reads the ordinary source log and
the original Bell and copy replies at their chronological offsets. -/
def rspFrontRetainedOutputEffect (S : QFHEScheme) (p : RSPPublicSetup) [NeZero p.side]
    (hValid : p.Valid) (plans : List MBQCCopyPlan) (V : ClassicalVerifier) (x tape keyTape maskTape : Str)
    {ambient n : ℕ} (placed : Fin n ↪ Fin ambient)
    (finish : (Fin (p.side*p.side) → Fin 9 → Axis) → (Fin (p.side*p.side) → Qubits 9) →
      Transcript → Matrix (Qubits n) (Qubits n) ℂ) (history : Transcript) :
    Matrix (Qubits ambient) (Qubits ambient) ℂ :=
  let source := 2*rspAttemptCount p.calibration p.modes.length p.defect
  let sourceWords := (history.take source).map (fun row => row.2.take (V.msgBound x))
  let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape sourceWords
  rspRetainedOutputFromLog p hValid plans V x keyTape maskTape placed finish source log history

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The native fixed-tape preparation evaluates the retained output effect
on the same grouped source branches as the analytic tape mass. -/
theorem rspPublicRoutedSchedule_retainedOutputMass (params : PublicSource) (hK : 11 ≤ params.circuit.k)
    (hCompiler : RoutedTagCompilerCorrect f) (S : QFHEScheme) (setup : Str → Str) (V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hCode : p.evalCode = sourceCircuit.code)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hFit : SourcePacketsFit S p.security p.depth params.packetSize params.data params.gates params.reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) params.packetSize params.reports ≤ V.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (hSetup : ∀ q : Transcript, setup (V.view x tape q) = p.encode)
    (hNext : ∀ q : Transcript, RSPMBQCFrontNextSpec S setup V x tape keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (V.next (V.view x tape q))) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params p.side N hK
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N hK copies hM
    let Q := routedSourceMBQCProver A d copies hData
    let P := compactMBQCProver copies
    let T := mbqcRetainedContinuation plans hM V x keyTape maskTape
    let placed := mbqcSplitPlacement (mbqcVertexCount copies) (routedComputationBase A d) (d.tag.width A)
      (routedComputationBase_fits A d copies hData) le_rfl
    let message := rspIndexedMessage S p.security p.depth p.bits p.calibration p.defect p.modes tape
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    ∀ finish : (Fin (p.side*p.side) → Fin 9 → Axis) → (Fin (p.side*p.side) → Qubits 9) →
        Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      let terminal := rspFrontRetainedOutputEffect S p hValid plans V x tape keyTape maskTape placed finish
      (∑ a : Fin d.attempts → d.AttemptOutcome,
        let past := pathTranscript (d.prover A) message 0 (2*N) (d.sourcePaths A a)
        let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
        let ψ := appendZeroState (d.bankState A states) (mbqcVertexCount copies*7)
        (quad (adaptiveTerminalEffect Q next terminal (2*N) (P.steps.length+1) past) ψ).re) =
      d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
        p.calibration p.defect p.modes hValid.2.2.2.2.symm.le
        (T.effectWithFinal (CanonicalMBQC.compactPlacement copies hM) finish) tape := by
  intro N A d copies hData Q P T placed message next finish terminal
  let decode := sourceFirstDecoder p.evalCode
  let coins := fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape
  let src := params.bounds B
  have hFits (s : RoundStep (d.prover A).n) (hs : s ∈ (d.prover A).steps) : s.outW.length ≤ V.msgBound x := by
    have h := sourceSchedule_report_fits A B.toTM2ComputableAux d.tag N src questionCap hK
      le_rfl rfl (Nat.le_add_right _ _) params.packetSize
    exact (h s hs).trans hCap
  have hCap3 : 3 ≤ V.msgBound x := by unfold rspHonestMessageCap at hCap; omega
  have hReport : 8*p.side^2 ≤ V.msgBound x := by unfold rspHonestMessageCap at hCap; omega
  let mass (code : Str) :=
    ∑ a : Fin d.attempts → d.AttemptOutcome,
      let replies := fun j => (rawAttemptReplies d a).getD j ([],[])
      let log := rspIndexedLog (sourceFirstDecoder code) p.calibration p.defect p.modes coins replies N
      if h : rspAttemptChecks p.calibration p.defect p.modes.length log = true then
        let hKeep := hValid.2.2.2.2.symm.le.trans (rspAttemptChecks_kept_size h)
        let hb := rspIndexedLog_retained_banks p.calibration p.defect p.modes (sourceFirstDecoder code) coins replies N
        let keep := rspTagChosenAttempts p.side log hKeep hb.1 hb.2
        let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
        (∏ i : Outside keep, bornWeight (states i.val)) *
          ∑ s : RSPTagVertex p.side → d.AttemptSpectator,
            (quad (T.effectWithFinal (CanonicalMBQC.compactPlacement copies hM) finish log)
              (d.retainedProduct keep states s)).re
      else 0
  change _ = mass sourceCircuit.code
  refine Eq.trans ?_ (congrArg mass hCode)
  unfold mass
  apply Finset.sum_congr rfl
  intro a _
  let path := d.sourcePaths A a
  let past := pathTranscript (d.prover A) message 0 (2*N) path
  let sourceWords := past.map (fun row => row.2.take (V.msgBound x))
  let replies := fun j => (rawAttemptReplies d a).getD j ([],[])
  let log := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape sourceWords
  let indexed := rspIndexedLog decode p.calibration p.defect p.modes coins replies N
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  let ψ := d.bankState A states
  let φ := appendZeroState ψ (mbqcVertexCount copies*7)
  have hLen : past.length = 2*N := pathTranscript_length (d.prover A) message 0 (2*N) path
  have hLog : log = indexed := by
    have hClipped : sourceWords = past.map Prod.snd := pathTranscript_take_reports (d.prover A) message
      (V.msgBound x) hFits 0 (2*N) path
    change rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape sourceWords = _
    rw [hClipped]
    exact d.sourcePaths_log A S p.security p.depth p.bits p.calibration p.defect p.modes decode tape message a
  have hSourceClock : 2*rspAttemptCount p.calibration p.modes.length p.defect = past.length := hLen.symm
  change (quad (adaptiveTerminalEffect Q next terminal (2*N) (P.steps.length+1) past) φ).re = _
  by_cases hPass : rspAttemptChecks p.calibration p.defect p.modes.length log = true
  · have hPassIndex : rspAttemptChecks p.calibration p.defect p.modes.length indexed = true := hLog ▸ hPass
    rw [dif_pos hPassIndex]
    have hCount : log.attempts = N := (congrArg RSPAttemptLog.attempts hLog).trans rfl
    have hKept : p.modes.length ≤ log.retained.length := rspAttemptChecks_kept_size hPass
    have hKeep : p.side*p.side ≤ log.retained.length := hValid.2.2.2.2.symm.le.trans hKept
    have hBanks (l : RSPAttemptLog) (lh : l = indexed) :
        (∀ q ∈ l.retained, q.attempt < l.attempts) ∧ (l.retained.map RSPRetainedPreparation.attempt).Nodup := by
      rw [lh]
      exact rspIndexedLog_retained_banks p.calibration p.defect p.modes decode coins replies N
    obtain ⟨hb,hn⟩ := hBanks log hLog
    have hPacket : next past = rspVerifierTagMessage p.side log := by
      have hSpec := rspFront_sourceMessage_eq S setup V x tape keyTape maskTape p plans past params.packetSize params.data
        params.gates params.reports hFit hCap hValid (hSetup past) (by omega) (hNext past)
      have hMsg := rspVerifierNext_tag S p.security p.depth p.bits p.calibration p.defect p.side p.modes decode tape sourceWords
        (by simpa only [sourceWords,List.length_map] using hLen)
      have hSelected : (if rspAttemptChecks p.calibration p.defect p.modes.length log then rspVerifierTagMessage p.side log else []) =
          rspVerifierTagMessage p.side log := if_pos hPass
      exact hSpec.trans (hMsg.trans hSelected)
    let axes := RetainedContinuation.axes log hKeep
    let labels := RetainedContinuation.labels log hKeep
    let tailEffect (tr : Transcript) :=
      let after := tr.drop past.length
      let raw := (after.headD ([],[])).2.take (V.msgBound x)
      if rspTagReplyAccepted p.side log raw &&
        validateCopies plans (past.length+1) (rspMBQCKeyList log (mbqcPlanVertices plans) keyTape) maskTape V x tr
      then finish axes labels (([],raw)::after.drop 1) else 0
    have hTerm : adaptiveTerminalEffect Q next terminal (2*N) (P.steps.length+1) past =
        adaptiveTerminalEffect Q next (fun tr => liftReferenceEffect placed (tailEffect tr)) (2*N) (P.steps.length+1) past := by
      apply adaptiveTerminalEffect_congr_prefix Q next next _ _ _ _ past past (fun _ _ => rfl)
      intro tail _
      simp only [terminal,rspFrontRetainedOutputEffect,hSourceClock,List.take_append_length]
      change rspRetainedOutputFromLog p hValid plans V x keyTape maskTape placed finish past.length log (past++tail) = _
      unfold rspRetainedOutputFromLog
      rw [dif_pos hPass]
      dsimp only [tailEffect]
      split
      · rfl
      · simp only [liftReferenceEffect_zero]
    have hBell := rspPublicRoutedSchedule_tagCopy_terminalEffect B M params hK hCompiler S setup V x tape keyTape maskTape p plans
      past hLen hValid hPlans hModes hCols hCap3 hReport hM hSetup hNext hCount hKept hKeep hb hn
      hPacket (finish axes labels) ψ (bankState_tagReady A d states)
    let keep := (rspTagChosenAttempts p.side log hKeep hb hn).trans (Fin.castLEEmb hCount.le)
    let E := CanonicalMBQC.honestPlacement A d copies le_rfl keep
    let compact := CanonicalMBQC.compactPlacement copies hM
    have hCanonical :
        (fun q => liftReferenceEffect (compact.trans E) (if T.accept axes labels q then finish axes labels q else 0)) =
        (fun q => liftReferenceEffect E (if T.accept axes labels q then liftReferenceEffect compact (finish axes labels q) else 0)) := by
      funext q
      by_cases h : T.accept axes labels q = true
      · simp only [if_pos h,liftReferenceEffect_trans]
      · simp only [if_neg h,liftReferenceEffect_zero]
    have hTime : T.steps.length = P.steps.length+1 := CanonicalMBQC.steps_length copies hM
    have hMass := CanonicalMBQC.honestPlacement_outputEffect A d copies (show d.attempts*d.tag.stride+p.side*p.side ≤ d.tag.pipeline.data from le_rfl)
      T log hKeep keep states compact finish
    dsimp only at hBell hMass
    rw [hTime] at hMass
    have hMove := congrArg (fun e => (quad e φ).re) hTerm
    refine hMove.trans (hBell.trans ?_)
    change (quad (adaptiveTerminalEffect (remapProver ⟨CanonicalMBQC.width p.side copies,T.steps⟩ E)
      (T.next axes labels) (fun q => liftReferenceEffect (compact.trans E)
        (if T.accept axes labels q then finish axes labels q else 0)) 0 (P.steps.length+1) []) φ).re = _
    rw [hCanonical]
    refine hMass.trans ?_
    let keepIndex : p.side*p.side ≤ indexed.retained.length := hValid.2.2.2.2.symm.le.trans
      (rspAttemptChecks_kept_size hPassIndex)
    let hbIndex := hBanks indexed rfl
    let selectIndex := rspTagChosenAttempts p.side indexed keepIndex hbIndex.1 hbIndex.2
    let eval (l : RSPAttemptLog) (e : RSPTagVertex p.side ↪ Fin d.attempts) :=
      (∏ i : Outside e, bornWeight (states i.val)) *
        ∑ s : RSPTagVertex p.side → d.AttemptSpectator,
          (quad (T.effectWithFinal compact finish l) (d.retainedProduct e states s)).re
    have hEval (l : RSPAttemptLog) (hl : l = indexed) (hN : l.attempts = N)
        (hK : p.side*p.side ≤ l.retained.length) (hA : ∀ q ∈ l.retained, q.attempt < l.attempts)
        (hB : (l.retained.map RSPRetainedPreparation.attempt).Nodup) :
        eval l ((rspTagChosenAttempts p.side l hK hA hB).trans (Fin.castLEEmb hN.le)) = eval indexed selectIndex := by
      subst l
      have hSelect : (rspTagChosenAttempts p.side indexed hK hA hB).trans (Fin.castLEEmb hN.le) = selectIndex := by
        apply Function.Embedding.ext
        intro i
        rfl
      rw [hSelect]
    exact hEval log hLog hCount hKeep hb hn
  · have hFailIndex : ¬ rspAttemptChecks p.calibration p.defect p.modes.length indexed = true := hLog ▸ hPass
    rw [dif_neg hFailIndex]
    have hTerm : adaptiveTerminalEffect Q next terminal (2*N) (P.steps.length+1) past =
        adaptiveTerminalEffect Q next (fun _ => 0) (2*N) (P.steps.length+1) past := by
      apply adaptiveTerminalEffect_congr_prefix Q next next _ _ _ _ past past (fun _ _ => rfl)
      intro tail _
      simp only [terminal,rspFrontRetainedOutputEffect,hSourceClock,List.take_append_length]
      change rspRetainedOutputFromLog p hValid plans V x keyTape maskTape placed finish past.length log (past++tail) = 0
      unfold rspRetainedOutputFromLog
      rw [dif_neg hPass]
    rw [hTerm,adaptiveTerminalEffect_quad]
    simp [quad]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPRoutedRetainedEventBound


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval IndependentEnsembleHybrid
open scoped Classical Matrix

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- Apply the retained-source concentration and QFHE hybrid to any bounded
output event on the original public routed schedule. -/
theorem honestRoutedRetainedEvent_le {S : QFHEScheme} {f g : Str → Str}
    (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
    (params : PublicSource) (hParams : params.circuit = sourceCircuit) (hK : 11 ≤ params.circuit.k)
    (p : RSPPublicSetup) [NeZero p.side] (hValid : p.Valid)
    (hPackets : SourcePacketsFit S p.security p.depth params.packetSize params.data params.gates params.reports)
    (hCompiler : SourceCompilerCorrect S g)
    (σ ε : ℝ) (hε : 0 ≤ ε) (hCorrect : S.CorrectWithin p.security p.depth σ ε)
    (hDepth : QAlgorithms.Complexity.depth sourceCircuit.circ ≤ p.depth) (hSize : (sourceCircuit.size : ℝ) ≤ σ)
    (effect : RSPAttemptLog → Matrix (Qubits (p.side*p.side*9)) (Qubits (p.side*p.side*9)) ℂ)
    (hEffect : ∀ log, IndependentEnsembleHybrid.IsEffect (effect log)) (hLabel : RSPRetainedEffectDependsOnLabels effect)
    (ideal : ℝ) (hProbability : ideal ≤ 1)
    (hIdeal : ∀ axes : Fin (p.side*p.side) → Fin 9 → Axis,
      (∀ i : Fin (p.side*p.side), ∃ c : Fin 4, axes i 0 = (p.modes.getD i.val .computational).axis c) →
      ideal ≤ (Ensemble.sequence (p.side*p.side) (fun i => idealPreparationEnsemble (axes i))).evaluate
        (rspRetainedTest effect axes)) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let d := rspPublicRoutedSchedule B M params p.side N hK
    ideal - (Real.exp (-(p.defect : ℝ)/8) + Real.exp (-(9*(p.modes.length : ℝ)/8)) +
      N*(ε+2*((2 : ℝ)^p.bits)⁻¹) + (p.side*p.side : ℕ)*ε) ≤
      rspFairAverage (fun tape : Qubits (N*rspAttemptCoinWidth S p.security p.depth p.bits) =>
        d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
          p.calibration p.defect p.modes hValid.2.2.2.2.ge effect (List.ofFn tape)) := by
  cases params with
  | mk circuit packetSize data gates reports hFit =>
    change circuit = sourceCircuit at hParams
    subst circuit
    intro N d
    exact honestRetainedEventCompleteness_of_ideal B M p.security p.depth p.bits p.calibration p.defect p.modes
      packetSize data gates reports hFit d.tag le_rfl rfl (Nat.le_add_right ..)
      hValid.1 hValid.2.1 hValid.2.2.1 hValid.2.2.2.2.ge hPackets hCompiler σ ε hε hCorrect hDepth hSize
      effect hEffect hLabel ideal hProbability hIdeal

end

end QSampVerif.HNTest.NativeMeasurement

end


