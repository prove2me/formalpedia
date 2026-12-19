-- Prove2me | Definitions.hex_ee.hex_67.Def_CVQC_StatePreparation_8de21c988a
-- name    : CVQC_StatePreparation_8de21c988a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:31:34.056303+00:00
-- url     : https://prove2.me/theorems/ee67e2f1-b3ed-58ac-ab2c-d6312e859425
-- title:
--   RSP Full Retained Output Mass
-- statement:
--   - **RSP Full Retained Output Mass.** The actual fixed-tape output event of the full appended prover equals the retained source effect with the same physical finish law.
--
--   The corresponding formal source files are [Lem_QSampVerif_RSPFullRetainedOutputMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFullRetainedOutputMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPFullRetainedOutputMass.lean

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

import Definitions.hex_aa.hex_fb.Def_CVQC_Protocol_f4cba93cb0
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d



set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 8500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer RSPMBQCSharedReplay
open _root_.QSampVerif.NativeEvalProgram HonestSourceEval BoundedStackExecution Turing IndependentEnsembleHybrid
open scoped Matrix Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable {f g : Str → Str}
variable (B : TM2ComputableInPolyTime (id : Str → Str) id g) [∀ k, Fintype (B.tm.Γ k)]
variable (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The actual fixed-tape output event of the full appended prover
equals the retained source effect with the same physical finish law. -/
theorem rspPublicRoutedSchedule_completeOutputMass (params : PublicSource) (hK : 11 ≤ params.circuit.k)
    (hCompiler : RoutedTagCompilerCorrect f) (S : QFHEScheme) (setup : Str → Str) (front V : ClassicalVerifier)
    (x tape keyTape maskTape : Str) (p : RSPPublicSetup) [NeZero p.side] (plans : List MBQCCopyPlan)
    (hValid : p.Valid) (hPlans : ∀ q ∈ plans, q.Valid)
    (hCode : p.evalCode = sourceCircuit.code)
    (hModes : p.modes = rspPaddedModes p.defect (rspCopyModes (plans.map MBQCCopyPlan.shape)))
    (hCols : ∀ i : Fin (dimensions plans).length, 0 < (dimensions plans)[i].2)
    (hFit : SourcePacketsFit S p.security p.depth params.packetSize params.data params.gates params.reports)
    (hCap : rspHonestMessageCap p.side (rspAttemptCount p.calibration p.modes.length p.defect) params.packetSize params.reports ≤ front.msgBound x)
    (hM : mbqcPlanVertices plans ≤ p.side*p.side)
    (hSetup : ∀ q : Transcript, setup (front.view x tape q) = p.encode)
    (hNext : ∀ q : Transcript, RSPMBQCFrontNextSpec S setup front x tape keyTape maskTape q
      (2*rspAttemptCount p.calibration p.modes.length p.defect+1) p plans (front.next (front.view x tape q)))
    {decode : Str → Str} (D : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (D.tm.Γ k)]
    (gates reports rounds : ℕ) (event : Finset Str) (hCapEq : V.msgBound x = front.msgBound x)
    (hNextV : ∀ tr : Transcript, tr.length < front.rounds x →
      V.next (V.view x tape tr) = front.next (front.view x tape tr)) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let A := M.toTM2ComputableAux
    let d := rspPublicRoutedSchedule B M params p.side N hK
    let copies := dimensions plans
    let hData := rspPublicRoutedSchedule_data_fit B M params p.side N hK copies hM
    let prep := routedSourceMBQCProver A d copies hData
    let P := compactMBQCProver copies
    let T := mbqcRetainedContinuation plans hM front x keyTape maskTape
    let placed := mbqcSplitPlacement (mbqcVertexCount copies) (routedComputationBase A d) (d.tag.width A)
      (routedComputationBase_fits A d copies hData) le_rfl
    let E := sharedEvalBounds D prep.n gates reports
    let Q := appendSharedPipeline D.toTM2ComputableAux prep.appendDisclosure E rfl rounds
    let work := rounds*(E.width D.toTM2ComputableAux-E.data)
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let accept (tr : Transcript) := acceptedEvent (V.output (V.view x tape tr)) event
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let start := 2*N+1
    front.rounds x = prep.steps.length →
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
        Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      (∀ axes labels rel hist,
        ProtocolPreparedFinishHistory S p front V x (tape.drop sourceBits) (List.ofFn fun i => (axes i,labels i))
          (protocolFinishRaw (V.msgBound x) rel) (tape,hist) →
        ∀ ψ : QState prep.n,
          runFrom (party next accept) Q (some [true]) (front.rounds x+1) rounds hist (appendZeroState ψ work) =
            (finish axes labels rel * referenceMarginal placed (Matrix.vecMulVec ψ (star ψ))).trace.re) →
      (∑ s ∈ event, runParty (V.party x tape) Q (front.rounds x+1+rounds) (some s)) =
        d.retainedTapeMass (S := S) (κ := p.security) (L := p.depth) (bits := p.bits)
          p.calibration p.defect p.modes hValid.2.2.2.2.symm.le
          (T.effectWithFinal (CanonicalMBQC.compactPlacement copies hM) finish) tape := by
  intro N A d copies hData prep P T placed E Q work next accept sourceBits start hFront hOutput hReject finish hFinish
  let k := P.steps.length+1
  let n := d.tag.width A
  let scratch := mbqcVertexCount copies*7
  let lift := Fin.castLEEmb (Nat.le_add_right n scratch)
  let tail := placedMBQCSteps (n := n+scratch) (routedComputationBase A d) n copies
    (routedComputationBase_fits A d copies hData) le_rfl
  let frontNext (tr : Transcript) := (front.next (front.view x tape tr)).take (front.msgBound x)
  let terminal := rspFrontRetainedOutputEffect S p hValid plans front x tape keyTape maskTape placed finish
  let msg := rspIndexedMessage S p.security p.depth p.bits p.calibration p.defect p.modes tape
  have hMapped : tail.1 ++ tail.2 = (remapProver P placed).steps :=
    placedMBQCSteps_full_remap (routedComputationBase A d) n copies (routedComputationBase_fits A d copies hData) le_rfl
  have hClock : 2*N+k = prep.steps.length := by
    change 2*N+k = (((d.sourceSteps A ++ [d.tag.step A]).map (remapStep lift)) ++ (tail.1 ++ tail.2)).length
    rw [hMapped,List.length_append,List.length_map,List.length_append,d.sourceSteps_length A,List.length_singleton]
    change 2*N+(P.steps.length+1) = 2*N+1+(P.steps.map (remapStep placed)).length
    rw [List.length_map]
    omega
  have hRunClock : front.rounds x+1+rounds = 2*N+(k+(rounds+1)) := by omega
  have hMinLen : start ≤ front.rounds x := by dsimp only [k,start] at *; omega
  have hCallbacks (hist : Transcript) (hh : hist.length < front.rounds x) : next hist = frontNext hist := by
    change (V.next (V.view x tape hist)).take (V.msgBound x) = (front.next (front.view x tape hist)).take (front.msgBound x)
    rw [hNextV hist hh,hCapEq]
  have hFixed (hist : Transcript) (hh : hist.length < 2*d.attempts) : next hist = msg hist.length := by
    have hFront' : hist.length < front.rounds x := by
      change hist.length < 2*N at hh
      omega
    exact (hCallbacks hist hFront').trans (rspFront_indexedMessage_eq S setup front x tape keyTape maskTape p plans hist
      params.packetSize params.data params.gates params.reports hFit hCap hValid (hSetup hist) hh (hNext hist))
  have hFrontRun := rspFrontRetainedOutputEffect_afterDisclosure S p hValid front V x tape keyTape maskTape plans Q rounds
    placed (fun ψ => appendZeroState ψ work) event hCapEq hMinLen hOutput hReject finish hFinish
  have hFinish' (hist : Transcript) (hLen : hist.length = prep.steps.length) (ψ : QState prep.n) :
      runFrom (party next accept) Q (some [true]) (prep.steps.length+1) rounds
        (hist ++ [(next hist,[])]) (appendZeroState ψ work) = (quad (terminal hist) ψ).re := by
    have h := hFrontRun hist (hLen.trans hFront.symm) ψ
    exact (congrArg (fun j => runFrom (party next accept) Q (some [true]) (j+1) rounds
      (hist ++ [(next hist,[])]) (appendZeroState ψ work)) hFront).symm.trans h
  have hSource := d.sharedEval_sourcePaths D A copies hData gates reports rounds next accept msg hFixed (k+(rounds+1))
  let output (tr : Transcript) := V.output (V.view x tape tr)
  let outcome (a : Fin d.attempts → d.AttemptOutcome) :=
    let past := pathTranscript (d.prover A) msg 0 (2*N) (d.sourcePaths A a)
    let states := fun i => d.attemptState msg a i (zeroState d.attempt.n)
    let ψ := appendZeroState (d.bankState A states) scratch
    (quad (adaptiveTerminalEffect prep frontNext terminal (2*N) k past) ψ).re
  have hGroup : runParty (party next accept) Q (2*N+(k+(rounds+1))) (some [true]) = ∑ a, outcome a := by
    refine hSource.trans ?_
    apply Finset.sum_congr rfl
    intro a _
    let path := d.sourcePaths A a
    let past := pathTranscript (d.prover A) msg 0 (2*N) path
    let states := fun i => d.attemptState msg a i (zeroState d.attempt.n)
    let ψ := appendZeroState (d.bankState A states) scratch
    have hPast : past.length = 2*N := pathTranscript_length (d.prover A) msg 0 (2*N) path
    have hState := appendZeroState_appendZeroState (d.bankState A states) scratch work (Nat.add_assoc n scratch work)
    have hSplice := runFrom_shared_preparationEffect D.toTM2ComputableAux prep E rfl rounds next accept
      (2*N) k hClock past hPast ψ terminal hFinish'
    have hSame : adaptiveTerminalEffect prep next terminal (2*N) k past =
        adaptiveTerminalEffect prep frontNext terminal (2*N) k past := by
      apply adaptiveTerminalEffect_congr_prefix
      · intro suffix hs
        apply hCallbacks
        rw [List.length_append,hPast,hFront,← hClock]
        exact Nat.add_lt_add_left hs _
      · intro suffix _
        rfl
    rw [hSame] at hSplice
    rw [hState] at hSplice
    exact hSplice
  calc
    _ = runParty (party next accept) Q (front.rounds x+1+rounds) (some [true]) :=
      (runFrom_event_eq_sum Q next output 0 (front.rounds x+1+rounds) [] (zeroState Q.n) event).symm
    _ = ∑ a, outcome a := by rw [hRunClock]; exact hGroup
    _ = _ := rspPublicRoutedSchedule_retainedOutputMass B M params hK hCompiler S setup front x tape keyTape maskTape p plans
      hValid hPlans hCode hModes hCols hFit hCap hM hSetup hNext finish

end

end QSampVerif.HNTest.NativeMeasurement


