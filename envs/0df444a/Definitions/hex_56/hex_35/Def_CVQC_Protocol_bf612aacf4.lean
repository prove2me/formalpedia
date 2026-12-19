-- Prove2me | Definitions.hex_56.hex_35.Def_CVQC_Protocol_bf612aacf4
-- name    : CVQC_Protocol_bf612aacf4
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T04:26:36.754033+00:00
-- url     : https://prove2.me/theorems/563553d9-da60-53ed-b559-11f924a2f4bd
-- title:
--   Protected Bell Suffix
-- statement:
--   - **Protected Bell Suffix.** The protected post-Bell circuit accepts with the original suffix on a realized source log and its actual passing clipped Bell reply.
--   - **Source Terminal Replay.** The Bell template consumes the original protected reply ports in order and clips the result at the verifier's original message cap.
--   - **Bell Pulled Effect.** Split the actual grouped terminal effect into the literal Bell response effects. The native Bell question and quantum pullbacks are common to every private relabeling with the same retained locations and computation labels.
--   - **Source Terminal Circuit.** One native terminal circuit handles every realized protected record at the fixed source setup, with a polynomial bound in the physical inputs and the original encoded continuation advice.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeProtectedBellSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeProtectedBellSuffix.lean), [Lem_QSampVerif_ProtocolNativeSourceTerminalReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceTerminalReplay.lean), [Lem_QSampVerif_ProtocolNativeBellPulledEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeBellPulledEffect.lean), [Lem_QSampVerif_ProtocolNativeSourceTerminalCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceTerminalCircuit.lean), [Lem_QSampVerif_ProtocolNativeRawBellEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeRawBellEffect.lean), [Lem_QSampVerif_ProtocolNativeSourceChallengeTerminal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceChallengeTerminal.lean), [Lem_QSampVerif_ProtocolNativeRawMinorityBound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeRawMinorityBound.lean), [Lem_QSampVerif_ProtocolNativeClosedMinorityGroup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeClosedMinorityGroup.lean), [Lem_QSampVerif_ProtocolNativeMinorityPathGroup](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeMinorityPathGroup.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeProtectedBellSuffix.lean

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

import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_f2.hex_26.Def_CVQC_StatePreparation_bc00e4110a
import Definitions.hex_6d.hex_10.Def_CVQC_StatePreparation_c1b6b1027c
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_91.hex_3f.Def_CVQC_StatePreparation_0332ab8b40
import Definitions.hex_60.hex_c7.Def_CVQC_StatePreparation_cd1dcdb30d
import Definitions.hex_cb.hex_f8.Def_CVQC_StatePreparation_71260a9ae4
import Definitions.hex_16.hex_89.Def_CVQC_StatePreparation_144f7f97ee


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeProtectedBellSuffix


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open Turing NativeTapeTemplate
open scoped Classical Matrix

/-- The protected post-Bell circuit accepts with the original suffix
on a realized source log and its actual passing clipped Bell reply. -/
theorem protocolNativeProtectedPostBell_realizedCircuit
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT) :
    ∃ wires gates : Polynomial ℕ, ∀ (lam : ℕ) (C : TargetCircuit) (base : Str),
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
      let cap := V.msgBound x
      let later := base.drop sourceBits
      let start := 2*N+1
      let after := V.rounds x-start
      let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
      ∀ {tape : ℕ} (P : Prover) (D : QDistinguisher) (_hD : D.inW.Nodup) (width budget : ℕ)
        (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
        (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (label : ℕ → Fin 9 → Fin tape)
        (bell : Template tape),
        let req := rspIndexedRequest p.calibration p.defect p.modes coins
        let data := nativeSourcePostBellData A seed x later K N req label bell
        let Q := boundedRelativeProver P start after
        rspChoosePreparation p.calibration K p.defect seed = true →
        tape ≤ budget → Q.size ≤ budget → D.size ≤ budget → after ≤ budget → cap ≤ budget →
        (data.stageInput Q 0).length ≤ budget →
        ∃ m, ∃ G : Layered m, ∃ answer : Fin m, ∃ place : Fin (P.n+tape) ↪ Fin m,
          m ≤ wires.eval budget ∧ numInstr G ≤ gates.eval budget ∧ (∀ l ∈ G, LayerOk l) ∧
          ∀ (a : Qubits tape) (actualTape : Str) (history : Transcript) (msg report : Str) (ψ : QState P.n),
            let log := nativeSourceProtectedLog K N req (fun i j => a (label i j))
            let pre := history++[(msg,report)]
            ProtocolSourceLogRealized S p cap later log (actualTape,history) →
            instantiate a bell = report.take cap →
            (rspAttemptChecks p.calibration p.defect K log && @rspTagReplyAccepted p.side side log (report.take cap)) = true →
            (∀ tail : Transcript, tail.length = after → ∀ s, V.output (V.view x actualTape (pre++tail)) = some s → s.length = width) →
            (∑ y : Qubits m, if y answer then ‖runLayered G (Steane.onRegister place (withPacket ψ a)) y‖^2 else 0) =
              acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape start after pre
                (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  obtain ⟨wires,gates,hCompile⟩ := protocolNativeProtectedPostBell_placedCircuit hFront hSuffix hV
  refine ⟨wires,gates,?_⟩
  intro lam C base x plans p K N sourceBits cap later start after side tape P D hD width budget A seed coins label bell
    req data Q hSeed hTape hP hDSize hAfter hCap hInput
  obtain ⟨m,G,answer,place,hm,hSize,hValid,hRun⟩ :=
    hCompile lam C base P D hD width budget A seed coins label bell hSeed hTape hP hDSize hAfter hCap hInput
  refine ⟨m,G,answer,place,hm,hSize,hValid,?_⟩
  intro a actualTape history msg report ψ log pre hReal hBell hPass hWidth
  let _ : NeZero p.side := side
  have hFlags := Bool.and_eq_true_iff.mp hPass
  have hLen : pre.length = start := by
    have h := hReal.1
    change history.length = 2*N at h
    simp only [pre,List.length_append,List.length_singleton,h,start]
  have hRaw : (instantiate a bell).length ≤ cap := by
    rw [hBell]
    exact List.length_take_le _ _
  have hLog := hReal.appendBell_log msg report
  have hTag : ∀ inst : NeZero p.side, @rspTagReplyAccepted p.side inst log (instantiate a bell) = true := by
    intro inst
    rw [hBell]
    exact hFlags.2
  have hAccept := (hReal.accepted_appendBell msg report).trans hPass
  apply hRun a actualTape pre ψ hFlags.1 hRaw hTag hLen hReal.2.1
  · exact congrArg RSPAttemptLog.retainedLabels hLog
  · intro inst
    exact hAccept
  · exact hWidth

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceTerminalReplay


set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 9700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate IndependentEnsembleHybrid TriorthogonalCCZ
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The Bell template consumes the original protected reply ports in
order and clips the result at the verifier's original message cap. -/
theorem nativeSourceBellRawTemplate_read {r tape : ℕ} (dst : Fin r ↪ Fin tape)
    (cap : ℕ) (a : Qubits tape) (u : Qubits r) (h : a ∘ dst = u) :
    instantiate a (nativeSourceBellRawTemplate dst cap) = (List.ofFn u).take cap := by
  unfold nativeSourceBellRawTemplate instantiate
  rw [List.map_take,List.map_ofFn]
  exact congrArg (fun z => (List.ofFn z).take cap) h

/-- The combined terminal writes the original Bell reply and evaluates
the genuine grouped accepted-string test. The public setup and Bell
question can both be fixed independently of the ciphertext. -/
theorem protocolNativeSourceTerminal_groupedReplay
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (lam : ℕ) (C : TargetCircuit) (base : Str) (P : Prover) (D : QDistinguisher) (width : ℕ)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hWidth : ∀ (tape : Str) (tr : Transcript), tr.length = V.rounds (commonInput lam C) → ∀ s,
      V.output (V.view (commonInput lam C) tape tr) = some s → s.length = width)
    {size tape m : ℕ} (sourceSlot : Fin size ↪ Fin tape) (label : ℕ → Fin 9 → Fin size)
    (B : Layered (P.n+tape)) (ok : Fin tape) (place : Fin (P.n+tape) ↪ Fin m) (W : Layered m) (answer : Fin m) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let later := base.drop sourceBits
    let stop := 2*N
    let start := stop+1
    let after := V.rounds x-start
    let s := markedOriginalStep P stop
    let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
    ∀ (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits)
      (record : Qubits size) (actualTape : Str) (history : Transcript),
      let request := rspIndexedRequest p.calibration p.defect p.modes coins
      let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
      let msg := (rspFixedBellRequest p.calibration K p.defect p.side N coins).take cap
      let seed := Steane.replaceBits sourceSlot (fun _ => false) record
      let check (raw : Str) := rspAttemptChecks p.calibration p.defect K log &&
        @rspTagReplyAccepted p.side side log (raw.take cap)
      ProtocolSourceLogRealized S p cap later log (actualTape,history) →
      ∀ (write : Qubits s.outW.length → Qubits tape),
        Function.Injective write →
        (∀ raw, write raw ok = check (List.ofFn raw)) →
        (∀ ψ : QState P.n, runLayered B (withPacket ψ seed) =
          ∑ raw : Qubits s.outW.length, withPacket (response (some s) msg ψ raw) (write raw)) →
        (∀ raw, check (List.ofFn raw) = true → ∀ φ : QState P.n,
          (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write raw))) y‖^2 else 0) =
            acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape start after
              (history++[(msg,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) z).re)) →
        let entry := (nativeSourceTapeSlicePlacement P.n sourceSlot).trans
          (sourceTapeChartPlacement (coreWire P.n m) tape)
        let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n m) tape) B
        let ending := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
        let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
          (nativeSourceTerminalOrder P.n tape m).toEmbedding
        let checks : List (Fin (P.n+m+tape) × Bool) := [(packetWire (P.n+m) tape ok,true),(e answer,true)]
        let E := protocolGroupedSourceEffect S p V x P (fun word => nativeOutputWord width (some word))
          (fun o => D.accept (some (nativeOutputBits width o))) later log
        ∀ ψ : QState P.n,
          (∑ y : Qubits (P.n+m+tape), if checks.all (fun t => y t.1 == t.2) then
            ‖runLayered (bell++ending) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) = (quad E ψ).re := by
  intro x plans p K N sourceBits cap later stop start after s side coins record actualTape history request log msg seed check
    hReal write hWrite hVote hBell hPost entry bell ending e checks E ψ
  have hBoundary : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hPlans : protocolRosterPlansFromTape lam C (offset x).length actualTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length actualTape base hBoundary hReal.2.1
  have hMsg : (rspFixedBellRequest p.calibration K p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i actualTape)).take cap = msg := by
    exact congrArg (List.take cap) (hReal.fixedBellMessage.symm.trans
      (nativeSourceProtectedLog_fixedBell p.calibration p.defect p.side N p.modes coins _))
  let pActual := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length actualTape)
  have hSetup : pActual = p :=
    congrArg (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length) hPlans
  let Spec (q : RSPPublicSetup) : Prop :=
    let r := rspAttemptCount q.calibration q.modes.length q.defect
    let first := markedOriginalStep P (2*r)
    let sent := (rspFixedBellRequest q.calibration q.modes.length q.defect q.side r
      (fun i => rspAttemptCoinsAt S q.security q.depth q.bits i actualTape)).take cap
    ∀ side' : NeZero q.side,
      let decision (raw : Str) := rspAttemptChecks q.calibration q.defect q.modes.length log &&
        @rspTagReplyAccepted q.side side' log (raw.take cap)
      ProtocolSourceLogRealized S q cap later log (actualTape,history) →
      ∀ (write' : Qubits first.outW.length → Qubits tape),
        Function.Injective write' →
        (runLayered B (withPacket ψ seed) = ∑ raw : Qubits first.outW.length,
          withPacket (response (some first) sent ψ raw) (write' raw)) →
        (∀ raw, write' raw ok = decision (List.ofFn raw)) →
        (∀ raw, decision (List.ofFn raw) = true → ∀ φ : QState P.n,
          (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write' raw))) y‖^2 else 0) =
            acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape (2*r+1) (V.rounds x-(2*r+1))
              (history++[(sent,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) z).re)) →
        (∑ y : Qubits (P.n+m+tape), if checks.all (fun t => y t.1 == t.2) then
          ‖runLayered (bell++ending) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) =
          (quad (protocolGroupedSourceEffect S q V x P (fun z => nativeOutputWord width (some z))
            (fun o => D.accept (some (nativeOutputBits width o))) later log) ψ).re
  have hActual : Spec pActual := by
    unfold Spec
    dsimp only
    intro side'
    exact hSuffix.groupedEffect_nativeTerminal hFront hCap hPrior hNext D P lam C actualTape later history log
      width ψ hRounds (hWidth actualTape) sourceSlot record B ok place W answer
  have hFixed : Spec p := Eq.mp (congrArg Spec hSetup) hActual
  refine hFixed side hReal write hWrite ?_ hVote ?_
  · exact (hBell ψ).trans (congrArg (fun packet => ∑ raw : Qubits s.outW.length,
      withPacket (response (some s) packet ψ raw) (write raw)) hMsg.symm)
  · intro raw hAccept φ
    exact (hPost raw hAccept φ).trans (congrArg (fun packet =>
      acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape start after
        (history++[(packet,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) z).re)) hMsg.symm)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeBellPulledEffect


set_option autoImplicit false
set_option maxRecDepth 12900
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Split the actual grouped terminal effect into the literal Bell
response effects. The native Bell question and quantum pullbacks are
common to every private relabeling with the same retained locations and
computation labels. Each private tag assignment selects its accepted
raw replies. The unfiltered total pullback is a positive contraction. -/
theorem protocolNativeBellPulledEffect
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1)
    (lam : ℕ) (C : TargetCircuit) (base fullBell : Str)
    {I : Type*} (log : I → RSPAttemptLog) (w : I → Str × Transcript) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let stop := 2*N
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let s := P.steps[stop]?
    ∀ (side : NeZero p.side),
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) later (log i) (w i)) →
    (∀ i, rspAttemptChecks p.calibration p.defect K (log i) = true) →
    (∀ i j, (log i).computationLabels = (log j).computationLabels) →
    (∀ i, rspVerifierTagMessage p.side (log i) = fullBell) →
    stop+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∃ B : Outcome s → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect (∑ a, B a) ∧
      (∀ a, (B a).PosSemidef) ∧
      ∀ i, protocolGroupedSourceEffect S p V x P decode weight later (log i) =
        ∑ a, if @rspTagReplyAccepted p.side side (log i) ((reply s a).take (V.msgBound x)) then B a else 0 := by
  intro x p K N stop later s side hReal hScore hLabels hBell hClock hRounds
  let msg := fullBell.take (V.msgBound x)
  let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let pOf (seed : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length seed)
  have hSource : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hSetup (i : I) : pOf (w i).1 = p := by
    have he := protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length (w i).1 base hSource (hReal i).2.1
    unfold pOf p
    rw [he]
  let msgProof (p' : RSPPublicSetup) (i : I) :=
    let t := (w i).1
    let tr := (w i).2
    let N' := rspAttemptCount p'.calibration p'.modes.length p'.defect
    let seen := rspVerifierPrefixLog S p'.security p'.depth p'.bits p'.calibration p'.defect p'.modes
      (sourceFirstDecoder p'.evalCode) t (tr.map (fun row => row.2.take (V.msgBound x)))
    tr.length = 2*N' → rspAttemptChecks p'.calibration p'.defect p'.modes.length seen = true →
    (V.next (V.view x t tr)).take (V.msgBound x) =
      (rspFixedBellRequest p'.calibration p'.modes.length p'.defect p'.side N'
        (fun j => rspAttemptCoinsAt S p'.security p'.depth p'.bits j t)).take (V.msgBound x)
  have hMessage (i : I) : (V.next (V.view x (w i).1 (w i).2)).take (V.msgBound x) = msg := by
    have hf : msgProof (pOf (w i).1) i := protocolOriginalBell_eq_fixed hFront hCap hNext lam C (w i).1 (w i).2
    rw [hSetup i] at hf
    have hs := (congrArg (rspAttemptChecks p.calibration p.defect K) (hReal i).2.2).trans (hScore i)
    refine (hf (hReal i).1 hs).trans ?_
    exact congrArg (List.take (V.msgBound x)) ((ProtocolSourceLogRealized.fixedBellMessage (hReal i)).symm.trans (hBell i))
  let E (i : I) (a : Outcome s) := nativeAcceptedWeightedEffect P
    (fun tr => (V.next (V.view x (w i).1 tr)).take (V.msgBound x))
    (fun tr => (V.output (V.view x (w i).1 tr)).bind decode)
    (stop+1) (V.rounds x-(stop+1)) ((w i).2++[(msg,reply s a)]) weight
  let valid (i : I) (a : Outcome s) := @rspTagReplyAccepted p.side side (log i) ((reply s a).take (V.msgBound x))
  have hEach (a : Outcome s) : ∃ M : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect M ∧ ∀ i, E i a = if valid i a then M else 0 :=
    protocolNativeBellCommonEffect hFront hProj hPrior hCap P decode weight hWeight lam C base
      (msg,reply s a) log w side hReal hScore hLabels hClock hRounds
  let M a := Classical.choose (hEach a)
  have hM (a : Outcome s) : IndependentEnsembleHybrid.IsEffect (M a) := (Classical.choose_spec (hEach a)).1
  let B (a : Outcome s) := (responseKraus s msg a)ᴴ * M a * responseKraus s msg a
  refine ⟨B,responseKraus_weightedContinuation_isEffect s msg M hM,fun a => (hM a).1.conjTranspose_mul_mul_same _,?_⟩
  intro i
  have hLength : V.rounds x-stop = (V.rounds x-(stop+1))+1 := by omega
  rw [hSuffix.groupedEffect_eq_literal P decode weight lam C p later (log i) (w i).1 (w i).2 (hSetup i).symm (hReal i)]
  change nativeAcceptedWeightedEffect P _ _ stop (V.rounds x-stop) (w i).2 weight = _
  rw [hLength,nativeAcceptedWeightedEffect_succ_response,hMessage i]
  apply Finset.sum_congr rfl
  intro a _
  have h : E i a = if valid i a then M a else 0 := (Classical.choose_spec (hEach a)).2 i
  change (responseKraus s msg a)ᴴ * E i a * responseKraus s msg a = if valid i a then B a else 0
  rw [h]
  cases valid i a <;> simp only [Bool.false_eq_true,if_false,if_true,Matrix.mul_zero,Matrix.zero_mul,B]

/-- The complete native Bell pullback for the checked pristine axes
and reported bits of one source history. -/
theorem protocolNativeBellPulledEffect_checkedTags
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str)
    (log : RSPAttemptLog) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let stop := 2*N
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let s := P.steps[stop]?
    ∀ [_side : NeZero p.side] (marks : Finset (RSPTagVertex p.side)),
    let A := Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel
    let tagged (a : A) := log.withCheckedTags p.side marks a
    (∀ a, ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later (tagged a) w) →
    rspAttemptChecks p.calibration p.defect K log = true →
    stop+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∃ B : Outcome s → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect (∑ a, B a) ∧
      (∀ a, (B a).PosSemidef) ∧
      ∀ r, protocolGroupedSourceEffect S p V x P decode weight later (tagged r) =
        ∑ a, if rspTagReplyAccepted p.side (tagged r) ((reply s a).take (V.msgBound x)) then B a else 0 := by
  intro x p K N stop later s side marks A tagged hReal hScore hClock hRounds
  choose w hw using hReal
  have hs (a : A) : rspAttemptChecks p.calibration p.defect K (tagged a) = true :=
    (log.withCheckedTags_score p.side marks a p.calibration p.defect K).trans hScore
  have hl (a b : A) : (tagged a).computationLabels = (tagged b).computationLabels :=
    (log.withCheckedTags_computation p.side marks a).trans (log.withCheckedTags_computation p.side marks b).symm
  have hb (a : A) : rspVerifierTagMessage p.side (tagged a) = rspVerifierTagMessage p.side log :=
    log.withCheckedTags_question p.side marks a
  exact protocolNativeBellPulledEffect hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base
    (rspVerifierTagMessage p.side log) tagged w side hw hs hl hb hClock hRounds

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceTerminalCircuit


set_option autoImplicit false
set_option maxHeartbeats 4100000
set_option maxRecDepth 11200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate IndependentEnsembleHybrid
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- One native terminal circuit handles every realized protected record
at the fixed source setup, with a polynomial bound in the physical
inputs and the original encoded continuation advice. -/
theorem protocolNativeSourceTerminal_placedCircuit
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPost : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true) (hV : V.IsPPT)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr)) :
    ∃ wires gates : Polynomial ℕ, ∀ (lam : ℕ) (C : TargetCircuit) (base : Str) (P : Prover)
      (D : QDistinguisher) (_hD : D.inW.Nodup) (width budget : ℕ) {size : ℕ} (label : ℕ → Fin 9 → Fin size),
      let x := commonInput lam C
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
      let K := p.modes.length
      let N := rspAttemptCount p.calibration K p.defect
      let cap := V.msgBound x
      let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
      let stop := 2*N
      let after := V.rounds x-(stop+1)
      let Q := boundedRelativeProver P (stop+1) after
      let step := markedOriginalStep P stop
      let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
      ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
        (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits),
        let request := rspIndexedRequest p.calibration p.defect p.modes coins
        let raw := nativeSourceBellRawTemplate (packetWire size step.outW.length) cap
        let w := @nativeSourceLoggedBellGuardTemplate _ p.calibration p.defect K p.side N side request
          (fun i j => coreWire size step.outW.length (label i j)) raw
        w.length ≤ budget → size+step.outW.length ≤ budget →
        P.n+numInstr step.circ+step.outW.length ≤ budget →
        Q.size ≤ budget → D.size ≤ budget → after ≤ budget → cap ≤ budget →
        nativeSourceSuffixInputLength A seed x later K N request Q step.outW.length ≤ budget →
        rspChoosePreparation p.calibration K p.defect seed = true →
        front.rounds x ≤ V.rounds x →
        (∀ (tape : Str) (tr : Transcript), tr.length = V.rounds x → ∀ z,
          V.output (V.view x tape tr) = some z → z.length = width) →
        ∃ u, ∃ circuit : Layered u, ∃ entry : Fin (P.n+size) ↪ Fin u, ∃ checks : List (Fin u × Bool),
          u ≤ wires.eval budget ∧ numInstr circuit ≤ gates.eval budget ∧ checks.length = 2 ∧
          (∀ l ∈ circuit, LayerOk l) ∧
          ∀ record : Qubits size, let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
            (∃ witness, ProtocolSourceLogRealized S p cap later log witness) →
            ∀ ψ : QState P.n,
              let E := protocolGroupedSourceEffect S p V x P (fun z => nativeOutputWord width (some z))
                (fun o => D.accept (some (nativeOutputBits width o))) later log
              (∑ y : Qubits u, if checks.all (fun t => y t.1 == t.2) then
                ‖runLayered circuit (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) = (quad E ψ).re := by
  obtain ⟨BW,BG,hBellCompile⟩ := nativeSourceCanonicalBell_placedCircuit
  obtain ⟨SW,SG,hSuffixCompile⟩ := protocolNativeProtectedPostBell_realizedCircuit hFront hPost hV
  let X : Polynomial ℕ := Polynomial.X
  let combined := X+BW
  refine ⟨X+SW.comp combined+BW,BG+BW+SG.comp combined,?_⟩
  intro lam C base P D hD width budget size label x plans p K N cap later stop after Q step side A seed coins
    request raw w hW hSize hFirst hQ hDSize hAfter hCapSize hInput hSeed hRounds hWidth
  let _ : NeZero p.side := side
  let msg := (rspFixedBellRequest p.calibration K p.defect p.side N coins).take cap
  obtain ⟨tape,B,sourceSlot,dst,ok,hTape,hBG,hBValid,hReplay⟩ := hBellCompile p.calibration p.defect K p.side N cap
    request label step msg budget hW hSize hFirst
  let ports := fun i j => sourceSlot (label i j)
  let bellRaw := nativeSourceBellRawTemplate dst cap
  let budget' := combined.eval budget
  have hBudget : budget' = budget+BW.eval budget := by simp only [budget',combined,X,Polynomial.eval_add,Polynomial.eval_X]
  have hBase : budget ≤ budget' := by rw [hBudget]; omega
  have hTape' : tape ≤ budget' := by rw [hBudget]; omega
  have hStage := (nativeSourceSuffixInputLength_eq A seed x later K N request Q ports dst).le.trans (hInput.trans hBase)
  obtain ⟨m,W,answer,place,hM,hG,hValid,hRun⟩ :=
    hSuffixCompile lam C base P D hD width budget' A seed coins ports bellRaw hSeed hTape'
      (hQ.trans hBase) (hDSize.trans hBase) (hAfter.trans hBase) (hCapSize.trans hBase) hStage
  let entry := (nativeSourceTapeSlicePlacement P.n sourceSlot).trans (sourceTapeChartPlacement (coreWire P.n m) tape)
  let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n m) tape) B
  let ending := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
  let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
    (nativeSourceTerminalOrder P.n tape m).toEmbedding
  let checks : List (Fin (P.n+m+tape) × Bool) := [(packetWire (P.n+m) tape ok,true),(e answer,true)]
  refine ⟨P.n+m+tape,bell++ending,entry,checks,?_,?_,rfl,?_,?_⟩
  · simp only [X,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_comp]
    have hN : P.n ≤ budget := by omega
    exact Nat.add_le_add (Nat.add_le_add hN hM) hTape
  · have hAppend (U Z : Layered (P.n+m+tape)) : numInstr (U++Z) = numInstr U+numInstr Z := by simp [numInstr]
    have hEnd := nativeSourceOrderedCopiedTerminal_size (Function.Embedding.refl (Fin P.n)) place W
    rw [hAppend]
    dsimp only [bell]
    rw [NativeRoutedLookup.embedCircuit_numInstr]
    simp only [Polynomial.eval_add,Polynomial.eval_comp]
    change numInstr B+numInstr ending ≤ BG.eval budget+BW.eval budget+SG.eval budget'
    change numInstr ending ≤ tape+numInstr W at hEnd
    omega
  · intro l hl
    rcases List.mem_append.mp hl with h | h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ hBValid l h
    · exact nativeSourceOrderedCopiedTerminal_valid _ _ _ hValid l h
  · intro record log hWitness ψ E
    obtain ⟨⟨actualTape,history⟩,hReal⟩ := hWitness
    obtain ⟨write,hInjective,hRecord,hBell⟩ := hReplay record
    have hPost (u : Qubits step.outW.length)
        (hPass : (rspAttemptChecks p.calibration p.defect K log &&
          rspTagReplyAccepted p.side log ((List.ofFn u).take cap)) = true) (φ : QState P.n) :
        (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write u))) y‖^2 else 0) =
          acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x actualTape (stop+1) after
            (history++[(msg,List.ofFn u)]) (Matrix.vecMulVec φ (star φ)) z).re) := by
      have hPorts : (fun i j => write u (ports i j)) = fun i j => record (label i j) := by
        funext i j
        exact congrFun (hRecord u).2.1 (label i j)
      have h := hRun (write u) actualTape history msg (List.ofFn u) φ
      dsimp only at h
      rw [hPorts] at h
      have hReport := nativeSourceBellRawTemplate_read dst cap (write u) u (hRecord u).1
      apply h hReal hReport hPass
      intro tail hTail z hz
      apply hWidth actualTape _ _ z hz
      have hLen : history.length = stop := hReal.1
      have hFrontRounds := (hFront lam C base).2.2.2.2.2.2.1
      change front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hFrontRounds
      have hContains : stop+1 ≤ V.rounds x := by omega
      change tail.length = after at hTail
      simp only [List.length_append,List.length_singleton,hLen,hTail]
      exact Nat.add_sub_cancel' hContains
    exact protocolNativeSourceTerminal_groupedReplay hFront hSuffix hCap hPrior hNext lam C base P D width hRounds
      hWidth sourceSlot label B ok place W answer coins record actualTape history hReal write hInjective
      (fun u => (hRecord u).2.2) hBell hPost ψ

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeRawBellEffect


set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4500000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- For one complete original low-order raw source history, all checked
tag assignments use the same Bell instrument. Each keeps that history's
actual source score and is scored by its own original tag predicate. -/
theorem protocolNativeRawBellEffect
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let stop := 2*N
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let s := P.steps[stop]?
    ∀ [_side : NeZero p.side] (_A : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (history : List NativeSourcePublicRecord) (rows : List (NativeSourceOpenedRow S p.security p.depth))
      (marks : Finset (RSPTagVertex p.side)),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    let log := nativeSourceGroupedLog K request history
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    rspAttemptChecks p.calibration p.defect K log = true →
    stop+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∃ B : Outcome s → Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect (∑ a, B a) ∧
      (∀ a, (B a).PosSemidef) ∧
      ∀ r, protocolGroupedSourceEffect S p V x P decode weight later (log.withCheckedTags p.side marks r) =
        ∑ a, if rspTagReplyAccepted p.side (log.withCheckedTags p.side marks r) ((reply s a).take cap) then B a else 0 := by
  intro x p K N stop cap later s side A packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows marks
    request log hClock hRows hValid hScore hStop hRounds
  have hCode : p.evalCode = sourceCircuit.code := by
    unfold p protocolPreparationFrontSetup
    exact congrArg COCircuit.code (hFront lam C base).1
  have hReal (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel) :
      ∃ w, ProtocolSourceLogRealized S p cap later (log.withCheckedTags p.side marks tags) w :=
    nativeSourceRawLog_checkedTags_realized p cap A hCode hPackets hFit hNine later history rows marks
      tags setupCoins cipher hClock hRows hValid
  exact protocolNativeBellPulledEffect_checkedTags hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base
    log marks hReal hScore hStop hRounds

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceChallengeTerminal


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate IndependentEnsembleHybrid
open scoped Classical Matrix
attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The fixed-advice challenge keeps the physical terminal and its
protected ports when the selected ciphertext is supplied externally.
Its readout is the original grouped verifier effect on every supported
record, including those formed by a reconstructed phase. -/
theorem protocolNativeSourceChallengeTerminal_read
    {S : QFHEScheme} (p : RSPPublicSetup) (V : ClassicalVerifier) (x : Str)
    (P : Prover) (D : QDistinguisher) (width : ℕ) (later : Str)
    (A : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound x)) (hCode : p.evalCode = sourceCircuit.code)
    {packetSize data gates reports : ℕ} (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hCap : reports ≤ V.msgBound x) (hNine : 9 ≤ V.msgBound x)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) {tape u : ℕ}
    (label : ℕ → Fin 9 → Fin tape) (terminal : Layered u) (entry : Fin (P.n+tape) ↪ Fin u)
    (checks : List (Fin u × Bool)) :
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let output (log : RSPAttemptLog) := protocolGroupedSourceEffect S p V x P (fun z => nativeOutputWord width (some z))
      (fun o => D.accept (some (nativeOutputBits width o))) later log
    let E (records : List (Qubits 9)) := output
      (nativeSourceProtectedLog K records.length request (fun i => records.getD i (fun _ => false)))
    let value (record : Qubits tape) (ψ : QState P.n) :=
      ∑ y : Qubits u, if checks.all (fun t => y t.1 == t.2) then
        ‖runLayered terminal (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0
    (∀ record : Qubits tape, let log := nativeSourceProtectedLog K N request (fun i j => record (label i j))
      (∃ witness, ProtocolSourceLogRealized S p (V.msgBound x) later log witness) →
      ∀ ψ : QState P.n, value record ψ = (quad (output log) ψ).re) →
    ∀ (live : ℕ → ℕ) (size : Fin N → ℕ)
      (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
      (slot : ∀ i : Fin N, Fin (size i) ↪ Fin tape),
      (∀ i : Fin N, ∀ j, label i.val j = slot i ((T i).ports j)) →
      (∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
        ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
          ∀ a b, (T i).label ((T i).call.record (e (a,b))) 0 =
            trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
              (coins i.val) (List.ofFn a)) (List.ofFn b)) →
      ∀ record : Qubits tape,
        (∀ i, ∃ row : (T i).call.Report, record ∘ slot i = (T i).call.record row) →
        ∀ ψ : QState P.n, value record ψ =
          (quad (E (nativeSourceTapeHistoryPrefix slot (fun i => (T i).label) N record)) ψ).re := by
  intro K N request output E value hRun live size T slot hPorts hTests record hRecord ψ
  have hReal := nativeSourceTerminalPlacedLog_realized p (V.msgBound x) A hCode hPackets hCap hNine
    coins later record live size T slot label hPorts hRecord hTests
  refine (hRun record hReal ψ).trans ?_
  apply congrArg (fun log => (quad (output log) ψ).re)
  exact (nativeSourceTapeHistoryPrefix_placedLog K request slot (fun i => (T i).ports) label hPorts record).symm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeRawMinorityBound


set_option autoImplicit false
set_option maxRecDepth 11300
set_option maxHeartbeats 4900000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The paper's relative Bell bound applied to one original raw source
background with the actual grouped acceptance effect. The two sides
retain their full physical source density before the Bell round. -/
theorem protocolNativeRawMinorityBound
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_A : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (setup : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (history : List NativeSourcePublicRecord) (rows : List (NativeSourceOpenedRow S p.security p.depth)),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setup cipher)
    let log := nativeSourceGroupedLog K request history
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    rspAttemptChecks p.calibration p.defect K log = true →
    2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (I : Fin (p.side*p.side) → Type) [∀ i, Fintype (I i)]
      (H : NativeSourceOrientationHistory S p.security p.depth P.n p.side I),
    H.log = log →
    ∀ (marks : Finset (RSPTagVertex p.side)) (t : ℝ)
      (right : ∀ i : Fin (p.side*p.side), I i →
        Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
      (trailing : Matrix (Qubits (nativeSourceWidth P.n (p.side*p.side))) (Qubits (nativeSourceWidth P.n (p.side*p.side))) ℂ),
    let A := Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel
    let H₂ : NativeSourceOrientationHistory S p.security p.depth P.n p.side I := {H with defect := right}
    let E (a : A) := protocolGroupedSourceEffect S p V x P decode weight later (H.log.withCheckedTags p.side marks a)
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    |H.groupedMinorityMass marks t right trailing E| ≤
      loss * Real.sqrt (∑ a : A, (H.coreDensity marks a trailing).trace.re) *
        Real.sqrt (∑ a : A, (H₂.coreDensity marks a trailing).trace.re) := by
  intro x p K N cap later side A₀ packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows
    request log hClock hRecords hValid hScore hStop hRounds I inst H hLog marks t right trailing A H₂ E loss
  let s := P.steps[2*N]?
  let report (a : Outcome s) := (reply s a).take cap
  obtain ⟨B,hTotal,hB,hBell⟩ := protocolNativeRawBellEffect hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight
    lam C base A₀ packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows marks
    hClock hRecords hValid hScore hStop hRounds
  have hE (a : A) : E a = ∑ b : Outcome s,
      if rspTagReplyAccepted p.side (H.log.withCheckedTags p.side marks a) (report b) then B b else 0 := by
    unfold E
    rw [hLog]
    exact hBell a
  exact H.groupedMinorityMass_le marks t right trailing report B hB hTotal E hE

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeClosedMinorityGroup


set_option autoImplicit false
set_option maxRecDepth 13300
set_option maxHeartbeats 5600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- On a complete original raw background the many-minority signed
term is bounded by the geometric mean of the original two positive
source-only pass masses over the independent checked tags. A failing
source score makes all three payoffs zero on that background. -/
theorem protocolNativeClosedMinorityGroup
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (setupCoins : Fin N → RSPAttemptSetupCoins p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (history : List NativeSourcePublicRecord) (rows : List (NativeSourceOpenedRow S p.security p.depth)),
    let request := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins setupCoins cipher)
    let log := nativeSourceGroupedLog K request history
    rows.map NativeSourceOpenedRow.clock = List.range N → rows.map NativeSourceOpenedRow.record = history →
    (∀ row ∈ rows, row.valid (sourceFirstDecoder p.evalCode) request) →
    2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (I : Fin (p.side*p.side) → Type) [∀ i, Fintype (I i)]
      (H : NativeSourceOrientationHistory S p.security p.depth P.n p.side I),
    H.log = log →
    ∀ (marks : Finset (RSPTagVertex p.side)) (t : ℝ)
      (right : ∀ i : Fin (p.side*p.side), I i →
        Matrix (Qubits (nativeSourceWidth P.n (i.val+1))) (Qubits (nativeSourceWidth P.n i.val)) ℂ)
      (trailing : Matrix (Qubits (nativeSourceWidth P.n (p.side*p.side))) (Qubits (nativeSourceWidth P.n (p.side*p.side))) ℂ),
    let A := Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel
    let H₂ : NativeSourceOrientationHistory S p.security p.depth P.n p.side I := {H with defect := right}
    let E (a : A) := protocolGroupedSourceEffect S p V x P decode weight later (H.log.withCheckedTags p.side marks a)
    let pass (a : A) := if rspAttemptChecks p.calibration p.defect K (H.log.withCheckedTags p.side marks a)
      then (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) else 0
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    |H.groupedMinorityMass marks t right trailing E| ≤
      loss * Real.sqrt (∑ a : A, (pass a * H.coreDensity marks a trailing).trace.re) *
        Real.sqrt (∑ a : A, (pass a * H₂.coreDensity marks a trailing).trace.re) := by
  intro x p K N cap later side advice packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows
    request log hClock hRecords hValid hStop hRounds I inst H hLog marks t right trailing A H₂ E pass loss
  cases hScore : rspAttemptChecks p.calibration p.defect K log
  · have hRealizes (a : A) (w : Str × Transcript)
        (hw : ProtocolSourceLogRealized S p cap later (H.log.withCheckedTags p.side marks a) w) :
        p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
          (protocolRosterPlansFromTape lam C (offset x).length w.1) := by
      have hb : N*rspAttemptCoinWidth S p.security p.depth p.bits ≤ (offset x).length :=
        hFront.sourceCoins_le_preparationOffset lam C base
      have he := protocolRosterPlansFromTape_eq_of_drop lam C (N*rspAttemptCoinWidth S p.security p.depth p.bits)
        (offset x).length base w.1 hb hw.2.1.symm
      change protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
        (protocolRosterPlansFromTape lam C (offset x).length base) = _
      rw [he]
    have hFalse (a : A) : rspAttemptChecks p.calibration p.defect K (H.log.withCheckedTags p.side marks a) = false :=
      (RSPAttemptLog.withCheckedTags_score p.side marks H.log a p.calibration p.defect K).trans
        ((congrArg (rspAttemptChecks p.calibration p.defect K) hLog).trans hScore)
    have hZero (a : A) : E a = 0 :=
      protocolGroupedSourceEffect_of_sourceChecks_false hFront hCap P decode weight lam C p later
        (H.log.withCheckedTags p.side marks a) hRounds (hPrior lam C) (hRealizes a) (hFalse a)
    have hOff (a : A) : pass a = 0 := by
      simp only [pass,hFalse,Bool.false_eq_true,if_false]
    simp only [NativeSourceOrientationHistory.groupedMinorityMass,hZero,hOff,Matrix.zero_mul,Matrix.trace_zero,
      Complex.zero_re,Finset.sum_const_zero,mul_zero,abs_zero,Real.sqrt_zero,le_refl]
  · have hOn (a : A) : pass a = 1 := by
      have he := (RSPAttemptLog.withCheckedTags_score p.side marks H.log a p.calibration p.defect K).trans
        ((congrArg (rspAttemptChecks p.calibration p.defect K) hLog).trans hScore)
      simp only [pass,he,if_true]
    simp only [hOn,Matrix.one_mul]
    exact protocolNativeRawMinorityBound hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base
      advice packetSize data gates reports hPackets hFit hNine setupCoins cipher history rows hClock hRecords hValid hScore
      hStop hRounds I H hLog marks t right trailing

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeMinorityPathGroup


set_option autoImplicit false
set_option maxRecDepth 11600
set_option maxHeartbeats 4300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- A complete fixed low-source path supplies the actual protected
openings for the relative Bell estimate at the original clock. -/
theorem NativeSourceLowFixedPath.openedRows_atKeptWindows
    {P : Prover} {S : QFHEScheme} {κ L K N : ℕ} {pick : ℕ → Bool}
    {family : Fin (rspSourceKeepWindows pick K N).before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L (rspSourceKeepWindows pick K N) family)
    (hPrepares : sourceRequestPrepares p.request = pick) :
    ∃ rows : List (NativeSourceOpenedRow S κ L),
      rows.map NativeSourceOpenedRow.clock = List.range N ∧
      rows.map NativeSourceOpenedRow.record = p.trailing.1 ∧ (∀ row ∈ rows, row.valid p.decode p.request) := by
  let windows := rspSourceKeepWindows pick K N
  have hPrepared (i : Fin windows.before.length) : sourceRequestPrepares p.request (windows.before.get i).2 = true := by
    rw [hPrepares]
    have hAt : (windows.before.get i).2 ∈ rspKeptIndices pick K N := by
      rw [← (rspSourceKeepWindows_spec pick K N).1]
      exact List.mem_map.mpr ⟨windows.before.get i,List.get_mem _ _,rfl⟩
    exact (List.mem_filter.mp (List.mem_of_mem_take hAt)).2
  obtain ⟨rows,hClock,hRecord,hValid,_⟩ := p.openedRows hPrepared
  exact ⟨rows,hClock.trans (rspSourceKeepWindows_spec pick K N).2,hRecord,hValid⟩

variable {S : QFHEScheme} {κ L n r : ℕ} [NeZero r]
variable {I : Fin (r*r) → Type} [∀ i, Fintype (I i)]

private abbrev cvqcPrivate9_EndDensity (n r : ℕ) := Matrix (Qubits (nativeSourceWidth n (r*r))) (Qubits (nativeSourceWidth n (r*r))) ℂ

/-- Sum the admitted original small-minority paths before choosing a
terminal observable. Each row retains the orientation and checked labels. -/
noncomputable def NativeSourceLowFixedPath.smallOrientationFold
    {P : Prover} {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (t : ℝ) {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (f : (Fin (r*r) → Bool) → (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) →
      RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → B) : B :=
  let T := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hLen)
    p.trailing.2
  let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S κ L (nativeOriginalRetainedStep P windows false i.val)
  let X := p.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (r*r)) := (p.retained (Fin.cast hLen.symm i) true).marked
  let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
  let Xs (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L P.n r I := {X with copied := s}
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
  ∑ s ∈ Finset.univ.filter (fun s => (tagMinority marks ((Xs s).orientation marks) : ℝ) < t),
    W • ∑ a : A, f s a (X.log.withCheckedTags r marks a) ((Xs s).signedCoreDensity marks a right T)

/-- The original signed Bell payoff on a fixed raw background, split by
the recorded orientations outside the marked sites. Both terms sum the
same independent checked labels through the same terminal effect. -/
noncomputable def NativeSourceLowFixedPath.checkedOrientationPayoffs
    {P : Prover} {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (t : ℝ) (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) : ℝ × ℝ :=
  let T := cast (congrArg (fun k => Matrix (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hLen)
    p.trailing.2
  let X := p.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (r*r)) := (p.retained (Fin.cast hLen.symm i) true).marked
  let E (a : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) := effect (X.log.withCheckedTags r marks a)
  (X.groupedMinorityMass marks t right T E,
    p.smallOrientationFold hLen hKeep input hInput marks t (fun _ _ log ρ => (effect log * ρ).trace.re))

theorem NativeSourceLowFixedPath.smallOrientationFold_map
    {P : Prover} {windows : RSPKeepWindows} {family : Fin windows.before.length → Option SourceDefectFamily}
    (p : NativeSourceLowFixedPath P S κ L windows family)
    (hLen : windows.before.length = r*r) (hKeep : r*r ≤ (p.log (r*r)).retained.length)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input)
    (marks : Finset (RSPTagVertex r)) (t : ℝ) {B D : Type*}
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid D] [Module ℝ D]
    (f : (Fin (r*r) → Bool) → (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) →
      RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ → B) (g : B →ₗ[ℝ] D) :
    g (p.smallOrientationFold hLen hKeep input hInput marks t f) =
      p.smallOrientationFold hLen hKeep input hInput marks t (fun s a log ρ => g (f s a log ρ)) := by
  simp only [NativeSourceLowFixedPath.smallOrientationFold, map_sum, map_smul]

/-- A Bell split on a fixed raw background reads the exact source
densities from each resampled original path. The geometric-mean
comparison retains the two original score-weighted endpoints. -/
theorem NativeSourceOrientationHistory.groupedMinorityMass_readPaths
    (X : NativeSourceOrientationHistory S κ L n r I) (marks : Finset (RSPTagVertex r)) (t : ℝ)
    (right : ∀ i : Fin (r*r), I i → Matrix (Qubits (nativeSourceWidth n (i.val+1))) (Qubits (nativeSourceWidth n i.val)) ℂ)
    (trailing : cvqcPrivate9_EndDensity n r) (effect : RSPAttemptLog → Matrix (Qubits n) (Qubits n) ℂ)
    (C₀ d K : ℕ) :
    let A := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let E (a : A) := effect (X.log.withCheckedTags r marks a)
    let pass (a : A) := if rspAttemptChecks C₀ d K (X.log.withCheckedTags r marks a)
      then (1 : Matrix (Qubits n) (Qubits n) ℂ) else 0
    let X₂ : NativeSourceOrientationHistory S κ L n r I := {X with defect := right}
    let Xs (s : Fin (r*r) → Bool) : NativeSourceOrientationHistory S κ L n r I := {X with copied := s}
    let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
    let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
    let high := X.groupedMinorityMass marks t right trailing E
    let low := ∑ s ∈ Finset.univ.filter (fun s => (tagMinority marks ((Xs s).orientation marks) : ℝ) < t),
      W * ∑ a : A, (E a * (Xs s).signedCoreDensity marks a right trailing).trace.re
    |high| ≤ loss * Real.sqrt (∑ a : A, (pass a * X.coreDensity marks a trailing).trace.re) *
      Real.sqrt (∑ a : A, (pass a * X₂.coreDensity marks a trailing).trace.re) →
    ∀ (log : A → RSPAttemptLog) (leftDensity rightDensity signed : A → Matrix (Qubits n) (Qubits n) ℂ),
    (∀ a, log a = X.log.withCheckedTags r marks a) →
    (∀ a, leftDensity a = X.coreDensity marks a trailing) →
    (∀ a, rightDensity a = X₂.coreDensity marks a trailing) →
    (∀ a, signed a = ∑ s : Fin (r*r) → Bool, W • (Xs s).signedCoreDensity marks a right trailing) →
    let read (a : A) := if rspAttemptChecks C₀ d K (log a) then (1 : Matrix (Qubits n) (Qubits n) ℂ) else 0
    let l := ∑ a : A, (read a * leftDensity a).trace.re
    let r := ∑ a : A, (read a * rightDensity a).trace.re
    (∑ a : A, (effect (log a) * signed a).trace.re) = high+low ∧
      0 ≤ l ∧ 0 ≤ r ∧ |high| ≤ loss * Real.sqrt l * Real.sqrt r := by
  intro A E pass X₂ Xs W loss high low hBound log leftDensity rightDensity signed hLog hLeft hRight hSigned
    read leftMass rightMass
  have hPass (a : A) : read a = pass a :=
    congrArg (fun h => if rspAttemptChecks C₀ d K h then (1 : Matrix (Qubits n) (Qubits n) ℂ) else 0) (hLog a)
  have hPassPos (a : A) : (pass a).PosSemidef := by
    unfold pass
    split
    · exact Matrix.PosSemidef.one
    · exact Matrix.PosSemidef.zero
  have hL : leftMass = ∑ a : A, (pass a * X.coreDensity marks a trailing).trace.re :=
    Finset.sum_congr rfl fun a _ => by rw [hPass,hLeft]
  have hR : rightMass = ∑ a : A, (pass a * X₂.coreDensity marks a trailing).trace.re :=
    Finset.sum_congr rfl fun a _ => by rw [hPass,hRight]
  have hSplit := X.groupedMinorityMass_partition marks t right trailing E signed hSigned
  have hEffect : (∑ a : A, (effect (log a) * signed a).trace.re) =
      ∑ a : A, (E a * signed a).trace.re :=
    Finset.sum_congr rfl fun a _ => congrArg (fun h => (effect h * signed a).trace.re) (hLog a)
  refine ⟨hEffect.trans hSplit, ?_, ?_, ?_⟩
  · rw [hL]
    exact Finset.sum_nonneg fun a _ => X.coreDensity_effect_nonneg marks a trailing (pass a) (hPassPos a)
  · rw [hR]
    exact Finset.sum_nonneg fun a _ => X₂.coreDensity_effect_nonneg marks a trailing (pass a) (hPassPos a)
  · rwa [hL,hR]

end QSampVerif.HNTest.NativeLabel

end


