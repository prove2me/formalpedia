-- Prove2me | Definitions.hex_d0.hex_39.Def_CVQC_ProtocolProtectedPostBell
-- name    : CVQC_ProtocolProtectedPostBell
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T02:55:25.255729+00:00
-- url     : https://prove2.me/theorems/d039195f-c04f-5d3e-91cc-295403726bff
-- title:
--   Protected post-Bell transcript and circuit
-- statement:
--   These lemmas relate a protected source log to the original verifier's transcript and identify the original post-Bell computation with a polynomially sized placed native circuit acting on the recorded labels and the Bell reply.
--
--   Formal sources
--
--   - [Lem_QSampVerif_ProtocolNativeProtectedPostBell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeProtectedPostBell.lean)
--   - [Lem_QSampVerif_ProtocolNativeProtectedPostBellCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeProtectedPostBellCircuit.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeProtectedPostBell.lean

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

import Definitions.hex_91.hex_3f.Def_CVQC_StatePreparation_0332ab8b40


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeProtectedPostBell


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeMeasurement TriorthogonalCCZ
attribute [local irreducible] protocolScale protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The protected log of a phase context is realized in the original
verifier's transcript format, with the same actual verdicts and
chronological keep positions even after reconstructing labels. -/
theorem protocolNativeProtectedSourceLog_realized {S : QFHEScheme} (p : RSPPublicSetup) (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str)
    (label : ℕ → Qubits 9) (later : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let clipped (i : ℕ) := ((raw i).1.take cap,(raw i).2.take cap)
    let log := nativeSourceProtectedLog p.modes.length N request label
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped i) →
    ∃ w, ProtocolSourceLogRealized S p cap later log w := by
  intro N request clipped log hTests
  have hLog : log = rspRestoredLabels
      (rspIndexedLog (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins clipped N) label :=
    nativeSourceProtectedLog_eq_indexed_replace p.calibration p.defect N p.modes (sourceFirstDecoder p.evalCode)
      coins clipped label hTests
  rw [hLog]
  exact protocolReconstructedSourceLog_realized p cap A hCode coins clipped label later
    (fun i _ => ⟨List.length_take_le _ _,List.length_take_le _ _⟩)

/-- After the actual source score and Bell predicates pass, the
protected retained history determines the original continuation.
The same synthetic replay works for all reconstructed source labels
with the fixed original setup and later coins. -/
theorem protocolNativeProtectedPostBell_view_eq {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hSuffix : ProtocolPostBellSuffixCallbacksWith S b V suffix offset family true)
    (lam : ℕ) (C : TargetCircuit) (base : Str) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length base
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let cap := V.msgBound x
    let later := base.drop sourceBits
    let after := V.rounds x-(2*N+1)
    ∀ (A : RSPPreparedSourceAdvice S p.security p.depth cap) (seed : Qubits p.bits)
      (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (label : ℕ → Qubits 9)
      (bell actualTape : Str) (actual : Transcript),
      let log := nativeSourceProtectedLog p.modes.length N (rspIndexedRequest p.calibration p.defect p.modes coins) label
      let decode := sourceFirstDecoder p.evalCode
      let actualRaw := actual.map (fun row => row.2.take cap)
      let actualLog := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode actualTape actualRaw
      rspChoosePreparation p.calibration p.modes.length p.defect seed = true →
      rspAttemptChecks p.calibration p.defect p.modes.length log = true →
      bell.length ≤ cap →
      (∀ _ : NeZero p.side, rspTagReplyAccepted p.side log bell = true) →
      actual.length = 2*N+1 → actualTape.drop sourceBits = later → actualLog.retainedLabels = log.retainedLabels →
      (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
        decode actualTape actualRaw = true) →
      let rows := (log.retained.reverse.map fun row => A.attemptRow seed row.axes row.label)++A.attemptPadding seed (N-p.modes.length)
      let view (tail : Transcript) := rspSyntheticView x later rows bell
        (tup ((replayTail true tail).flatMap (fun row => [row.1.take cap,row.2.take cap])))
      (∀ tail : Transcript, tail.length = after → V.output (V.view x actualTape (actual++tail)) = V.output (view tail)) ∧
      (∀ tail : Transcript, tail.length < after →
        (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x actualTape (actual++tail++extra))).isSome = true) →
        V.next (V.view x actualTape (actual++tail)) = V.next (view tail)) := by
  intro x plans p N sourceBits cap later after A seed coins label bell actualTape actual log decode actualRaw actualLog
    hSeed hChecks hLength hBell hActual hLater hActualLog hAccept rows view
  let tape := rows.flatMap Prod.fst++later
  let history := rspSyntheticPrefix rows bell
  let raw := history.map (fun row => row.2.take cap)
  let side : NeZero p.side := ⟨(hFront lam C base).2.2.2.1.2.2.2.1.ne'⟩
  let _ := side
  have hCode : p.evalCode = sourceCircuit.code := by
    unfold p protocolPreparationFrontSetup
    exact congrArg COCircuit.code (hFront lam C base).1
  have hBoundary : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hPlans : protocolRosterPlansFromTape lam C (offset x).length actualTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length actualTape base hBoundary hLater
  obtain ⟨hHistory,hTape,hRows,hLog,hBellRealized⟩ :=
    nativeSourceProtectedSyntheticPrefix p.calibration p.defect p.side p.modes coins label A seed later bell hSeed hLength hChecks
  have hLog' : (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode tape raw).retainedLabels =
      log.retainedLabels := by
    unfold decode
    rw [hCode]
    exact hLog
  have hAccept' (_ : NeZero p.side) : rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
      decode tape raw = true := by
    unfold decode
    rw [hCode]
    exact hBellRealized.trans (hBell side)
  have h := hSuffix lam C actualTape tape actual history
  dsimp only at h
  rw [show protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length actualTape = plans from hPlans] at h
  have hRun := h hActual hHistory (hLater.trans hTape.symm) (hActualLog.trans hLog'.symm)
    (fun side => ⟨hAccept side,hAccept' side⟩)
  have hView (tail : Transcript) : view tail = V.view x tape (history++replayTail true tail) :=
    rspSyntheticView_eq_view V x later rows bell (replayTail true tail) hRows hLength
  exact ⟨fun tail hLen => (hRun.1 tail hLen).trans (congrArg V.output (hView tail)).symm,
    fun tail hLen hLive => (hRun.2 tail hLen hLive).trans (congrArg V.next (hView tail)).symm⟩

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeProtectedPostBellCircuit


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeTapeTemplate NativeMeasurement
open Turing BoundedStackExecution E261Clock SyntheticSuffixData AdaptiveArena
open NativePacket (withPacket packetWire)
open scoped Matrix Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin
attribute [local irreducible] protocolScale protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- One polynomially sized native circuit finishes the original protocol
from the copied retained labels and genuine Bell reply. It is the same
circuit for every realized source history and every incoming live state. -/
theorem protocolNativeProtectedPostBell_placedCircuit {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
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
      ∀ {tape : ℕ} (P : Prover) (D : QDistinguisher) (hD : D.inW.Nodup) (width budget : ℕ)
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
          ∀ (a : Qubits tape) (actualTape : Str) (actual : Transcript) (ψ : QState P.n),
            let log := nativeSourceProtectedLog K N req (fun i j => a (label i j))
            let raw := actual.map (fun row => row.2.take cap)
            let decode := sourceFirstDecoder p.evalCode
            let logged := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes decode actualTape raw
            rspAttemptChecks p.calibration p.defect K log = true →
            (instantiate a bell).length ≤ cap →
            (∀ _ : NeZero p.side, rspTagReplyAccepted p.side log (instantiate a bell) = true) →
            actual.length = start → actualTape.drop sourceBits = later → logged.retainedLabels = log.retainedLabels →
            (∀ _ : NeZero p.side, rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes
              decode actualTape raw = true) →
            (∀ tail : Transcript, tail.length = after → ∀ s, V.output (V.view x actualTape (actual++tail)) = some s → s.length = width) →
            (∑ y : Qubits m, if y answer then ‖runLayered G (Steane.onRegister place (withPacket ψ a)) y‖^2 else 0) =
              acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape start after actual (Matrix.vecMulVec ψ (star ψ)) s).re) := by
  obtain ⟨send,clipped,finish,normalized,⟨M₀⟩,⟨MF₀⟩,hClip,hFinish,hCallbacks⟩ := nativeSourcePostBellData_callbacks V hV
  let M := FiniteStackAlphabet.normalize M₀
  let MF := FiniteStackAlphabet.normalize MF₀
  let _ : ∀ k, Fintype (M.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet M₀ k
  let _ : ∀ k, Fintype (MF.tm.Γ k) := fun k => FiniteStackAlphabet.normalizeAlphabet MF₀ k
  obtain ⟨wires,gates,hBudget⟩ := suffixBudget_polynomial M MF
  refine ⟨wires,gates,?_⟩
  intro lam C base x plans p K N sourceBits cap later start after tape P D hD width budget A seed coins label bell req data Q
    hSeed hTape hP hDSize hAfter hCap hInput
  let endTime := MF.time.eval (data.inputBudget Q after)
  let endCap := data.inputBudget Q after+endTime*pushMax MF.tm.m+D.inW.length+1
  let Ccap := data.stackCapacity Q M after
  let time := data.stackTime Q M after
  let block := Padded.width M.toTM2ComputableAux Ccap time+(Q.size+4+Padded.width MF.toTM2ComputableAux endCap endTime)
  let n := tapeWidth Q tape block
  let m := D.n+(Q.n+n)+1
  let answer := packetWire (D.n+(Q.n+n)) 1 0
  let place := protectedSuffixInputPlacement Q tape block D.n
  obtain ⟨G,hValid,hSize,hRun⟩ := data.compile_original_suffix_uniformTape M MF hClip hFinish D hD V P start after width
  obtain ⟨hm,hg⟩ := hBudget data Q D after budget (boundedRelativeProver_steps_le P start after)
    hTape hP hDSize hAfter hCap hInput
  refine ⟨m,G,answer,place,hm,hSize.trans hg,hValid,?_⟩
  intro a actualTape actual ψ log raw decode logged hChecks hBellLen hBell hLen hLater hLabels hPass hWidth
  have hView := protocolNativeProtectedPostBell_view_eq hFront hSuffix lam C base A seed coins (fun i j => a (label i j))
    (instantiate a bell) actualTape actual hSeed hChecks hBellLen hBell hLen hLater hLabels hPass
  have hOutput (tail : Transcript) (hTail : tail.length = after) := (hView.1 tail hTail).trans
    (hCallbacks A seed x later K N req label bell a tail).1.symm
  have hNext (tail : Transcript) (hTail : tail.length < after)
      (hLive : ∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x actualTape (actual++tail++extra))).isSome = true) :=
    (congrArg (List.take cap) (hView.2 tail hTail hLive)).trans
      (hCallbacks A seed x later K N req label bell a tail).2.symm
  have hExpect := hRun x actualTape a actual ψ hNext hOutput hWidth
  change (∑ y : Qubits m, if y answer then ‖runLayered G
    (withPacket (Steane.onRegister (packetWire D.n (Q.n+n)) (withPacket ψ (cleanTape Q block a)))
      (fun _ : Fin 1 => false)) y‖^2 else 0) = _ at hExpect
  rw [protectedSuffixInputPlacement_init Q block D.n a ψ] at hExpect
  exact hExpect

end QSampVerif.HNTest.NativeLabel

end


