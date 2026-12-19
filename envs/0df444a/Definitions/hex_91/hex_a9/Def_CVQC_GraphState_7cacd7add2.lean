-- Prove2me | Definitions.hex_91.hex_a9.Def_CVQC_GraphState_7cacd7add2
-- name    : CVQC_GraphState_7cacd7add2
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:11:11.322952+00:00
-- url     : https://prove2.me/theorems/91a9ba52-bf5a-546c-b66d-9242cd1f1b94
-- title:
--   Original graph witnesses, Fourier transport, and centered bounds
-- statement:
--   The original graph witness and Fourier calculations, literal acceptance observer, and the centered and high-tail bounds.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolNativeGraphSourceWitness](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSourceWitness.lean), [Lem_QSampVerif_ProtocolNativeGraphBellWitnessInvariant](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphBellWitnessInvariant.lean), [Lem_QSampVerif_ProtocolNativeGraphSeedWitnessFamily](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSeedWitnessFamily.lean), [Lem_QSampVerif_ProtocolNativeGraphLiteralFourier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphLiteralFourier.lean), [Lem_QSampVerif_ProtocolNativeGraphTicketRepresentative](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphTicketRepresentative.lean), [Lem_QSampVerif_ProtocolNativeGraphGuardedFourier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphGuardedFourier.lean), [Lem_QSampVerif_ProtocolNativeGraphBellSeedAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphBellSeedAverage.lean), [Lem_QSampVerif_ProtocolNativeGraphObserverContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphObserverContinuation.lean), [Lem_QSampVerif_ProtocolNativeGraphRecordedFourier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphRecordedFourier.lean), [Lem_QSampVerif_ProtocolNativeGraphBellRecordedMean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphBellRecordedMean.lean), [Lem_QSampVerif_ProtocolNativeGraphSeedObserverCoordinates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSeedObserverCoordinates.lean), [Lem_QSampVerif_ProtocolNativeGraphSourceSpectatorReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSourceSpectatorReference.lean), [Lem_QSampVerif_ProtocolNativeOriginalGraphObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalGraphObserver.lean), [Lem_QSampVerif_ProtocolNativeGraphBellObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphBellObserver.lean), [Lem_QSampVerif_ProtocolNativeGraphSourceFourierSpectator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSourceFourierSpectator.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCentered.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphSourceWitness.lean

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

import Definitions.hex_01.hex_8a.Def_CVQC_OriginalRankedGraphAcceptedBranches
import Definitions.hex_91.hex_b6.Def_CVQC_GraphState_62cbf6787a


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceWitness


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel MarkedSourcePrepass MBQCPadWord
open scoped Classical

noncomputable section

private abbrev cvqcPrivate1_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate1_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem cvqcPrivate1_sourceProtectedLog_sameGuards {K N r : ℕ} [NeZero r] (C₀ d : ℕ)
    (old fresh : ℕ → RSPAttemptRequest) (left right : ℕ → Qubits 9)
    (hKeep : sourceRequestPrepares fresh = sourceRequestPrepares old)
    (hTest : ∀ i, sourceRequestPrepares old i = false → right i 0 = left i 0)
    (hTag : ∀ i (j : Fin 8), sourceRequestAxes (fresh i) j.succ = sourceRequestAxes (old i) j.succ ∧
      right i j.succ = left i j.succ) :
    let L := nativeSourceProtectedLog K N old left
    let R := nativeSourceProtectedLog K N fresh right
    R.retained.length = L.retained.length ∧ rspAttemptChecks C₀ d K R = rspAttemptChecks C₀ d K L ∧
      rspVerifierTagMessage r R = rspVerifierTagMessage r L ∧ rspTagPrivateLabel r R = rspTagPrivateLabel r L := by
  intro L R
  let tests := (List.range N).filter (fun i => !sourceRequestPrepares old i)
  have hTests : (List.range N).filter (fun i => !sourceRequestPrepares fresh i) = tests := by
    rw [hKeep]
  have hVotes : tests.map (fun j => right j 0) = tests.map (fun j => left j 0) := by
    apply List.map_congr_left
    intro i hi
    have h := (List.mem_filter.mp hi).2
    exact hTest i (by cases hs : sourceRequestPrepares old i <;> simp_all)
  have hLen : R.retained.length = L.retained.length := by
    simp only [R,L,nativeSourceProtectedLog,List.length_reverse,List.length_map,hKeep]
  refine ⟨hLen,?_,?_,?_⟩
  · have hCount : R.tests = L.tests := congrArg List.length hTests
    have hWin : R.wins = L.wins := by
      change ((List.range N).filter (fun i => !sourceRequestPrepares fresh i) |>.map (fun j => right j 0)).count true = _
      rw [hTests,hVotes]
      rfl
    rw [rspAttemptChecks,rspAttemptChecks,hLen,hCount,hWin]
  · simp only [rspVerifierTagMessage,R,L,nativeSourceProtectedLog,List.reverse_reverse,List.map_map,Function.comp_def,hKeep]
  ·
    funext ⟨v,j⟩
    simp only [rspTagPrivateLabel,R,L,nativeSourceProtectedLog,List.reverse_reverse,List.getElem?_map,hKeep]
    cases hx : (rspKeptIndices (sourceRequestPrepares old) K N)[v.1.val*r+v.2.val]? with
    | none => rfl
    | some u => exact Prod.ext (hTag u j).1 (hTag u j).2

/-- Any prescribed original full graph seed has a realizing original
source tape and log, provided the original kept graph slots exist and
the test openings agree with the protected source labels. The same
scores and physical Bell replies are accepted after the replacement. -/
theorem originalRSPGraphSeed_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side] (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9)
    (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (seed : cvqcPrivate1_Seed plans) (after : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let choice := rspIndexedChoice p.calibration p.modes.length p.defect coins
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let capRaw (j : ℕ) := ((raw j).1.take cap,(raw j).2.take cap)
    let prior := (nativeSourceProtectedLog p.modes.length N request label).withCheckedTags p.side marks tags
    let mode (i : Fin (mbqcPlanVertices plans)) := decide (p.modes.getD i.val .computational = .computational)
    let later := originalRSPGraphSeedLater plans mode seed after
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    mbqcPlanVertices plans ≤ (rspKeptIndices choice p.modes.length N).length →
    p.side*p.side ≤ (rspKeptIndices choice p.modes.length N).length →
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins capRaw i) →
    ∃ log w, ProtocolSourceLogRealized S p cap later log w ∧
      w.1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after ∧
      originalRSPGraphSeed plans log w.1 bits = seed ∧
      log.retained.length = prior.retained.length ∧
      rspAttemptChecks p.calibration p.defect p.modes.length log = rspAttemptChecks p.calibration p.defect p.modes.length prior ∧
      rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side prior ∧
      ∀ reply, rspTagReplyAccepted p.side log reply = rspTagReplyAccepted p.side prior reply := by
  intro N choice request capRaw prior mode later bits hM hFull hTest
  let site := originalGraphRetainedAttemptEmbedding choice p.modes.length N (mbqcPlanVertices plans) hM
  let q := originalRSPGraphSeedTickets mode seed.1
  let coins' := originalGraphReticketCoins site q coins
  let label' := originalGraphReticketLabels site q label
  let request' := rspIndexedRequest p.calibration p.defect p.modes coins'
  let changed := nativeSourceProtectedLog p.modes.length N request' label'
  let previous := nativeSourceProtectedLog p.modes.length N request label
  let log := changed.withCheckedTags p.side marks tags
  let keep := rspKeptIndices choice p.modes.length N
  have hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins' = choice := rfl
  have hKeep0 : sourceRequestPrepares request = choice := nativeSourceIndexedRequest_prepares _ _ _ _
  have hKeep : sourceRequestPrepares request' = sourceRequestPrepares request :=
    (nativeSourceIndexedRequest_prepares _ _ _ _).trans (hPick.trans hKeep0.symm)
  have hAvoid (i : ℕ) (hi : sourceRequestPrepares request i = false) : ¬∃ j, site j = i := by
    rintro ⟨j,rfl⟩
    have hMem : site j ∈ keep := List.getElem_mem (j.isLt.trans_le hM)
    have ht : choice (site j) = true := (List.mem_filter.mp (List.mem_of_mem_take hMem)).2
    rw [hKeep0,ht] at hi
    contradiction
  have hLabelOff (i : ℕ) (hi : sourceRequestPrepares request i = false) : label' i 0 = label i 0 := by
    change Function.extend site (fun j => (q j).1.2) (fun j => label j 0) i = _
    exact Function.extend_apply' _ _ _ (hAvoid i hi)
  have hNewTest (i : ℕ) (hi : i < N) (ht : sourceRequestPrepares request' i = false) :
      label' i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins' capRaw i := by
    have ht₀ : sourceRequestPrepares request i = false := congrFun hKeep i ▸ ht
    have hCoin : coins' i = coins i := by
      unfold coins' originalGraphReticketCoins
      rw [Function.extend_apply' _ _ _ (hAvoid i ht₀)]
    have hReq : request' i = request i := by
      unfold request' request rspIndexedRequest
      rw [hPick,hCoin]
    unfold rspIndexedWin
    rw [show rspIndexedRequest p.calibration p.defect p.modes coins' i = request i from hReq,hCoin]
    exact (hLabelOff i ht₀).trans (hTest i hi ht₀)
  have hTag (i : ℕ) (j : Fin 8) : sourceRequestAxes (request' i) j.succ = sourceRequestAxes (request i) j.succ ∧
      label' i j.succ = label i j.succ := by
    refine ⟨?_,rfl⟩
    have hReq := originalGraphReticket_request p.calibration p.defect p.modes site q coins i
    change request' i = (match request i with
      | .test trial => .test trial
      | .prepare axes => .prepare (Fin.cons
        ((p.modes.getD (rspKeptIndices choice p.modes.length i).length .computational).axis
          (bitsEquivFin 2 (coins' i).equatorial)) (Fin.tail axes))) at hReq
    rw [hReq]
    cases h : request i <;> rfl
  obtain ⟨hLen,hScore,hBell,hPrivate⟩ := cvqcPrivate1_sourceProtectedLog_sameGuards (K := p.modes.length) (N := N) (r := p.side)
    p.calibration p.defect request request' label label' hKeep hLabelOff hTag
  have hFullPrev : p.side*p.side ≤ previous.retained.length := by
    simpa only [previous,nativeSourceProtectedLog,List.length_reverse,List.length_map,hKeep0] using hFull
  have hFullNow : p.side*p.side ≤ changed.retained.length := hLen.symm ▸ hFullPrev
  have hLen' : log.retained.length = prior.retained.length := by
    simpa only [log,prior,RSPAttemptLog.withCheckedTags,List.length_mapIdx,List.length_reverse] using hLen
  have hScore' : rspAttemptChecks p.calibration p.defect p.modes.length log =
      rspAttemptChecks p.calibration p.defect p.modes.length prior := by
    rw [show log = changed.withCheckedTags p.side marks tags from rfl,
      show prior = previous.withCheckedTags p.side marks tags from rfl,
      RSPAttemptLog.withCheckedTags_score,RSPAttemptLog.withCheckedTags_score]
    exact hScore
  have hBell' : rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side prior := by
    rw [show log = changed.withCheckedTags p.side marks tags from rfl,
      show prior = previous.withCheckedTags p.side marks tags from rfl,
      RSPAttemptLog.withCheckedTags_question,RSPAttemptLog.withCheckedTags_question]
    exact hBell
  have hTag' : rspTagPrivateLabel p.side log = rspTagPrivateLabel p.side prior := by
    funext i
    rw [show log = changed.withCheckedTags p.side marks tags from rfl,
      show prior = previous.withCheckedTags p.side marks tags from rfl,
      RSPAttemptLog.withCheckedTags_tag p.side marks changed tags hFullNow,
      RSPAttemptLog.withCheckedTags_tag p.side marks previous tags hFullPrev,congrFun hPrivate i]
  obtain ⟨w,hReal⟩ := nativeSourceProtectedCheckedTags_realized p cap A hCode coins' raw label' later marks tags hNewTest
  let pre := w.1.take bits
  have hTape : pre++later = w.1 := by
    change w.1.take bits++later = w.1
    rw [← hReal.2.1,List.take_append_drop]
  have hKeyOut : originalRSPGraphSeed plans log w.1 bits = seed := by
    by_cases hm : mbqcPlanVertices plans = 0
    · apply Prod.ext <;> funext j <;> exact False.elim (Nat.not_lt_zero j.val (j.isLt.trans_eq hm))
    · have hLater : bits ≤ w.1.length := by
        have hSource := hReal.2.1
        by_contra hShort
        have hZero : (w.1.drop bits).length = 0 := by simp only [List.length_drop]; omega
        have hLen : (w.1.drop bits).length = later.length := congrArg List.length hSource
        have hPad : 0 < later.length := by
          unfold later originalRSPGraphSeedLater
          simp only [List.length_append,List.length_ofFn]
          omega
        omega
      have hPre : pre.length = bits := by simp only [pre,List.length_take,Nat.min_eq_left hLater]
      have hLabels (j : Fin (mbqcPlanVertices plans)) :
          log.computationLabels.getD j.val (.computational false) = nativeSourceComputationTicketLabel (mode j) (q j) := by
        rw [show log = changed.withCheckedTags p.side marks tags from rfl,RSPAttemptLog.withCheckedTags_computation]
        exact originalGraphReticket_log_labels p.calibration p.defect p.modes coins label q hM j
      have hKey := originalRSPGraphSeed_inverse plans mode seed pre after log hLabels
      change originalRSPGraphSeed plans log (pre++later) pre.length = seed at hKey
      rw [hPre,hTape] at hKey
      exact hKey
  have hAfter : w.1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after := by
    rw [← List.drop_drop,hReal.2.1]
    exact originalRSPGraphSeedLater_drop plans mode seed after
  exact ⟨log,w,hReal,hAfter,hKeyOut,hLen',hScore',hBell',fun reply => by simp only [rspTagReplyAccepted,hTag']⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphBellWitnessInvariant


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 13700

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup
  protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev cvqcPrivate2_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem cvqcPrivate2_protocolNativeGraphSourceCrossReadout_congr {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (leftTape rightTape : Str) (start : ℕ) (left right : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (next : Transcript → Str) (seed : cvqcPrivate2_Seed plans)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    (∀ path : Path P start (e+t),
      let h := adaptiveResourceHistory P next start (e+t) path []
      protocolNativeTargetCutOutput front prior V P lam C leftTape (front.rounds (commonInput lam C)) (left++h) decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape (front.rounds (commonInput lam C)) (right++h) decode) →
    protocolNativeGraphSourceCrossReadout front prior V P lam C leftTape start left decode o plans next seed E ψ φ U aux K L =
    protocolNativeGraphSourceCrossReadout front prior V P lam C rightTape start right decode o plans next seed E ψ φ U aux K L := by
  intro e t hRead
  unfold protocolNativeGraphSourceCrossReadout
  dsimp only
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun c _ =>
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun d _ => ?_))))
  rw [hRead (appendPath P start e t a d)]

private theorem cvqcPrivate2_protocolNativeGraphSourceCrossReadout_eq_zero {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (start : ℕ) (history : Transcript) (decode : Str → Option O) (o : O)
    (plans : List MBQCCopyPlan) (next : Transcript → Str) (seed : cvqcPrivate2_Seed plans)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    (∀ path : Path P start (e+t),
      let h := adaptiveResourceHistory P next start (e+t) path []
      (front.output (front.view (commonInput lam C) tape (history++h))).isSome = false) →
    protocolNativeGraphSourceCrossReadout front prior V P lam C tape start history decode o plans next seed E ψ φ U aux K L = 0 := by
  intro e t hReject
  unfold protocolNativeGraphSourceCrossReadout
  dsimp only
  refine Finset.sum_eq_zero (fun i _ => Finset.sum_eq_zero (fun c _ =>
    Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun d _ => ?_))))
  exact protocolNativeTargetCutOutput_frontRejected front prior V P lam C tape _ decode _ o
    (hReject (appendPath P start e t a d))

/-- Two original source witnesses of the same graph seed have the same
complete Bell and graph readout on a shared pair of source operators and
spectator. The common clipped Bell message fixes the physical response;
the common joint score and Bell verdict also covers rejected paths. -/
theorem protocolNativeGraphSourceBellReadout_eq_of_realizedGraphSeed {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (o : O)
    (left right : Str × Transcript) (laterL laterR : Str) (logL logR : RSPAttemptLog)
    (plans : List MBQCCopyPlan) (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length left.1)
    (seed : cvqcPrivate2_Seed plans) (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let next (w : Str × Transcript) (log : RSPAttemptLog) :=
      retainedNext plans (rspMBQCKeyList log m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m) front x
    let score (log : RSPAttemptLog) := rspAttemptChecks p.calibration p.defect p.modes.length log
    let bellPass (log : RSPAttemptLog) (raw : Str) := rspTagReplyAccepted p.side log (raw.take cap)
    left.1.drop boundary = right.1.drop boundary →
    ProtocolSourceLogRealized S p cap laterL logL left → ProtocolSourceLogRealized S p cap laterR logR right →
    p.modes.length ≤ logL.retained.length → p.modes.length ≤ logR.retained.length →
    originalRSPGraphSeed plans logL left.1 bits = seed → originalRSPGraphSeed plans logR right.1 bits = seed →
    (rspVerifierTagMessage p.side logL).take cap = (rspVerifierTagMessage p.side logR).take cap →
    (∀ a : Outcome P.steps[stop]?, (score logL && bellPass logL (reply P.steps[stop]? a)) =
      (score logR && bellPass logR (reply P.steps[stop]? a))) →
    protocolNativeGraphSourceBellReadout front prior V P lam C left.1 stop p.side left.2 logL decode o plans
      (next left logL) (originalRSPGraphSeed plans logL left.1 bits) E ψ φ U aux K L =
    protocolNativeGraphSourceBellReadout front prior V P lam C right.1 stop p.side right.2 logR decode o plans
      (next right logR) (originalRSPGraphSeed plans logR right.1 bits) E ψ φ U aux K L := by
  subst plans
  intro x boundary p inst N stop bits m cap next score bellPass hSame hRealL hRealR hKeepL hKeepR hSeedL hSeedR hBell hGuard
  let _ : NeZero p.side := inst
  let plans := protocolRosterPlansFromTape lam C boundary left.1
  have hPlansR : plans = protocolRosterPlansFromTape lam C boundary right.1 :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary left.1 right.1 le_rfl hSame
  obtain ⟨hKeysL,hMaskL⟩ := originalRSPGraphSeed_words_of_realized plans logL left.1 bits seed hSeedL
  obtain ⟨hKeysR,hMaskR⟩ := originalRSPGraphSeed_words_of_realized plans logR right.1 bits seed hSeedR
  let commonNext := retainedNext plans (List.ofFn seed.1) (List.ofFn seed.2) front x
  have hNextL : next left logL = commonNext := by
    unfold next commonNext
    rw [hKeysL,hMaskL]
  have hNextR : next right logR = commonNext := by
    unfold next commonNext
    rw [hKeysR,hMaskR]
  rw [hNextL,hNextR,hSeedL,hSeedR]
  unfold protocolNativeGraphSourceBellReadout
  dsimp only
  rw [← hBell]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  let raw := reply P.steps[stop]? a
  let msg := (rspVerifierTagMessage p.side logL).take cap
  let bell : Str × Str := (msg,raw)
  let A := responseKraus P.steps[stop]? msg a
  let term (w : Str × Transcript) := protocolNativeGraphSourceCrossReadout front prior V P lam C w.1
    (stop+1) (w.2++[bell]) decode o plans commonNext seed E ψ φ U aux (fun i => A*K i) (fun i => A*L i)
  change (if bellPass logL raw then term left else 0) = (if bellPass logR raw then term right else 0)
  have hPass : (score logL && bellPass logL raw) = (score logR && bellPass logR raw) := hGuard a
  by_cases h : (score logL && bellPass logL raw) = true
  · have hBL : bellPass logL raw = true := (Bool.and_eq_true_iff.mp h).2
    have hBR : bellPass logR raw = true := (Bool.and_eq_true_iff.mp (hPass.symm.trans h)).2
    rw [if_pos hBL,if_pos hBR]
    apply cvqcPrivate2_protocolNativeGraphSourceCrossReadout_congr
    exact (protocolNativeTargetCutOutput_eq_of_realizedGraphSeed hFront hAuth hLayout hRun hFour hCCZ hTarget
      hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode left right laterL laterR logL logR bell
      seed hSame hRealL hRealR hKeepL hKeepR hSeedL hSeedR hPass).1
  · have hFailL : (score logL && bellPass logL raw) = false := Bool.eq_false_of_not_eq_true h
    have hFailR : (score logR && bellPass logR raw) = false := hPass.symm.trans hFailL
    have hZeroL : term left = 0 := by
      apply cvqcPrivate2_protocolNativeGraphSourceCrossReadout_eq_zero
      intro path row
      have replay := (protocolNativeOriginalGraphReplay_of_realizedSeed hFront hCap hNextFront
        P lam C left laterL logL bell plans rfl seed hRealL hKeepL hSeedL).2 path
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      have incompatible := replay.2.2.mp accepted
      rw [hFailL,Bool.false_and] at incompatible
      cases incompatible
    have hZeroR : term right = 0 := by
      apply cvqcPrivate2_protocolNativeGraphSourceCrossReadout_eq_zero
      intro path row
      have replay := (protocolNativeOriginalGraphReplay_of_realizedSeed hFront hCap hNextFront
        P lam C right laterR logR bell plans hPlansR seed hRealR hKeepR hSeedR).2 path
      apply Bool.eq_false_of_not_eq_true
      intro accepted
      have incompatible := replay.2.2.mp accepted
      rw [hFailR,Bool.false_and] at incompatible
      cases incompatible
    rw [hZeroL,hZeroR]
    simp only [ite_self]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedWitnessFamily


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel MarkedSourcePrepass MBQCPadWord NativeFixedTranscript
open scoped Classical

noncomputable section

private abbrev cvqcPrivate3_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- Choose simultaneously the original protected witnesses for every
analytic graph seed. All source score and Bell guards stay at the same
fixed original background along with the authenticated later tape. -/
theorem originalRSPGraphSeedFamily_realized {S : QFHEScheme} (p : RSPPublicSetup) [NeZero p.side] (cap : ℕ)
    (A : RSPPreparedSourceAdvice S p.security p.depth cap) (hCode : p.evalCode = sourceCircuit.code)
    (coins : ℕ → RSPAttemptCoins S p.security p.depth p.bits) (raw : ℕ → Str × Str) (label : ℕ → Qubits 9)
    (marks : Finset (RSPTagVertex p.side))
    (tags : Fin (Fintype.card (RSPCheckedTagEdge p.side marks)) → RSPTagPairLabel)
    (plans : List MBQCCopyPlan) (after : Str) :
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let choice := rspIndexedChoice p.calibration p.modes.length p.defect coins
    let request := rspIndexedRequest p.calibration p.defect p.modes coins
    let capRaw (j : ℕ) := ((raw j).1.take cap,(raw j).2.take cap)
    let prior := (nativeSourceProtectedLog p.modes.length N request label).withCheckedTags p.side marks tags
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    mbqcPlanVertices plans ≤ (rspKeptIndices choice p.modes.length N).length →
    p.side*p.side ≤ (rspKeptIndices choice p.modes.length N).length →
    (∀ i < N, sourceRequestPrepares request i = false →
      label i 0 = rspIndexedWin (sourceFirstDecoder p.evalCode) p.calibration p.defect p.modes coins capRaw i) →
    rspAttemptChecks p.calibration p.defect p.modes.length prior = true →
    ∃ (log : cvqcPrivate3_Seed plans → RSPAttemptLog) (w : cvqcPrivate3_Seed plans → Str × Transcript),
      ∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
        (w seed).1.drop (bits+(4*mbqcPlanVertices plans+mbqcPlanVertices plans)) = after ∧
        originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧
        p.modes.length ≤ (log seed).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true ∧
        rspVerifierTagMessage p.side (log seed) = rspVerifierTagMessage p.side prior ∧
        ∀ reply, rspTagReplyAccepted p.side (log seed) reply = rspTagReplyAccepted p.side prior reply := by
  intro N choice request capRaw prior bits hSlots hTags hTest hScore
  let witness (seed : cvqcPrivate3_Seed plans) := originalRSPGraphSeed_realized p cap A hCode coins raw label marks tags
    plans seed after hSlots hTags hTest
  let log (seed : cvqcPrivate3_Seed plans) := Classical.choose (witness seed)
  let proof (seed : cvqcPrivate3_Seed plans) := Classical.choose_spec (witness seed)
  let w (seed : cvqcPrivate3_Seed plans) := Classical.choose (proof seed)
  refine ⟨log,w,fun seed => ?_⟩
  obtain ⟨hReal,hSuffix,hSeed,_,hChecked,hQuestion,hReplies⟩ := Classical.choose_spec (proof seed)
  have hReal' : ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) :=
    hReal.2.1.symm ▸ hReal
  have hPass : rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true := hChecked.trans hScore
  have hKeep : p.modes.length ≤ (log seed).retained.length := by
    have h := hPass
    simp only [rspAttemptChecks,Bool.and_eq_true,decide_eq_true_eq] at h
    exact h.1
  exact ⟨hReal',hSuffix,hSeed,hKeep,hPass,hQuestion,hReplies⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphLiteralFourier


set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 13900
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate4_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate4_Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev cvqcPrivate4_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev cvqcPrivate4_Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate4_Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ

/-- An original signed raw path may use its common selected-pad observer
throughout the whole seed average. Rejected paths have zero graph density. -/
theorem originalGraphSeedAverage_observe {A O : Type*}
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (selected : A ↪ cvqcPrivate4_Rows plans)
    (read : cvqcPrivate4_Seed plans → cvqcPrivate4_Den P.n →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate4_Den P.n →ₗ[ℂ] (O → ℂ)) :
    let pad (seed : cvqcPrivate4_Seed plans) := mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a seed ∘ selected
    let pass (seed : cvqcPrivate4_Seed plans) :=
      validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) V x
        (originalGraphSeedHistory P plans V x start a b (List.ofFn seed.1) (List.ofFn seed.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
    ∀ (u v : cvqcPrivate4_Seed plans → MBQCOriginalRosterCoherentSide P.n plans S 0),
    let state (seed : cvqcPrivate4_Seed plans) := mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (u seed) (v seed) seed
    (Fintype.card (cvqcPrivate4_Seed plans) : ℂ)⁻¹ • (∑ seed : cvqcPrivate4_Seed plans, read seed (state seed)) =
      (Fintype.card (cvqcPrivate4_Seed plans) : ℂ)⁻¹ • (∑ seed : cvqcPrivate4_Seed plans, observe (pad seed) (state seed)) := by
  intro pad pass hRead u v state
  apply congrArg ((Fintype.card (cvqcPrivate4_Seed plans) : ℂ)⁻¹ • ·)
  apply Finset.sum_congr rfl
  intro seed _
  exact originalGraphSeedDensity_observe P plans V x start a b aux (u seed) (v seed) seed
    (observe (pad seed)) (read seed) (hRead seed)

/-- The selected-pad reader matches its exact terminal replay definition
when it only uses the surviving binary pads. -/
theorem originalGraphSeedSelectedReadout_observe {A O : Type*}
    (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans)) (selected : A ↪ cvqcPrivate4_Rows plans)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate4_Den P.n →ₗ[ℂ] (O → ℂ)) (seed : cvqcPrivate4_Seed plans) :
    mbqcOriginalRosterSeedSelectedReadout P plans S V x start hCols a selected (fun _ _ => observe) seed =
      observe (mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a seed ∘ selected) := rfl

/-- Fourier-expand the actual guarded signed seed average with one
common downstream observer on the selected terminal pad table. -/
theorem originalGraphSeedFourier_observed {A O : Type*} [Fintype A]
    {e₁ z₁ e₂ z₂ : ℕ} (P : Prover) (plans : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (V : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix S S ℂ) (equator₁ : Fin e₁ ↪ cvqcPrivate4_Vertices plans) (comp₁ : Fin z₁ ↪ cvqcPrivate4_Vertices plans)
    (equator₂ : Fin e₂ ↪ cvqcPrivate4_Vertices plans) (comp₂ : Fin z₂ ↪ cvqcPrivate4_Vertices plans)
    (K : cvqcPrivate4_Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (L : cvqcPrivate4_Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans S 0 → ℂ) (selected : A ↪ cvqcPrivate4_Rows plans)
    (read : cvqcPrivate4_Seed plans → cvqcPrivate4_Den P.n →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate4_Den P.n →ₗ[ℂ] (O → ℂ)) :
    let e := mbqcPlanEdgeRounds plans
    let cap := V.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e a [])
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans S cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let pad (seed : cvqcPrivate4_Seed plans) := mbqcOriginalRosterSeedTerminalPads P plans S V x start hCols a seed ∘ selected
    let pass (seed : cvqcPrivate4_Seed plans) :=
      validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) V x
        (originalGraphSeedHistory P plans V x start a b (List.ofFn seed.1) (List.ofFn seed.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
    let left (seed : cvqcPrivate4_Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨K (mbqcOriginalRosterSourceDescriptions equator₁ comp₁ key),ψ,fun _ _ => (0,0)⟩
    let right (seed : cvqcPrivate4_Seed plans) : MBQCOriginalRosterCoherentSide P.n plans S 0 :=
      let key := (mbqcOriginalRosterInputKeysEquiv plans).symm seed.1
      ⟨L (mbqcOriginalRosterSourceDescriptions equator₂ comp₂ key),φ,fun _ _ => (0,0)⟩
    let F := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ K ψ
    let H := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ L φ
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S (k := e) le_rfl hCols
    let chars := mbqcOriginalRosterTerminalFlatCharacters plans (k := e) le_rfl hCols
    let operator (f : Public) (τ : cvqcPrivate4_Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans S e) :
        Matrix (Qubits P.n) ((cvqcPrivate4_Rows plans → Bool) × S) ℂ :=
      (mbqcOriginalRosterTerminalOperator P plans S cap start mode raw b f τ * w.cipher.submatrix id E.symm) *
        mbqcOriginalTerminalBankUndo (S := S) τ
    let finish (f : Public) (u v : MBQCOriginalRosterCoherentSide P.n plans S e) : O → ℂ :=
      (Fintype.card (cvqcPrivate4_Rows plans → ZMod 4) : ℂ)⁻¹ • ∑ τ : cvqcPrivate4_Rows plans → ZMod 4,
        (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
          observe p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (operator f τ u) (operator f τ v)
            (u.clear ∘ E.symm) (v.clear ∘ E.symm) (chars u.charge) (chars v.charge))
    (Fintype.card (cvqcPrivate4_Seed plans) : ℂ)⁻¹ • (∑ seed : cvqcPrivate4_Seed plans,
      read seed (mbqcOriginalRosterSeedCoherentDensity P plans S V x start a b aux (left seed) (right seed) seed)) =
    ∑ ν : cvqcPrivate4_Label e₁ z₁, ∑ μ : cvqcPrivate4_Label e₂ z₂,
      (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
        let angle := mbqcOriginalRosterAngles D default 0 e f
        let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
        let accept j := (D j).accept
        let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
        let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans S) hEnd)
        ∑ q : FutureUseMasks m 0 e, ∑ l : MBQCOriginalCopyChoices (fun _ => Bool) 0 e,
          ∑ r : MBQCOriginalCopyChoices (fun _ => Bool) 0 e, ∑ d : NativeFramedOutcomes m accept 0 e,
            finish f (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d l (F ν)))
              (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d r (H μ))) := by
  intro e cap mode step raw D m default Public pad pass hRead left right F H E chars operator finish
  have hAverage := originalGraphSeedAverage_observe P plans S V x start hCols a b aux selected read observe hRead left right
  have hFourier := mbqcOriginalRosterSeedSourceFourier_selectedRead P plans S V x start hCols a b aux
    equator₁ comp₁ equator₂ comp₂ K L ψ φ selected (fun _ _ => observe)
  simp only [originalGraphSeedSelectedReadout_observe] at hFourier
  exact hAverage.trans hFourier

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphTicketRepresentative


set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 13300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

private abbrev cvqcPrivate6_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

/-- The entire post-source graph tape and the same recorded log fix the
seed even when the original source tape prefix is arbitrary. -/
theorem originalRSPGraphSeed_eq_of_drop (plans : List MBQCCopyPlan) (log : RSPAttemptLog)
    (bits : ℕ) (left right : Str) (hDrop : left.drop bits = right.drop bits) :
    originalRSPGraphSeed plans log left bits = originalRSPGraphSeed plans log right bits := by
  have hBit (j : ℕ) : left.getD (bits+j) false = right.getD (bits+j) false := by
    simpa only [List.getD_eq_getElem?_getD,List.getElem?_drop] using
      congrArg (fun w : Str => w.getD j false) hDrop
  have hKeys : mbqcKeyTape left bits (mbqcPlanVertices plans) = mbqcKeyTape right bits (mbqcPlanVertices plans) := by
    unfold mbqcKeyTape
    exact congrArg List.ofFn (funext (fun j => hBit j.val))
  unfold originalRSPGraphSeed
  dsimp only
  rw [hKeys]
  exact Prod.ext rfl (funext (fun j => by simpa only [Nat.add_assoc] using hBit (4*mbqcPlanVertices plans+j.val)))

/-- For one original source ticket, any exact realization of its raw
cell gives the Bell readout of the representative at its analytic seed.
The raw cell provides an opened witness and the family provides a
realization of every seed at the same original suffix. This also applies
to an arbitrary witness chosen by the grouped source effect. -/
theorem protocolNativeGraphSourceBellReadout_ticketRepresentative {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (o : O)
    (actual : Str × Transcript) (later after : Str) (log priorLog : RSPAttemptLog)
    (plans : List MBQCCopyPlan) (hPlans : plans = protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length actual.1)
    (seed : cvqcPrivate6_Seed plans) (representative : cvqcPrivate6_Seed plans → Str × Transcript) (representativeLog : cvqcPrivate6_Seed plans → RSPAttemptLog)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ) (K L : I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let next (w : Str × Transcript) (l : RSPAttemptLog) :=
      retainedNext plans (rspMBQCKeyList l m (mbqcKeyTape w.1 bits m)) (mbqcMaskTape w.1 bits m) front x
    let score (l : RSPAttemptLog) := rspAttemptChecks p.calibration p.defect p.modes.length l
    ProtocolSourceLogRealized S p cap later log actual →
    (∃ opened, ProtocolSourceLogRealized S p cap later log opened ∧
      opened.1.drop (bits+(4*m+m)) = after ∧ originalRSPGraphSeed plans log opened.1 bits = seed ∧
      p.modes.length ≤ log.retained.length ∧ score log = score priorLog ∧
      rspVerifierTagMessage p.side log = rspVerifierTagMessage p.side priorLog ∧
      ∀ raw, rspTagReplyAccepted p.side log raw = rspTagReplyAccepted p.side priorLog raw) →
    (∀ s, ProtocolSourceLogRealized S p cap ((representative s).1.drop bits) (representativeLog s) (representative s) ∧
      (representative s).1.drop (bits+(4*m+m)) = after ∧
      originalRSPGraphSeed plans (representativeLog s) (representative s).1 bits = s ∧
      p.modes.length ≤ (representativeLog s).retained.length ∧ score (representativeLog s) = true ∧
      rspVerifierTagMessage p.side (representativeLog s) = rspVerifierTagMessage p.side priorLog ∧
      ∀ raw, rspTagReplyAccepted p.side (representativeLog s) raw = rspTagReplyAccepted p.side priorLog raw) →
    score priorLog = true →
    protocolNativeGraphSourceBellReadout front prior V P lam C actual.1 (2*N) p.side actual.2 log decode o plans
      (next actual log) (originalRSPGraphSeed plans log actual.1 bits) E ψ φ U aux K L =
    protocolNativeGraphSourceBellReadout front prior V P lam C (representative seed).1 (2*N) p.side (representative seed).2
      (representativeLog seed) decode o plans (next (representative seed) (representativeLog seed)) seed E ψ φ U aux K L := by
  intro x p inst N bits m cap next score hActual hOpened hFamily hPrior
  let _ : NeZero p.side := inst
  obtain ⟨opened,hOpen,hAfter,hSeed,hKeep,hScore,hMessage,hReplies⟩ := hOpened
  obtain ⟨hRep,hRepAfter,hRepSeed,hRepKeep,hRepScore,hRepMessage,hRepReplies⟩ := hFamily seed
  have hTail : actual.1.drop bits = opened.1.drop bits := hActual.2.1.trans hOpen.2.1.symm
  have hActualSeed := (originalRSPGraphSeed_eq_of_drop plans log bits actual.1 opened.1 hTail).trans hSeed
  have hBoundary : (offset x).length = bits+(4*m+m) := by
    have hFrontAt := (hFront lam C actual.1).2.2.2.2.1
    rw [← hPlans] at hFrontAt
    have hLen := (congrArg List.length hFrontAt).trans List.length_replicate
    change (offset x).length = bits+4*m+m at hLen
    exact hLen.trans (Nat.add_assoc ..)
  have hSame : actual.1.drop (offset x).length = (representative seed).1.drop (offset x).length := by
    rw [hBoundary,← List.drop_drop,hTail,List.drop_drop,hAfter,hRepAfter]
  have hQuestion : (rspVerifierTagMessage p.side log).take cap =
      (rspVerifierTagMessage p.side (representativeLog seed)).take cap :=
    congrArg (List.take cap) (hMessage.trans hRepMessage.symm)
  have hGuard (raw : Str) :
      (score log && rspTagReplyAccepted p.side log (raw.take cap)) =
      (score (representativeLog seed) && rspTagReplyAccepted p.side (representativeLog seed) (raw.take cap)) := by
    rw [hScore,hPrior,hRepScore,hReplies,hRepReplies]
  have h := protocolNativeGraphSourceBellReadout_eq_of_realizedGraphSeed hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode o actual (representative seed) later
    ((representative seed).1.drop bits) log (representativeLog seed) plans hPlans seed E ψ φ U aux K L
    hSame hActual hRep hKeep hRepKeep hActualSeed hRepSeed hQuestion (fun a => hGuard (reply P.steps[2*N]? a))
  rw [hRepSeed] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphGuardedFourier


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 14600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] NativeFixedTranscript.Path

private abbrev cvqcPrivate8_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate8_Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev cvqcPrivate8_Den (n : ℕ) := Matrix (Qubits n) (Qubits n) ℂ
private abbrev cvqcPrivate8_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev cvqcPrivate8_Label (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)

/-- Average a fixed raw graph and terminal path through the actual
selected-pad observer, with the common original Bell response and the
marked-reply condition applied to each source Fourier kernel. -/
theorem originalGraphSeedFourier_guarded {A O : Type*} [Fintype A]
    {e₁ z₁ e₂ z₂ : ℕ} (P : Prover) (plans : List MBQCCopyPlan) (Ref : Type*) [Fintype Ref] [DecidableEq Ref]
    (front : ClassicalVerifier) (x : Str) (start : ℕ) (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (edge : Path P start (mbqcPlanEdgeRounds plans))
    (terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (aux : Matrix Ref Ref ℂ)
    (bellK : cvqcPrivate8_Den P.n) (equator₁ : Fin e₁ ↪ cvqcPrivate8_Vertices plans) (comp₁ : Fin z₁ ↪ cvqcPrivate8_Vertices plans)
    (equator₂ : Fin e₂ ↪ cvqcPrivate8_Vertices plans) (comp₂ : Fin z₂ ↪ cvqcPrivate8_Vertices plans)
    (K : cvqcPrivate8_Label e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
    (L : cvqcPrivate8_Label e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis plans Ref 0 → ℂ) (selected : A ↪ cvqcPrivate8_Rows plans)
    (read : cvqcPrivate8_Seed plans → cvqcPrivate8_Den P.n →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate8_Den P.n →ₗ[ℂ] (O → ℂ))
    (allow : cvqcPrivate8_Seed plans → Prop) (allowL : cvqcPrivate8_Label e₁ z₁ → Prop) (allowR : cvqcPrivate8_Label e₂ z₂ → Prop) :
    let book (s : cvqcPrivate8_Seed plans) := (mbqcOriginalRosterInputKeysEquiv plans).symm s.1
    let labelL s := mbqcOriginalRosterSourceDescriptions equator₁ comp₁ (book s)
    let labelR s := mbqcOriginalRosterSourceDescriptions equator₂ comp₂ (book s)
    (∀ s, allowL (labelL s) ↔ allow s) → (∀ s, allowR (labelR s) ↔ allow s) →
    let K' ν := if allowL ν then bellK * K ν else 0
    let L' ν := if allowR ν then bellK * L ν else 0
    let left s : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨bellK * K (labelL s),ψ,fun _ _ => (0,0)⟩
    let right s : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨bellK * L (labelR s),φ,fun _ _ => (0,0)⟩
    let e := mbqcPlanEdgeRounds plans
    let cap := front.msgBound x
    let mode j := plans[j].choice.mode
    let step k := nativePacketProverStep P (start+k)
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e edge [])
    let D := mbqcOriginalRosterCuts plans Ref cap mode step
    let m j := (D j).width
    let default := mbqcOriginalRosterCuts_defaultAngle plans Ref cap mode step
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let pad (seed : cvqcPrivate8_Seed plans) := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge seed ∘ selected
    let pass (seed : cvqcPrivate8_Seed plans) :=
      validateCopies plans 0 (List.ofFn seed.1) (List.ofFn seed.2) front x
        (originalGraphSeedHistory P plans front x start edge terminal (List.ofFn seed.1) (List.ofFn seed.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
    let F := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ K' ψ
    let H := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ L' φ
    let E := mbqcOriginalRosterTerminalFlatEquiv plans Ref (k := e) le_rfl hCols
    let chars := mbqcOriginalRosterTerminalFlatCharacters plans (k := e) le_rfl hCols
    let operator (f : Public) (τ : cvqcPrivate8_Rows plans → ZMod 4) (w : MBQCOriginalRosterCoherentSide P.n plans Ref e) :
        Matrix (Qubits P.n) ((cvqcPrivate8_Rows plans → Bool) × Ref) ℂ :=
      (mbqcOriginalRosterTerminalOperator P plans Ref cap start mode raw terminal f τ * w.cipher.submatrix id E.symm) *
        mbqcOriginalTerminalBankUndo (S := Ref) τ
    let finish (f : Public) (u v : MBQCOriginalRosterCoherentSide P.n plans Ref e) : O → ℂ :=
      (Fintype.card (cvqcPrivate8_Rows plans → ZMod 4) : ℂ)⁻¹ • ∑ τ : cvqcPrivate8_Rows plans → ZMod 4,
        (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ p : A → ZMod 2 × ZMod 2,
          observe p (mbqcOriginalTerminalSelectedCoherentAt selected τ p aux (operator f τ u) (operator f τ v)
            (u.clear ∘ E.symm) (v.clear ∘ E.symm) (chars u.charge) (chars v.charge))
    (Fintype.card (cvqcPrivate8_Seed plans) : ℂ)⁻¹ • (∑ s : cvqcPrivate8_Seed plans, if allow s then
      read s (mbqcOriginalRosterSeedCoherentDensity P plans Ref front x start edge terminal aux (left s) (right s) s)
      else 0) =
    ∑ ν : cvqcPrivate8_Label e₁ z₁, ∑ μ : cvqcPrivate8_Label e₂ z₂,
      (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
        let angle := mbqcOriginalRosterAngles D default 0 e f
        let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
        let accept j := (D j).accept
        let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
        let castSide := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n plans Ref) hEnd)
        ∑ q : FutureUseMasks m 0 e, ∑ l : MBQCOriginalCopyChoices (fun _ => Bool) 0 e,
          ∑ r : MBQCOriginalCopyChoices (fun _ => Bool) 0 e, ∑ d : NativeFramedOutcomes m accept 0 e,
            finish f (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d l (F ν)))
              (castSide (nativeOriginalCoherentSidePath m accept advance 0 e q d r (H μ))) := by
  intro book labelL labelR hAllowL hAllowR K' L' left right e cap mode step raw D m default Public pad pass hRead
    F H E chars operator finish
  let left' (s : cvqcPrivate8_Seed plans) : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨K' (labelL s),ψ,fun _ _ => (0,0)⟩
  let right' (s : cvqcPrivate8_Seed plans) : MBQCOriginalRosterCoherentSide P.n plans Ref 0 := ⟨L' (labelR s),φ,fun _ _ => (0,0)⟩
  have hMove : (Fintype.card (cvqcPrivate8_Seed plans) : ℂ)⁻¹ • (∑ s : cvqcPrivate8_Seed plans, if allow s then
      read s (mbqcOriginalRosterSeedCoherentDensity P plans Ref front x start edge terminal aux (left s) (right s) s)
      else 0) = (Fintype.card (cvqcPrivate8_Seed plans) : ℂ)⁻¹ • (∑ s : cvqcPrivate8_Seed plans,
      read s (mbqcOriginalRosterSeedCoherentDensity P plans Ref front x start edge terminal aux (left' s) (right' s) s)) := by
    apply congrArg ((Fintype.card (cvqcPrivate8_Seed plans) : ℂ)⁻¹ • ·)
    refine Finset.sum_congr rfl (fun s _ => ?_)
    have hLeft : left' s = {left s with cipher := if allow s then (left s).cipher else 0} := by
      unfold left' K' left
      rw [propext (hAllowL s)]
    have hRight : right' s = {right s with cipher := if allow s then (right s).cipher else 0} := by
      unfold right' L' right
      rw [propext (hAllowR s)]
    rw [hLeft,hRight,mbqcOriginalRosterSeedCoherentDensity_guarded]
    split <;> simp only [map_zero]
  exact hMove.trans (originalGraphSeedFourier_observed P plans Ref front x start hCols edge terminal aux
    equator₁ comp₁ equator₂ comp₂ K' L' ψ φ selected read observe hRead)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphBellSeedAverage


set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 11600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev cvqcPrivate10_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

private theorem cvqcPrivate10_guarded_sum {I : Type*} [Fintype I] (b : Prop) [Decidable b] (f : I → ℂ) :
    (if b then ∑ i, f i else 0) = ∑ i, if b then f i else 0 := by
  by_cases h : b <;> simp [h]

private theorem cvqcPrivate10_originalBellRaw_seedSum {A B D : Type*} [Fintype A] [Fintype B] [Fintype D]
    (c : ℂ) (allow : A → Prop) (passes : B → Prop) (read : A → B → D → ℂ) :
    c * (∑ a, if allow a then ∑ b, if passes b then ∑ d, read a b d else 0 else 0) =
      ∑ b, if passes b then ∑ d, c * ∑ a, if allow a then read a b d else 0 else 0 := by
  simp only [cvqcPrivate10_guarded_sum,Finset.mul_sum]
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun a _ => ?_))
  by_cases hA : allow a <;> by_cases hB : passes b <;> simp only [hA,hB,if_true,if_false,mul_zero]

/-- Move the uniform original graph seed average inside the actual Bell,
source-arm, spectator, edge and terminal raw response sums. Each successful
Bell branch uses the common original response operator, and the raw
rejected Bell replies have zero output. -/
theorem protocolNativeGraphSourceBellReadout_seedAverage {O R B I T : Type*}
    [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (o : O) (plans : List MBQCCopyPlan)
    (w : cvqcPrivate10_Seed plans → Str × Transcript) (log : cvqcPrivate10_Seed plans → RSPAttemptLog) (priorLog : RSPAttemptLog)
    (E : MBQCOriginalRosterBasis plans R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ)
    (aux : Matrix R R ℂ)
    (K L : cvqcPrivate10_Seed plans → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
    (allow : cvqcPrivate10_Seed plans → Prop) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let step := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds plans
    let t := (mbqcOriginalTerminalSizes plans).sum
    let m := mbqcPlanVertices plans
    let next (s : cvqcPrivate10_Seed plans) := retainedNext plans (List.ofFn s.1) (List.ofFn s.2) front x
    let originalNext s := retainedNext plans (rspMBQCKeyList (log s) m (mbqcKeyTape (w s).1 bits m))
      (mbqcMaskTape (w s).1 bits m) front x
    let side (F : cvqcPrivate10_Seed plans → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans R 0) ℂ)
        (f : B → ℂ) (s : cvqcPrivate10_Seed plans) (a : Outcome step) (i : I) (j : T) : MBQCOriginalRosterCoherentSide P.n plans R 0 :=
      ⟨responseKraus step msg a * F s i,(fun u => f (E u).1 * U (E u).2 j),fun _ _ => (0,0)⟩
    (∀ s, originalRSPGraphSeed plans (log s) (w s).1 bits = s) →
    (∀ s, rspVerifierTagMessage r (log s) = rspVerifierTagMessage r priorLog) →
    (∀ s raw, rspTagReplyAccepted r (log s) raw = rspTagReplyAccepted r priorLog raw) →
    (Fintype.card (cvqcPrivate10_Seed plans) : ℂ)⁻¹ * (∑ s : cvqcPrivate10_Seed plans, if allow s then
      protocolNativeGraphSourceBellReadout front prior V P lam C (w s).1 stop r (w s).2 (log s) decode o plans
        (originalNext s) (originalRSPGraphSeed plans (log s) (w s).1 bits) E ψ φ U aux (K s) (L s)
      else 0) =
    ∑ a : Outcome step, if rspTagReplyAccepted r priorLog ((reply step a).take cap) then
      ∑ i : I, ∑ j : T, ∑ edge : Path P start e, ∑ terminal : Path P (start+e) t,
        (Fintype.card (cvqcPrivate10_Seed plans) : ℂ)⁻¹ * ∑ s : cvqcPrivate10_Seed plans, if allow s then
          let tail := adaptiveResourceHistory P (next s) start (e+t) (appendPath P start e t edge terminal) []
          protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x)
            ((w s).2++[(msg,reply step a)]++tail) decode
            (mbqcOriginalRosterSeedCoherentDensity P plans R front x start edge terminal aux (side K ψ s a i j) (side L φ s a i j) s) o
        else 0
      else 0 := by
  intro x cap step msg start e t m next originalNext side hSeed hMessage hAccepted
  have hNext (s : cvqcPrivate10_Seed plans) : originalNext s = next s := by
    obtain ⟨hKeys,hMask⟩ := originalRSPGraphSeed_words_of_realized plans (log s) (w s).1 bits s (hSeed s)
    unfold originalNext next
    rw [hKeys,hMask]
  simp only [hNext,hSeed,protocolNativeGraphSourceBellReadout,protocolNativeGraphSourceCrossReadout]
  simp only [hMessage,hAccepted]
  let raw (s : cvqcPrivate10_Seed plans) (a : Outcome step) (z : I × T × Path P start e × Path P (start+e) t) :=
    let tail := adaptiveResourceHistory P (next s) start (e+t) (appendPath P start e t z.2.2.1 z.2.2.2) []
    protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x)
      ((w s).2++[(msg,reply step a)]++tail) decode
      (mbqcOriginalRosterSeedCoherentDensity P plans R front x start z.2.2.1 z.2.2.2 aux
        (side K ψ s a z.1 z.2.1) (side L φ s a z.1 z.2.1) s) o
  have h := cvqcPrivate10_originalBellRaw_seedSum (Fintype.card (cvqcPrivate10_Seed plans) : ℂ)⁻¹ allow
    (fun a : Outcome step => rspTagReplyAccepted r priorLog ((reply step a).take cap) = true) raw
  simpa only [Fintype.sum_prod_type,raw] using h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphObserverContinuation


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- Original accepting continuations on the common private roster tape
have the same guarded linear readout whenever the selected original
leaf records agree in the common graph chart. -/
theorem protocolNativeTargetCutOutput_of_commonSelectedTerminalKeys {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (decode : Str → Option O)
    (lam : ℕ) (C : TargetCircuit) (referenceTape leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let prep := front.rounds x
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary referenceTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    left.length = prep → right.length = prep →
    (front.output (front.view x leftTape left)).isSome = true →
    (front.output (front.view x rightTape right)).isSome = true →
    leftTape.drop boundary = referenceTape.drop boundary → rightTape.drop boundary = referenceTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    protocolNativeTargetCutOutput front prior V P lam C leftTape prep left decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape prep right decode := by
  intro x prep boundary plans p copies jobs reveals v hLeft hRight hPassL hPassR hTapeL hTapeR hPads
  have hPlans : protocolRosterPlansFromTape lam C boundary leftTape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary leftTape referenceTape le_rfl hTapeL
  obtain ⟨_,hReveals,_,_⟩ := protocolPreparationPrivateData_eq_of_drop lam C boundary boundary
    leftTape referenceTape le_rfl hTapeL
  have hNative := protocolNativeTargetCutOutput_of_selectedTerminalKeys hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hFrontMsg hClocks hNextPrior hAcceptPrior P decode lam C leftTape rightTape left right
    hLeft hRight hPassL hPassR (hTapeL.trans hTapeR.symm)
  let property (q : List MBQCCopyPlan) (reveals : List PreparationRevealRow) :=
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length q
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) q
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p)
  exact hNative (Eq.mpr (congrArg₂ property hPlans hReveals) hPads)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedFourier


set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 14000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open HNTest.RSPMBQCSharedReplay HNTest.NativeMeasurement
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate12_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate12_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

namespace MBQCOriginalRankedGraphRecord

variable {P : Prover} {p : List MBQCCopyPlan} {S : Type*} [Fintype S] [DecidableEq S] {cap start : ℕ}

/-- The literal public data at an original Fourier term. The raw
outcomes, angle tape, measured Pauli tape and terminal correction
are the ones from the same original physical graph path. -/
def ofLiteralPath (edge : Path P start (mbqcPlanEdgeRounds p))
    (terminal : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (f : MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p S cap
      (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds p))
    (τ : cvqcPrivate12_Rows p → ZMod 4) (frame : ℕ → Bool)
    (q : FutureUseMasks (fun j => (mbqcOriginalRosterCuts p S cap
      (fun i => p[i].choice.mode) (fun k => nativePacketProverStep P (start+k)) j).width) 0 (mbqcPlanEdgeRounds p)) :
    MBQCOriginalRankedGraphRecord P p S cap start :=
  (⟨fun _ _ => false,f,fun _ => (0,0),frame,terminal,τ⟩ :
    MBQCOriginalRankedGraphRecord P p S cap start).onPath edge q terminal

/-- The original terminal selected cross output at a single public
record. The actual admitted private graph replies and selected pads
remain shared between its two coherent frame tapes. -/
def selectedPairedOutput {A O : Type*} [Fintype A]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0)
    (l b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count)
    (selected : A ↪ cvqcPrivate12_Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate12_Den P →ₗ[ℂ] (O → ℂ)) : O → ℂ :=
  let E := mbqcOriginalRosterTerminalFlatEquiv p S r.last_ge hCols
  let F := mbqcOriginalRosterTerminalFlatCharacters p r.last_ge hCols
  ∑ d : NativeFramedOutcomes r.width r.accepts 0 r.count,
    (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a : A → ZMod 2 × ZMod 2,
      let left := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d l u
      let right := nativeOriginalCoherentSidePath r.width r.accepts r.advance 0 r.count r.masks d b v
      observe a (mbqcOriginalTerminalSelectedCoherentAt selected r.correction a aux
        (r.matrix hCols left) (r.matrix hCols right) (left.clear ∘ E.symm) (right.clear ∘ E.symm)
        (F left.charge) (F right.charge))

/-- On the main diagonal of the literal paired expression, the row
is exactly the positive continuation used in the ranked high bound. -/
theorem selectedPairedOutput_diag {A O : Type*} [Fintype A] [Fintype O] [DecidableEq O]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ cvqcPrivate12_Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate12_Den P →ₗ[ℂ] (O → ℂ)) :
    r.selectedPairedOutput hCols u u r.frames r.frames selected aux observe =
      r.selectedPositiveOutput hCols u selected aux observe := rfl

/-- Fix one complete original Fourier tape in the physical graph
record used by the positive ranked reference bound. -/
def withFrameTape (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count) : MBQCOriginalRankedGraphRecord P p S cap start :=
  {r with frame := MBQCOriginalCopyChoices.table (fun _ => false) 0 r.count b}

theorem withFrameTape_frames (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count) : (r.withFrameTape b).frames = b :=
  MBQCOriginalCopyChoices.ofFunction_table (fun _ => false) 0 r.count b

/-- The literal same-frame diagonal is exactly the admitted positive
output at that recorded Fourier tape. -/
theorem selectedPairedOutput_diagonalFrame {A O : Type*} [Fintype A] [Fintype O] [DecidableEq O]
    (r : MBQCOriginalRankedGraphRecord P p S cap start) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u : MBQCOriginalRosterCoherentSide P.n p S 0) (b : MBQCOriginalCopyChoices (fun _ => Bool) 0 r.count)
    (selected : A ↪ cvqcPrivate12_Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate12_Den P →ₗ[ℂ] (O → ℂ)) :
    r.selectedPairedOutput hCols u u b b selected aux observe =
      (r.withFrameTape b).selectedPositiveOutput hCols u selected aux observe := by
  rw [← (r.withFrameTape b).selectedPairedOutput_diag,withFrameTape_frames]
  rfl

private theorem cvqcPrivate12_terminalPaired_clock {n j k : ℕ} {A O : Type*} [Fintype A]
    (h : j = k) (hj : mbqcPlanEdgeRounds p ≤ j) (hk : mbqcPlanEdgeRounds p ≤ k)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide n p S j) (K : Matrix (Qubits n) (Qubits n) ℂ)
    (selected : A ↪ cvqcPrivate12_Rows p) (aux : Matrix S S ℂ) (τ : cvqcPrivate12_Rows p → ZMod 4) (a : A → ZMod 2 × ZMod 2)
    (read : Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℂ] (O → ℂ)) :
    let T := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide n p S) h)
    let eval (t : ℕ) (ht : mbqcPlanEdgeRounds p ≤ t)
        (u v : MBQCOriginalRosterCoherentSide n p S t) :=
      let E := mbqcOriginalRosterTerminalFlatEquiv p S ht hCols
      let F := mbqcOriginalRosterTerminalFlatCharacters p ht hCols
      let outer (w : MBQCOriginalRosterCoherentSide n p S t) :=
        (K * w.cipher.submatrix id E.symm) * mbqcOriginalTerminalBankUndo τ
      read (mbqcOriginalTerminalSelectedCoherentAt selected τ a aux (outer u) (outer v)
        (u.clear ∘ E.symm) (v.clear ∘ E.symm) (F u.charge) (F v.charge))
    eval j hj u v = eval k hk (T u) (T v) := by
  subst k
  rfl

/-- Replace the raw Fourier RHS at fixed public angle, Pauli and
terminal correction by the same recorded row used for ranked
exception bounds. Each original raw reply and decoded row is kept. -/
theorem selectedPairedOutput_literal {A O : Type*} [Fintype A]
    (edge : Path P start (mbqcPlanEdgeRounds p))
    (terminal : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (u v : MBQCOriginalRosterCoherentSide P.n p S 0) (selected : A ↪ cvqcPrivate12_Rows p) (aux : Matrix S S ℂ)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate12_Den P →ₗ[ℂ] (O → ℂ)) :
    let e := mbqcPlanEdgeRounds p
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p S cap mode step
    let m (j : ℕ) := (D j).width
    let accept (j : ℕ) := (D j).accept
    let raw := nativePacketLiteralRaw P start (adaptiveRecords P (fun _ => []) start e edge [])
    ∀ (f : MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e)
      (τ : cvqcPrivate12_Rows p → ZMod 4) (q : FutureUseMasks m 0 e)
      (l b : MBQCOriginalCopyChoices (fun _ => Bool) 0 e),
    let r := ofLiteralPath (P := P) (p := p) (S := S) (cap := cap) edge terminal f τ (fun _ => false) q
    let angle := mbqcOriginalRosterAngles D (mbqcOriginalRosterCuts_defaultAngle p S cap mode step) 0 e f
    let advance := mbqcOriginalRosterCoherentAdvance p cap mode step raw angle
    let hEnd := (physicalReadPathEnd_eq_add 0 e).trans (Nat.zero_add e)
    let T := Equiv.cast (congrArg (MBQCOriginalRosterCoherentSide P.n p S) hEnd)
    let E := mbqcOriginalRosterTerminalFlatEquiv p S (k := e) le_rfl hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters p (k := e) le_rfl hCols
    let outer (w : MBQCOriginalRosterCoherentSide P.n p S e) :=
      (mbqcOriginalRosterTerminalOperator P p S cap start mode raw terminal f τ * w.cipher.submatrix id E.symm) *
        mbqcOriginalTerminalBankUndo τ
    (∑ d : NativeFramedOutcomes m accept 0 e,
      (Fintype.card (A → ZMod 2 × ZMod 2) : ℂ)⁻¹ • ∑ a : A → ZMod 2 × ZMod 2,
        let left := T (nativeOriginalCoherentSidePath m accept advance 0 e q d l u)
        let right := T (nativeOriginalCoherentSidePath m accept advance 0 e q d b v)
        observe a (mbqcOriginalTerminalSelectedCoherentAt selected τ a aux (outer left) (outer right)
          (left.clear ∘ E.symm) (right.clear ∘ E.symm) (F left.charge) (F right.charge))) =
      r.selectedPairedOutput hCols u v l b selected aux observe := by
  intro e mode step D m accept raw f τ q l b r angle advance hEnd T E F outer
  have hRaw : r.raw = raw := onPath_raw _ edge q terminal
  have hMask : r.masks = q := onPath_pauli _ edge q terminal
  have hAdvance : r.advance = advance := by
    change mbqcOriginalRosterCoherentAdvance p cap mode step r.raw angle = _
    rw [hRaw]
  have hResponse : r.response = mbqcOriginalRosterTerminalOperator P p S cap start mode raw terminal f τ := by
    change mbqcOriginalRosterTerminalOperator P p S cap start mode r.raw terminal f τ = _
    rw [hRaw]
  unfold selectedPairedOutput
  apply Finset.sum_congr rfl
  intro d _
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro a _
  simp only [matrix,hAdvance,hMask,hResponse]
  symm
  exact cvqcPrivate12_terminalPaired_clock hEnd r.last_ge le_rfl hCols _ _ _ selected aux τ a (observe a)

end MBQCOriginalRankedGraphRecord

end

end QSampVerif

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate12_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate12_Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev cvqcPrivate12_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × (Fin (mbqcPlanVertices p) → Bool)
private abbrev cvqcPrivate12_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate12_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

private theorem cvqcPrivate12_correctionAverage_comm {I J Y : Type*} [Fintype I] [Fintype J]
    [AddCommMonoid Y] [Module ℂ Y] (c : ℂ) (val : I → J → Y) :
    (∑ i, c • ∑ j, val i j) = c • ∑ j, ∑ i, val i j := by
  rw [← Finset.smul_sum,Finset.sum_comm]

/-- The guarded original seed Fourier expansion uses the exact
recorded rows of the ranked graph tail. The same actual terminal
observer is applied to every selected-pad pair at the original
Bell reply, graph path and terminal path. -/
theorem originalGraphSeedFourier_guarded_onRecords {A O : Type*} [Fintype A]
    {e₁ z₁ e₂ z₂ : ℕ} (P : Prover) (p : List MBQCCopyPlan) (S : Type*) [Fintype S] [DecidableEq S]
    (front : ClassicalVerifier) (x : Str) (start : ℕ)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (edge : Path P start (mbqcPlanEdgeRounds p))
    (terminal : Path P (start+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum)
    (aux : Matrix S S ℂ) (bellK : cvqcPrivate12_Den P)
    (E : Fin e₁ ↪ cvqcPrivate12_Inputs p) (C : Fin z₁ ↪ cvqcPrivate12_Inputs p) (F : Fin e₂ ↪ cvqcPrivate12_Inputs p) (D' : Fin z₂ ↪ cvqcPrivate12_Inputs p)
    (K : cvqcPrivate12_Labels e₁ z₁ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (L : cvqcPrivate12_Labels e₂ z₂ → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p S 0) ℂ)
    (ψ φ : MBQCOriginalRosterBasis p S 0 → ℂ) (selected : A ↪ cvqcPrivate12_Rows p)
    (read : cvqcPrivate12_Seed p → cvqcPrivate12_Den P →ₗ[ℂ] (O → ℂ)) (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate12_Den P →ₗ[ℂ] (O → ℂ))
    (allow : cvqcPrivate12_Seed p → Prop) (allowL : cvqcPrivate12_Labels e₁ z₁ → Prop) (allowR : cvqcPrivate12_Labels e₂ z₂ → Prop) :
    let book (s : cvqcPrivate12_Seed p) := (mbqcOriginalRosterInputKeysEquiv p).symm s.1
    let labelL s := mbqcOriginalRosterSourceDescriptions E C (book s)
    let labelR s := mbqcOriginalRosterSourceDescriptions F D' (book s)
    (∀ s, allowL (labelL s) ↔ allow s) → (∀ s, allowR (labelR s) ↔ allow s) →
    let K' ν := if allowL ν then bellK * K ν else 0
    let L' ν := if allowR ν then bellK * L ν else 0
    let left s : MBQCOriginalRosterCoherentSide P.n p S 0 := ⟨bellK * K (labelL s),ψ,fun _ _ => (0,0)⟩
    let right s : MBQCOriginalRosterCoherentSide P.n p S 0 := ⟨bellK * L (labelR s),φ,fun _ _ => (0,0)⟩
    let e := mbqcPlanEdgeRounds p
    let cap := front.msgBound x
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p S cap mode step
    let m (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let Frames := MBQCOriginalCopyChoices (fun _ => Bool) 0 e
    let pad (s : cvqcPrivate12_Seed p) := mbqcOriginalRosterSeedTerminalPads P p S front x start hCols edge s ∘ selected
    let pass (s : cvqcPrivate12_Seed p) :=
      validateCopies p 0 (List.ofFn s.1) (List.ofFn s.2) front x
        (originalGraphSeedHistory P p front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)) = true
    (∀ seed, pass seed → observe (pad seed) = read seed) →
    let G := mbqcOriginalRosterSourceFourierSide E C K' ψ
    let H := mbqcOriginalRosterSourceFourierSide F D' L' φ
    (Fintype.card (cvqcPrivate12_Seed p) : ℂ)⁻¹ • (∑ s : cvqcPrivate12_Seed p, if allow s then
      read s (mbqcOriginalRosterSeedCoherentDensity P p S front x start edge terminal aux (left s) (right s) s)
      else 0) =
    ∑ ν : cvqcPrivate12_Labels e₁ z₁, ∑ μ : cvqcPrivate12_Labels e₂ z₂,
      (Fintype.card Public : ℂ)⁻¹ • ∑ f : Public,
        ∑ q : FutureUseMasks m 0 e, ∑ l : Frames, ∑ b : Frames,
          (Fintype.card (cvqcPrivate12_Rows p → ZMod 4) : ℂ)⁻¹ • ∑ τ : cvqcPrivate12_Rows p → ZMod 4,
            let r := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := S) (cap := cap)
              edge terminal f τ (fun _ => false) q
            r.selectedPairedOutput hCols (G ν) (H μ) l b selected aux observe := by
  intro book labelL labelR hAllowL hAllowR K' L' left right e cap mode step D m Public Frames pad pass hRead G H
  refine (originalGraphSeedFourier_guarded P p S front x start hCols edge terminal aux bellK
    E C F D' K L ψ φ selected read observe allow allowL allowR hAllowL hAllowR hRead).trans ?_
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => congrArg (_ • ·) ?_
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun b _ => ?_
  rw [cvqcPrivate12_correctionAverage_comm]
  apply congrArg (_ • ·)
  refine Finset.sum_congr rfl fun τ _ => ?_
  exact MBQCOriginalRankedGraphRecord.selectedPairedOutput_literal (cap := cap) edge terminal hCols
    (G ν) (H μ) selected aux observe f τ q l b

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphBellRecordedMean


set_option autoImplicit false
set_option maxHeartbeats 5800000
set_option maxRecDepth 15300
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord RSPMBQCSharedReplay Distillation CCZInjection
open scoped Classical Matrix

private abbrev cvqcPrivate14_Seed (p : List MBQCCopyPlan) := (Fin (mbqcPlanVertices p) → Key) × Qubits (mbqcPlanVertices p)
private abbrev cvqcPrivate14_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate14_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate14_Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev cvqcPrivate14_Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The original accepted Bell and graph records in their shared
Fourier and selected terminal pad coordinates. -/
noncomputable def protocolNativeGraphOriginalRecordedOutput {A O R B I T : Type*}
    [Fintype A] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {e₁ z₁ e₂ z₂ : ℕ} (front : ClassicalVerifier) (P : Prover) (x : Str)
    (stop cap r : ℕ) [NeZero r] (p : List MBQCCopyPlan) (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (priorLog : RSPAttemptLog) (E : MBQCOriginalRosterBasis p R 0 ≃ B × R) (ψ φ : B → ℂ)
    (U : Matrix R T ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ cvqcPrivate14_Inputs p) (comp₁ : Fin z₁ ↪ cvqcPrivate14_Inputs p)
    (equator₂ : Fin e₂ ↪ cvqcPrivate14_Inputs p) (comp₂ : Fin z₂ ↪ cvqcPrivate14_Inputs p)
    (K : cvqcPrivate14_Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (L : cvqcPrivate14_Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (selected : A ↪ cvqcPrivate14_Rows p) (allowL : cvqcPrivate14_Labels e₁ z₁ → Prop) (allowR : cvqcPrivate14_Labels e₂ z₂ → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds p) →
      Path P (stop+1+mbqcPlanEdgeRounds p) (mbqcOriginalTerminalSizes p).sum →
      (A → ZMod 2 × ZMod 2) → cvqcPrivate14_Density P →ₗ[ℂ] (O → ℂ)) : O → ℂ :=
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds p
    let t := (mbqcOriginalTerminalSizes p).sum
    let clearL (j : T) (u : MBQCOriginalRosterBasis p R 0) := ψ (E u).1 * U (E u).2 j
    let clearR (j : T) (u : MBQCOriginalRosterBasis p R 0) := φ (E u).1 * U (E u).2 j
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p R (front.msgBound x) mode step
    let width (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let Frames := MBQCOriginalCopyChoices (fun _ => Bool) 0 e
    let Path₁ := Path P start e
    let Path₂ := Path P (start+e) t
    let left (a : Outcome bell) (i : I) ν := if allowL ν then responseKraus bell msg a * K ν i else 0
    let right (a : Outcome bell) (i : I) ν := if allowR ν then responseKraus bell msg a * L ν i else 0
    let G (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ (left a i) (clearL j)
    let H (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ (right a i) (clearR j)
    ∑ a : Outcome bell, if rspTagReplyAccepted r priorLog ((reply bell a).take cap) then
      ∑ i : I, ∑ j : T, ∑ edge : Path₁, ∑ terminal : Path₂, ∑ ν : cvqcPrivate14_Labels e₁ z₁, ∑ ω : cvqcPrivate14_Labels e₂ z₂,
        (Fintype.card Public : ℂ)⁻¹ • ∑ angles : Public,
          ∑ q : FutureUseMasks width 0 e, ∑ f : Frames, ∑ g : Frames,
            (Fintype.card (cvqcPrivate14_Rows p → ZMod 4) : ℂ)⁻¹ • ∑ τ : cvqcPrivate14_Rows p → ZMod 4,
              let record := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := front.msgBound x)
                edge terminal angles τ (fun _ => false) q
              record.selectedPairedOutput hCols (G a i j ν) (H a i j ω) f g selected aux (observe a edge terminal)
      else 0

/-- The authenticated Bell readout keeps the same positive observer
at every raw Bell, graph and terminal record. Its guarded long-key
mean is the literal paired Fourier expansion over these records. -/
theorem protocolNativeGraphSourceBellReadout_recordedMean {A O R B I T : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype I] [Fintype T]
    {e₁ z₁ e₂ z₂ : ℕ} (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (stop bits r : ℕ) [NeZero r] (decode : Str → Option O) (p : List MBQCCopyPlan)
    (hCols : ∀ i : Fin p.length, 0 < p[i].shape.columns)
    (w : cvqcPrivate14_Seed p → Str × Transcript) (log : cvqcPrivate14_Seed p → RSPAttemptLog) (priorLog : RSPAttemptLog)
    (E : MBQCOriginalRosterBasis p R 0 ≃ B × R) (ψ φ : B → ℂ) (U : Matrix R T ℂ) (aux : Matrix R R ℂ)
    (equator₁ : Fin e₁ ↪ cvqcPrivate14_Inputs p) (comp₁ : Fin z₁ ↪ cvqcPrivate14_Inputs p)
    (equator₂ : Fin e₂ ↪ cvqcPrivate14_Inputs p) (comp₂ : Fin z₂ ↪ cvqcPrivate14_Inputs p)
    (K : cvqcPrivate14_Labels e₁ z₁ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (L : cvqcPrivate14_Labels e₂ z₂ → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis p R 0) ℂ)
    (selected : A ↪ cvqcPrivate14_Rows p) (allow : cvqcPrivate14_Seed p → Prop) (allowL : cvqcPrivate14_Labels e₁ z₁ → Prop) (allowR : cvqcPrivate14_Labels e₂ z₂ → Prop) :
    let x := commonInput lam C
    let cap := V.msgBound x
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let e := mbqcPlanEdgeRounds p
    let t := (mbqcOriginalTerminalSizes p).sum
    let m := mbqcPlanVertices p
    let book (s : cvqcPrivate14_Seed p) := (mbqcOriginalRosterInputKeysEquiv p).symm s.1
    let labelL s := mbqcOriginalRosterSourceDescriptions equator₁ comp₁ (book s)
    let labelR s := mbqcOriginalRosterSourceDescriptions equator₂ comp₂ (book s)
    let originalNext (s : cvqcPrivate14_Seed p) := retainedNext p (rspMBQCKeyList (log s) m (mbqcKeyTape (w s).1 bits m))
      (mbqcMaskTape (w s).1 bits m) front x
    let clearL (j : T) (u : MBQCOriginalRosterBasis p R 0) := ψ (E u).1 * U (E u).2 j
    let clearR (j : T) (u : MBQCOriginalRosterBasis p R 0) := φ (E u).1 * U (E u).2 j
    let mode (i : Fin p.length) := p[i].choice.mode
    let step (k : ℕ) := nativePacketProverStep P (start+k)
    let D := mbqcOriginalRosterCuts p R (front.msgBound x) mode step
    let width (j : ℕ) := (D j).width
    let Public := MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e
    let Frames := MBQCOriginalCopyChoices (fun _ => Bool) 0 e
    let Path₁ := Path P start e
    let Path₂ := Path P (start+e) t
    let read (a : Outcome bell) (edge : Path₁) (terminal : Path₂) (s : cvqcPrivate14_Seed p) :=
      protocolNativeTargetCutOutput front prior V P lam C (w s).1 (front.rounds x)
        ((w s).2++[(msg,reply bell a)]++originalGraphSeedHistory P p front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)) decode
    ∀ (observe : Outcome bell → Path₁ → Path₂ → (A → ZMod 2 × ZMod 2) → cvqcPrivate14_Density P →ₗ[ℂ] (O → ℂ)),
    (∀ s, originalRSPGraphSeed p (log s) (w s).1 bits = s) →
    (∀ s, rspVerifierTagMessage r (log s) = rspVerifierTagMessage r priorLog) →
    (∀ s raw, rspTagReplyAccepted r (log s) raw = rspTagReplyAccepted r priorLog raw) →
    (∀ s, allowL (labelL s) ↔ allow s) → (∀ s, allowR (labelR s) ↔ allow s) →
    (∀ a edge terminal, rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true → ∀ s,
      validateCopies p 0 (List.ofFn s.1) (List.ofFn s.2) front x
        (originalGraphSeedHistory P p front x start edge terminal (List.ofFn s.1) (List.ofFn s.2)) = true →
      observe a edge terminal (mbqcOriginalRosterSeedTerminalPads P p R front x start hCols edge s ∘ selected) =
        read a edge terminal s) →
    (Fintype.card (cvqcPrivate14_Seed p) : ℂ)⁻¹ • (∑ s : cvqcPrivate14_Seed p, if allow s then
      fun o => protocolNativeGraphSourceBellReadout front prior V P lam C (w s).1 stop r (w s).2 (log s) decode o p
        (originalNext s) (originalRSPGraphSeed p (log s) (w s).1 bits) E ψ φ U aux (K (labelL s)) (L (labelR s)) else 0) =
    protocolNativeGraphOriginalRecordedOutput front P x stop cap r p hCols priorLog E ψ φ U aux
      equator₁ comp₁ equator₂ comp₂ K L selected allowL allowR observe := by
  intro x cap bell msg start e t m book labelL labelR originalNext clearL clearR mode step D width Public Frames Path₁ Path₂ read
    observe hSeed hMessage hAccepted hAllowL hAllowR hRead
  let left (a : Outcome bell) (i : I) ν := if allowL ν then responseKraus bell msg a * K ν i else 0
  let right (a : Outcome bell) (i : I) ν := if allowR ν then responseKraus bell msg a * L ν i else 0
  let G (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₁ comp₁ (left a i) (clearL j)
  let H (a : Outcome bell) (i : I) (j : T) := mbqcOriginalRosterSourceFourierSide equator₂ comp₂ (right a i) (clearR j)
  change _ =
    ∑ a : Outcome bell, if rspTagReplyAccepted r priorLog ((reply bell a).take cap) then
      ∑ i : I, ∑ j : T, ∑ edge : Path₁, ∑ terminal : Path₂, ∑ ν : cvqcPrivate14_Labels e₁ z₁, ∑ ω : cvqcPrivate14_Labels e₂ z₂,
        (Fintype.card Public : ℂ)⁻¹ • ∑ angles : Public,
          ∑ q : FutureUseMasks width 0 e, ∑ f : Frames, ∑ g : Frames,
            (Fintype.card (cvqcPrivate14_Rows p → ZMod 4) : ℂ)⁻¹ • ∑ τ : cvqcPrivate14_Rows p → ZMod 4,
              let record := MBQCOriginalRankedGraphRecord.ofLiteralPath (P := P) (p := p) (S := R) (cap := front.msgBound x)
                edge terminal angles τ (fun _ => false) q
              record.selectedPairedOutput hCols (G a i j ν) (H a i j ω) f g selected aux (observe a edge terminal)
      else 0
  funext o
  have hBell := protocolNativeGraphSourceBellReadout_seedAverage front prior V P lam C stop bits r decode o p
    w log priorLog E ψ φ U aux (fun s => K (labelL s)) (fun s => L (labelR s)) allow hSeed hMessage hAccepted
  simp only [Pi.smul_apply,Finset.sum_apply,ite_apply,Pi.zero_apply,smul_eq_mul]
  refine hBell.trans ?_
  refine Finset.sum_congr rfl fun a _ => ?_
  have hClass : rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take (V.msgBound (commonInput lam C))) =
      rspTagReplyAccepted r priorLog ((reply bell a).take cap) := rfl
  rw [hClass]
  by_cases ha : rspTagReplyAccepted r priorLog ((reply bell a).take cap) = true
  · simp only [if_pos ha]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun edge _ => Finset.sum_congr rfl fun terminal _ => ?_
    have hPath := originalGraphSeedFourier_guarded_onRecords (A := A) (O := O) P p R front x start hCols edge terminal aux
      (responseKraus bell msg a) equator₁ comp₁ equator₂ comp₂ (fun ν => K ν i) (fun ν => L ν i)
      (clearL j) (clearR j) selected (read a edge terminal) (observe a edge terminal) allow allowL allowR
      hAllowL hAllowR (hRead a edge terminal ha)
    simpa only [Pi.smul_apply,Finset.sum_apply,ite_apply,Pi.zero_apply,smul_eq_mul,read,originalGraphSeedHistory,
      G,H,left,right,clearL,clearR,labelL,labelR,book,D,width,Public,Frames,mode,step,cap,bell,msg,start,e,t,m,x] using congrFun hPath o
  · simp only [if_neg ha]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSeedObserverCoordinates


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 11800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open scoped Matrix Classical

noncomputable section

attribute [local irreducible] protocolNativeTargetCutOutput originalGraphSeedHistory
  mbqcOriginalRosterSeedTerminalPads NativeFixedTranscript.Path

private abbrev cvqcPrivate15_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)
private abbrev cvqcPrivate15_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The authenticated original graph continuation expressed directly
on the analytic seed index of each genuinely realizing source tape.
The original source and Bell transcript is retained at the literal cut. -/
theorem protocolNativeTargetCutOutput_graphSeedObserver_onSeed
    {A O Ref : Type*} [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (plans : List MBQCCopyPlan) (front prior V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (start bits : ℕ) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (edge : Path P start (mbqcPlanEdgeRounds plans))
    (terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (selected : A ↪ (Σ j : Fin plans.length, Fin plans[j].shape.rows))
    (w : cvqcPrivate15_Seed plans → Str × Transcript) (log : cvqcPrivate15_Seed plans → RSPAttemptLog)
    (bell : cvqcPrivate15_Seed plans → Str × Str) (decode : Str → Option O)
    (hSeed : ∀ i, originalRSPGraphSeed plans (log i) (w i).1 bits = i) :
    let x := commonInput lam C
    let m := mbqcPlanVertices plans
    let oldSeed i := originalRSPGraphSeed plans (log i) (w i).1 bits
    let keys i := rspMBQCKeyList (log i) m (mbqcKeyTape (w i).1 bits m)
    let mask i := mbqcMaskTape (w i).1 bits m
    let oldTail i := originalGraphSeedHistory P plans front x start edge terminal (keys i) (mask i)
    let tail (i : cvqcPrivate15_Seed plans) := originalGraphSeedHistory P plans front x start edge terminal (List.ofFn i.1) (List.ofFn i.2)
    let history i tail := (w i).2++[bell i]++tail
    let pad s := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols edge s ∘ selected
    let oldGuard i := validateCopies plans 0 (keys i) (mask i) front x (oldTail i) = true
    let guard i := validateCopies plans 0 (List.ofFn i.1) (List.ofFn i.2) front x (tail i) = true
    let read (i : cvqcPrivate15_Seed plans) (tail : Transcript) : cvqcPrivate15_Den P →ₗ[ℂ] (O → ℂ) :=
      protocolNativeTargetCutOutput front prior V P lam C (w i).1 (front.rounds x) (history i tail) decode
    let accepted i tail := (front.output (front.view x (w i).1 (history i tail))).isSome = true
    (∃ observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate15_Den P →ₗ[ℂ] (O → ℂ),
      (∀ table, observe table = 0 ∨ ∃ i, accepted i (oldTail i) ∧ pad (oldSeed i) = table ∧
        observe table = read i (oldTail i)) ∧
      ∀ i, oldGuard i → observe (pad (oldSeed i)) = read i (oldTail i)) →
    ∃ observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate15_Den P →ₗ[ℂ] (O → ℂ),
      (∀ table, observe table = 0 ∨ ∃ i, accepted i (tail i) ∧ pad i = table ∧
        observe table = read i (tail i)) ∧
      ∀ i, guard i → observe (pad i) = read i (tail i) := by
  intro x m oldSeed keys mask oldTail tail history pad oldGuard guard read accepted h
  exact originalGraphSeedObserver_reindex (I := cvqcPrivate15_Seed plans) (A := A) (O := O) (Ref := Ref)
    P plans front x start bits hCols edge terminal selected (fun i => (w i).1) log id read accepted hSeed h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceSpectatorReference


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay
open scoped Matrix Kronecker Classical ComplexOrder

noncomputable section

private abbrev cvqcPrivate16_Live (plans : List MBQCCopyPlan) := ∀ i, MBQCOriginalRosterCopyWords plans 0 i
private abbrev cvqcPrivate16_Unused (plans : List MBQCCopyPlan) (r : ℕ) := Qubits (r*r-mbqcPlanVertices plans)

private theorem cvqcPrivate16_liveReference_mean {I S : Type*} [Fintype I] (A : Type*) [Fintype A] [DecidableEq A]
    (c : ℝ) (Ω : I → Matrix S S ℂ) :
    (c : ℂ) • ∑ i, liveReference A (Ω i) = liveReference A (c • ∑ i, Ω i) := by
  have hSum : liveReference A (∑ i, Ω i) = ∑ i, liveReference A (Ω i) := by
    ext ⟨a,s⟩ ⟨b,t⟩
    simp only [liveReference,Matrix.kronecker_apply,Matrix.sum_apply,Finset.mul_sum]
  unfold liveReference at hSum ⊢
  rw [Matrix.kronecker_smul,hSum]
  rfl

/-- The sum over the physical Bell guard can use the pure original
spectator in each cell. Once its independent unused first replies
are averaged, the same complete source reference bounds the result. -/
theorem protocolNativeGraphSourceEntryCipher_bell_spectatorMean {I S : Type*} [Fintype I] [Fintype S]
    {n r : ℕ} [NeZero r] (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r)
    (step : Option (RoundStep n)) (cap : ℕ) (log : RSPAttemptLog) (conjugate : Bool)
    (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (K : Matrix (Qubits n) ((RSPTagVertex r → Bool) × S) ℂ)
    (spectator : I → Matrix (cvqcPrivate16_Unused plans r × S) (cvqcPrivate16_Unused plans r × S) ℂ)
    (hMean : (Fintype.card I : ℝ)⁻¹ • ∑ i, spectator i = liveReference (cvqcPrivate16_Unused plans r) Ω) :
    let coeff := protocolNativeGraphSourceEntryCipher plans hSize conjugate q count bound K
    let Ξ (i : I) := if conjugate then (spectator i).map star else spectator i
    let msg := (rspVerifierTagMessage r log).take cap
    (Fintype.card I : ℝ)⁻¹ * (∑ i, ∑ a : Outcome step,
      if rspTagReplyAccepted r log ((reply step a).take cap) then
        refMass (liveReference (cvqcPrivate16_Live plans) (Ξ i)) (responseKraus step msg a * coeff) else 0) ≤
      refMass (liveReference (RSPTagVertex r → Bool) Ω) K := by
  intro coeff Ξ msg
  let c := (Fintype.card I : ℝ)⁻¹
  let Ω' := if conjugate then Ω.map star else Ω
  let G (a : Outcome step) := responseKraus step msg a * coeff
  let pass (a : Outcome step) := rspTagReplyAccepted r log ((reply step a).take cap)
  have hMix : c • ∑ i, Ξ i = liveReference (cvqcPrivate16_Unused plans r) Ω' := by
    cases conjugate
    · exact hMean
    · have h := congrArg (fun X : Matrix (cvqcPrivate16_Unused plans r × S) (cvqcPrivate16_Unused plans r × S) ℂ => X.map star) hMean
      change c • ∑ i, (spectator i).map star = liveReference (cvqcPrivate16_Unused plans r) (Ω.map star)
      rw [liveReference_mapStar] at h
      change (((c : ℂ) • ∑ i, spectator i)).map star = _ at h
      rw [nativeMatrix_mapStar_smul,nativeMatrix_mapStar_sum] at h
      rw [show star (c : ℂ) = (c : ℂ) from Complex.conj_ofReal c] at h
      exact h
  have hEach (a : Outcome step) :
      c * (∑ i, if pass a then refMass (liveReference (cvqcPrivate16_Live plans) (Ξ i)) (G a) else 0) =
        if pass a then refMass (liveReference (cvqcPrivate16_Live plans) (liveReference (cvqcPrivate16_Unused plans r) Ω')) (G a) else 0 := by
    cases h : pass a
    · simp
    · simp only [if_true]
      rw [← refMass_sum,← refMass_realScale,cvqcPrivate16_liveReference_mean (cvqcPrivate16_Live plans) c Ξ,hMix]
  change c * (∑ i, ∑ a, if pass a then refMass (liveReference (cvqcPrivate16_Live plans) (Ξ i)) (G a) else 0) ≤ _
  rw [Finset.sum_comm,Finset.mul_sum]
  simp only [hEach]
  exact protocolNativeGraphSourceEntryCipher_bell_reference plans hSize step cap log conjugate q hCount Ω hΩ K

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalGraphObserver


set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord
open TriorthogonalCCZ
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationFrontSetup NativeFixedTranscript.Path
  protocolPreparationJobs commonInput originalGraphSeedHistory protocolNativeTargetCutOutput

private theorem cvqcPrivate17_originalGraphSeedHistory_length (P : Prover) (plans : List MBQCCopyPlan) (V : ClassicalVerifier)
    (x : Str) (start : ℕ) (a : Path P start (mbqcPlanEdgeRounds plans))
    (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
    (keys : List Key) (mask : Str) :
    (originalGraphSeedHistory P plans V x start a b keys mask).length =
      mbqcPlanEdgeRounds plans+(mbqcOriginalTerminalSizes plans).sum := by
  unfold originalGraphSeedHistory
  simp only [adaptiveResourceHistory_length,List.length_nil,zero_add]

private abbrev cvqcPrivate17_OriginalGraphObserverClaim
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (w : I → Str × Transcript) (later : I → Str) (log : I → RSPAttemptLog) (bell : I → Str × Str)
    (decode : Str → Option O) (Ref : Type*) [Fintype Ref] [DecidableEq Ref]
    {base ambient gates reports : ℕ} {recorded : List Str} : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let c := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π : Equiv.Perm (Fin (3*7^v)) := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let _ : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start : ℕ := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let e : ℕ := mbqcPlanEdgeRounds plans
    let t : ℕ := (mbqcOriginalTerminalSizes plans).sum
    let m := mbqcPlanVertices plans
    let seed (i : I) := originalRSPGraphSeed plans (log i) (w i).1 bits
    let before (i : I) := (w i).2++[bell i]
    let keys (i : I) := rspMBQCKeyList (log i) m (mbqcKeyTape (w i).1 bits m)
    let mask (i : I) := mbqcMaskTape (w i).1 bits m
    ∀ (R : FourRosterReplay v d c base ambient start gates reports π jobs tapes recorded)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (a : Path P start (mbqcPlanEdgeRounds plans))
      (b : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum),
    let tail (i : I) : Transcript := originalGraphSeedHistory P plans front x start a b (keys i) (mask i)
    let history i := before i++tail i
    let read (i : I) : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) := protocolNativeTargetCutOutput front prior V P lam C (w i).1 (front.rounds x) (history i) decode
    let pad (i : I) := mbqcOriginalRosterSeedTerminalPads P plans Ref front x start hCols a (seed i) ∘ R.originalRosterTerminalByLeaf
    (∀ i, (w i).1.drop boundary = referenceTape.drop boundary) →
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) (later i) (log i) (w i)) →
    (∀ i, p.modes.length ≤ (log i).retained.length) →
    (∀ i, rspAttemptChecks p.calibration p.defect p.modes.length (log i) = true) →
    (∀ i, rspTagReplyAccepted p.side (log i) ((bell i).2.take (V.msgBound x)) = true) →
    ∃ observer : ((Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)) → ZMod 2 × ZMod 2) →
        Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ),
      (∀ table, observer table = 0 ∨ ∃ i, (front.output (front.view x (w i).1 (history i))).isSome = true ∧
        pad i = table ∧ observer table = read i) ∧
      ∀ i, validateCopies plans 0 (keys i) (mask i) front x (tail i) = true → observer (pad i) = read i

/-- The actual downstream verifier after the original accepted graph
has one linear observer on each selected pad table. The source and Bell
proofs select genuine original witnesses, and every original raw response
remains on its literal readout branch. -/
theorem protocolNativeTargetCutOutput_originalGraphObserver
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (w : I → Str × Transcript) (later : I → Str) (log : I → RSPAttemptLog) (bell : I → Str × Str)
    (decode : Str → Option O) (Ref : Type*) [Fintype Ref] [DecidableEq Ref]
    {base ambient gates reports : ℕ} {recorded : List Str} :
    cvqcPrivate17_OriginalGraphObserverClaim (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (offset := offset) (family := family) P lam C referenceTape w later log bell decode Ref
      (base := base) (ambient := ambient) (gates := gates) (reports := reports) (recorded := recorded) := by
  unfold cvqcPrivate17_OriginalGraphObserverClaim
  intro x μ v d c boundary π jobs tapes plans p inst N start bits e t m seed before keys mask R hCols a b
    tail history read pad hSame hWitness hKeep hScore hBell
  let path : Path P start (e+t) := appendPath P start e t a b
  let _ : NeZero p.side := inst
  have hCompiled (i : I) : plans = protocolRosterPlansFromTape lam C boundary (w i).1 :=
    protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary referenceTape (w i).1 le_rfl (hSame i).symm
  have hGuard (i : I) : front.rounds x = start+(e+t) ∧
      ((front.output (front.view x (w i).1 (history i))).isSome = true ↔
        validateCopies plans 0 (keys i) (mask i) front x (tail i) = true) := by
    have h := protocolNativeOriginalGraphGuard_onPlans hFront hCap hNextFront P lam C (w i).1 (later i)
      (w i).2 (log i) (bell i) plans (hCompiled i) (hWitness i) (hKeep i) (hScore i) (hBell i)
    refine ⟨h.1,?_⟩
    simpa only [history,before,tail,originalGraphSeedHistory,path] using h.2 path
  have hLen (i : I) : (history i).length = front.rounds x := by
    have hBefore : (before i).length = start := by
      simp only [before,List.length_append,List.length_singleton,(hWitness i).1,start,N]
    have hTail : (tail i).length = e+t := cvqcPrivate17_originalGraphSeedHistory_length P plans front x start a b (keys i) (mask i)
    calc
      (history i).length = (before i).length + (tail i).length := List.length_append
      _ = start+(e+t) := congrArg₂ Nat.add hBefore hTail
      _ = front.rounds x := (hGuard i).1.symm
  refine protocolNativeTargetCutOutput_graphSeedObserver hCap P lam C boundary referenceTape p w later log bell decode
    Ref R hCols a b hSame hWitness (fun i => (hGuard i).2.mpr) ?_
  intro i j hI hJ hWords
  exact protocolNativeTargetCutOutput_of_commonSelectedTerminalKeys hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hCap hClocks hNextPrior hAcceptPrior P decode lam C referenceTape (w i).1 (w j).1 (history i) (history j)
    (hLen i) (hLen j) hI hJ (hSame i) (hSame j) hWords

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphBellObserver


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 14600

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RSPMBQCSharedReplay MBQCPadWord TriorthogonalCCZ
open Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationFrontSetup
  protocolNativeTargetCutOutput NativeFixedTranscript.Path

private abbrev cvqcPrivate19_Seed (plans : List MBQCCopyPlan) :=
  (Fin (mbqcPlanVertices plans) → Key) × (Fin (mbqcPlanVertices plans) → Bool)

set_option linter.defProp false in
/-- At one accepted original Bell reply and fixed raw graph and terminal
paths, the actual seed witnesses read through one selected-pad observer.
The result type is inferred from the original readout on the analytic seed. -/
def protocolNativeGraphSourceBellReadout_rawObserver {O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hCap : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextFront : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str) (priorLog : RSPAttemptLog) (decode : Str → Option O)
    {base ambient gates reports : ℕ} {recorded : List Str} :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let d := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let c := protocolCoinPrecision μ
    let boundary := (offset x).length
    let π : Equiv.Perm (Fin (3*7^v)) := protocolPrivatePermutation lam C boundary referenceTape
    let jobs := protocolPreparationJobs lam C
    let tapes := protocolPreparationRunTapes lam C boundary referenceTape
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    letI : NeZero p.side := ⟨(protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length plans).2.2.2.1.ne'⟩
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    fun (R : FourRosterReplay v d c base ambient start gates reports π jobs tapes recorded)
      (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
      (edge : Path P start (mbqcPlanEdgeRounds plans))
      (terminal : Path P (start+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum)
      (w : cvqcPrivate19_Seed plans → Str × Transcript) (log : cvqcPrivate19_Seed plans → RSPAttemptLog) (bell : Str × Str)
      (hFamily : ∀ s, ProtocolSourceLogRealized S p (V.msgBound x) ((w s).1.drop bits) (log s) (w s) ∧
        (w s).1.drop boundary = referenceTape.drop boundary ∧
        protocolRosterPlansFromTape lam C boundary (w s).1 = plans ∧
        originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
        rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog ∧
        ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw)
      (hBell : rspTagReplyAccepted p.side priorLog (bell.2.take (V.msgBound x)) = true) =>
      have hSeed (s : cvqcPrivate19_Seed plans) : originalRSPGraphSeed plans (log s) (w s).1 bits = s := (hFamily s).2.2.2.1
      have hBellSeed (s : cvqcPrivate19_Seed plans) : rspTagReplyAccepted p.side (log s) (bell.2.take (V.msgBound x)) = true :=
        ((hFamily s).2.2.2.2.2.2.2 _).trans hBell
      let hOld := protocolNativeTargetCutOutput_originalGraphObserver hFront hAuth hLayout hRun hFour hCCZ hTarget
        hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior (I := cvqcPrivate19_Seed plans) P lam C referenceTape
        w (fun s => (w s).1.drop bits) log (fun _ => bell) decode Ref R hCols edge terminal
        (fun s => (hFamily s).2.1) (fun s => (hFamily s).1) (fun s => (hFamily s).2.2.2.2.1)
        (fun s => (hFamily s).2.2.2.2.2.1) hBellSeed
      protocolNativeTargetCutOutput_graphSeedObserver_onSeed (Ref := Ref)
        P plans front prior V lam C start bits hCols edge terminal R.originalRosterTerminalByLeaf w log (fun _ => bell) decode hSeed hOld

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphSourceFourierSpectator


set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 13400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation RSPMBQCSharedReplay CCZInjection
open scoped Matrix Classical ComplexOrder

noncomputable section

private abbrev cvqcPrivate20_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate20_Vertices (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev cvqcPrivate20_Labels (x z : ℕ) := (Fin x → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate20_Live (plans : List MBQCCopyPlan) := ∀ i, MBQCOriginalRosterCopyWords plans 0 i
private abbrev cvqcPrivate20_Unused (plans : List MBQCCopyPlan) (r : ℕ) (S : Type*) := Qubits (r*r-mbqcPlanVertices plans) × S

/-- The Fourier reference calculation can retain the original pure
spectator until the unused first replies are summed. Each raw Bell and
graph branch uses the same physical prover and its actual normalized
source coefficient. The public graph choices may depend on the spectator. -/
theorem protocolNativeGraphSourceFourier_spectatorMean_reference {A I S : Type*}
    [Fintype A] [Fintype I] [Fintype S] {r x z : ℕ} [NeZero r]
    (P : Prover) (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ r*r) (bellRound cap : ℕ)
    (log : RSPAttemptLog) (conjugate : Bool) (q : RSPTagVertex r → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (Ω : Matrix S S ℂ) (hΩ : Ω.PosSemidef)
    (spectator : I → Matrix (cvqcPrivate20_Unused plans r S) (cvqcPrivate20_Unused plans r S) ℂ)
    (hMean : (Fintype.card I : ℝ)⁻¹ • ∑ i, spectator i = liveReference (Qubits (r*r-mbqcPlanVertices plans)) Ω)
    (K : cvqcPrivate20_Labels x z → Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ)
    (hCols : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (equator : Fin x ↪ cvqcPrivate20_Vertices plans) (comp : Fin z ↪ cvqcPrivate20_Vertices plans) (selected : A ↪ cvqcPrivate20_Rows plans) :
    let bell := P.steps[bellRound]?
    let start := bellRound+1
    let e := mbqcPlanEdgeRounds plans
    let step (j : ℕ) := nativePacketProverStep P (start+j)
    let D := mbqcOriginalRosterCuts plans (cvqcPrivate20_Unused plans r S) cap mode step
    let m (j : ℕ) := (D j).width
    let R (j : ℕ) := Qubits (step j).outW.length
    let U := {i : cvqcPrivate20_Rows plans // i ∉ Set.range selected}
    let _ : DecidableEq U := Classical.decEq _
    let _ : Fintype U := Fintype.ofFinite _
    ∀ (angles : I → Outcome bell → MBQCOriginalCopyChoices (fun j => (D j).Angle) 0 e)
      (decoded : I → Outcome bell → ∀ j, NativeMeasuredWord (m j))
      (b : I → Outcome bell → MBQCOriginalCopyChoices (fun _ => Bool) 0 e)
      (ψ : I → Outcome bell → MBQCOriginalRosterBasis plans (cvqcPrivate20_Unused plans r S) 0 → ℂ)
      (τ : I → Outcome bell → cvqcPrivate20_Rows plans → ZMod 4),
    let Ξ (i : I) := if conjugate then (spectator i).map star else spectator i
    let source a w := responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
      protocolNativeGraphSourceEntryCipher plans hSize conjugate q count bound (K w)
    let side i a := mbqcOriginalRosterSourceFourierSide equator comp (source a) (ψ i a)
    let G i a ν := mbqcOriginalPreparationSelectedOperator P plans cap start hCols mode (angles i a) (decoded i a)
      (b i a) (side i a ν) selected (τ i a)
    (Fintype.card I : ℝ)⁻¹ * (∑ i, ∑ a : Outcome bell, if rspTagReplyAccepted r log ((reply bell a).take cap) then
      ∑ ν : cvqcPrivate20_Labels x z, ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
        ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
          ∑ d : U → Bool, refMass (liveReference (A → Bool) (Ξ i)) (G i a ν p tail d)
      else 0) ≤
      (Fintype.card (cvqcPrivate20_Labels x z) : ℝ)⁻¹ * ∑ w, refMass (liveReference (RSPTagVertex r → Bool) Ω) (K w) := by
  intro bell start e step D m R U _ _ angles decoded b ψ τ Ξ source side G
  let c := (Fintype.card (cvqcPrivate20_Labels x z) : ℝ)⁻¹
  let d := (Fintype.card I : ℝ)⁻¹
  let pass (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap)
  let mass (i : I) (a : Outcome bell) (w : cvqcPrivate20_Labels x z) := refMass (liveReference (cvqcPrivate20_Live plans) (Ξ i)) (source a w)
  have hEach (i : I) (a : Outcome bell) :
      (∑ ν : cvqcPrivate20_Labels x z, ∑ p : mbqcOriginalCoherentCipherHistory R m 0 e,
        ∑ tail : Path P (start+e) (mbqcOriginalTerminalSizes plans).sum,
          ∑ j : U → Bool, refMass (liveReference (A → Bool) (Ξ i)) (G i a ν p tail j)) =
      c * ∑ w, mass i a w :=
    mbqcOriginalPreparationSelectedOperator_sourceReference P plans cap start hCols mode (angles i a) (decoded i a)
      (b i a) equator comp (source a) (ψ i a) selected (τ i a) (Ξ i)
  let M (i : I) (a : Outcome bell) (w : cvqcPrivate20_Labels x z) := if pass a then mass i a w else 0
  have hPull (i : I) (a : Outcome bell) : (if pass a then c * ∑ w, mass i a w else 0) = c * ∑ w, M i a w := by
    cases h : pass a <;> simp [h,M]
  simp only [hEach]
  change d * (∑ i, ∑ a, if pass a then c * ∑ w, mass i a w else 0) ≤ _
  simp only [hPull,← Finset.mul_sum]
  have hReorder : (∑ i, ∑ a, ∑ w, M i a w) = ∑ w, ∑ i, ∑ a, M i a w := by
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Outcome bell))) (t := Finset.univ (α := cvqcPrivate20_Labels x z))]
    exact Finset.sum_comm
  rw [hReorder,← mul_assoc,mul_comm d c,mul_assoc,Finset.mul_sum (s := Finset.univ) (a := d)]
  apply mul_le_mul_of_nonneg_left _ (by unfold c; positivity)
  exact Finset.sum_le_sum fun w _ => protocolNativeGraphSourceEntryCipher_bell_spectatorMean plans hSize bell cap log
    conjugate q hCount Ω hΩ (K w) spectator hMean

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCentered


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open scoped Classical

noncomputable section

private abbrev cvqcPrivate21_Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev cvqcPrivate21_Depth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
private abbrev cvqcPrivate21_Copies (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate21_Jobs lam C) :=
  (protocolPreparationJobs lam C)[j].copies (cvqcPrivate21_Depth lam C)
private abbrev cvqcPrivate21_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev cvqcPrivate21_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

/-- Average the weighted physical graph continuations over the exact original ranked tape and all raw records. -/
def originalRankedGraphPositiveMean {R : Type*} [Fintype R] (lam : ℕ) (C : TargetCircuit)
    (row : cvqcPrivate21_Roster lam C → R → cvqcPrivate21_Output lam C → ℂ) (weight : R → ℝ)
    (keep : cvqcPrivate21_Roster lam C → R → Bool) : cvqcPrivate21_Output lam C → ℂ :=
  (Fintype.card (cvqcPrivate21_Roster lam C) : ℂ)⁻¹ • ∑ x : cvqcPrivate21_Roster lam C, ∑ r : R,
    if keep x r then (weight r : ℂ) • row x r else 0

/-- A raw ranked record lies in the preparation exception exactly when one original job has high graph weight. -/
def originalRankedGraphPositiveHigh {R : Type*} {lam : ℕ} {C : TargetCircuit}
    (high : cvqcPrivate21_Jobs lam C → cvqcPrivate21_Roster lam C → R → Bool) (x : cvqcPrivate21_Roster lam C) (r : R) : Bool :=
  decide (∃ j, high j x r = true)

/-- Combine the actual ranked graph exception and the original low accepted continuation against the same compiled output law. -/
theorem originalRankedGraphPositive_centered {R : Type*} [Fintype R] (lam : ℕ) (C : TargetCircuit)
    (row : cvqcPrivate21_Roster lam C → R → cvqcPrivate21_Output lam C → ℂ) (weight : R → ℝ)
    (high : cvqcPrivate21_Jobs lam C → cvqcPrivate21_Roster lam C → R → Bool)
    (J M distance : ℕ) (h mass : ℝ) :
    let ideal (z : cvqcPrivate21_Output lam C) := ((compiledTargetCircuit lam C).outputDist z : ℂ)
    let graphHigh := originalRankedGraphPositiveMean lam C row weight (originalRankedGraphPositiveHigh high)
    let graphLow := originalRankedGraphPositiveMean lam C row weight (fun x r => !(originalRankedGraphPositiveHigh high x r))
    let Y := originalRankedGraphPositiveMean lam C row weight (fun _ _ => true)
    acceptedL1 graphHigh ≤ (2*J*Real.exp (-h/16))*mass →
    acceptedL1 (centerAccepted ideal graphLow) ≤ 2*nativeFactorizableError 0 M distance h*mass →
    acceptedL1 (centerAccepted ideal Y) ≤ 2*nativeFactorizableError J M distance h*mass := by
  intro ideal graphHigh graphLow Y hHigh hLow
  let keep := originalRankedGraphPositiveHigh high
  have hY : Y = graphHigh+graphLow := by
    have hSplit (x : cvqcPrivate21_Roster lam C) (r : R) :
        (weight r : ℂ) • row x r =
          (if keep x r then (weight r : ℂ) • row x r else 0) +
          (if !keep x r then (weight r : ℂ) • row x r else 0) := by
      cases keep x r <;> simp
    simp only [Y,graphHigh,graphLow,originalRankedGraphPositiveMean,if_true,← smul_add,← Finset.sum_add_distrib]
    apply congrArg ((Fintype.card (cvqcPrivate21_Roster lam C) : ℂ)⁻¹ • ·)
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun r _ => hSplit x r
  let c := compiledTargetCircuit lam C
  have hExceptional := originalAcceptedGraphHigh_center_le c.outputDist c.outputDist_nonneg c.sum_outputDist graphHigh
  rw [hY,map_add]
  have hTriangle : acceptedL1 (centerAccepted ideal graphHigh + centerAccepted ideal graphLow) ≤
      acceptedL1 (centerAccepted ideal graphHigh) + acceptedL1 (centerAccepted ideal graphLow) := by
    unfold acceptedL1
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ => norm_add_le _ _
  calc
    _ ≤ 2*((2*J*Real.exp (-h/16))*mass) + 2*nativeFactorizableError 0 M distance h*mass :=
      hTriangle.trans (add_le_add (hExceptional.trans (mul_le_mul_of_nonneg_left hHigh (by norm_num))) hLow)
    _ = _ := by unfold nativeFactorizableError; ring

/-- Charge the preparation exception through the real independent rank and color fields of each original job. -/
theorem originalRankedGraphPositive_centered_of_jobFibers {R : Type*} [Fintype R] (lam : ℕ) (C : TargetCircuit)
    (row : cvqcPrivate21_Roster lam C → R → cvqcPrivate21_Output lam C → ℂ) (weight : R → ℝ) (hWeight : ∀ r, 0 ≤ weight r)
    (hRow : ∀ x r z, row x r z = ((row x r z).re : ℂ) ∧ 0 ≤ (row x r z).re)
    (high : cvqcPrivate21_Jobs lam C → cvqcPrivate21_Roster lam C → R → Bool)
    (J M distance : ℕ) (h mass : ℝ)
    (bound : (j : cvqcPrivate21_Jobs lam C) → OriginalRankedJobBackground lam C j → ℝ)
    (hTotal : (∑ j : cvqcPrivate21_Jobs lam C,
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℝ)⁻¹ * ∑ bg, bound j bg) ≤
      (2*J*Real.exp (-h/16))*mass) :
    let one (j : cvqcPrivate21_Jobs lam C) (bg : OriginalRankedJobBackground lam C j) :=
      ∑ r : R, ((cvqcPrivate21_Copies lam C j).factorial : ℂ)⁻¹ •
        ∑ k : Equiv.Perm (Fin (cvqcPrivate21_Copies lam C j)), ((2 : ℂ)^(cvqcPrivate21_Copies lam C j))⁻¹ •
          ∑ c : Qubits (cvqcPrivate21_Copies lam C j),
            let x := (originalRankedJobFiber lam C j).symm (bg,k,c)
            if high j x r then (weight r : ℂ) • row x r else 0
    let ideal (z : cvqcPrivate21_Output lam C) := ((compiledTargetCircuit lam C).outputDist z : ℂ)
    let graphLow := originalRankedGraphPositiveMean lam C row weight (fun x r => !(originalRankedGraphPositiveHigh high x r))
    let Y := originalRankedGraphPositiveMean lam C row weight (fun _ _ => true)
    (∀ j bg, acceptedL1 (one j bg) ≤ bound j bg) →
    acceptedL1 (centerAccepted ideal graphLow) ≤ 2*nativeFactorizableError 0 M distance h*mass →
    acceptedL1 (centerAccepted ideal Y) ≤ 2*nativeFactorizableError J M distance h*mass := by
  intro one ideal graphLow Y hOne hLow
  have hUnion := originalAcceptedGraphHigh_fullRoster_le lam C row weight hWeight hRow high bound hOne
  apply originalRankedGraphPositive_centered lam C row weight high J M distance h mass _ hLow
  have hHigh := hUnion.trans hTotal
  simpa only [originalRankedGraphPositiveMean,originalRankedGraphPositiveHigh,decide_eq_true_eq] using hHigh

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLiteralHigh


set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 13900

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation RSPMBQCSharedReplay
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate22_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate22_Live (p : List MBQCCopyPlan) := ∀ i : Fin p.length, MBQCOriginalRosterCopyWords p 0 i
private abbrev cvqcPrivate22_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- Discharge the positive observer hypothesis directly from the
literal graph seed observer's authentic tape and history witnesses. -/
theorem protocolNativeSelectedGraphObserver_ofWitness {A O I : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O)
    (tape : I → Str) (history : I → Transcript)
    (observe : (A → ZMod 2 × ZMod 2) → cvqcPrivate22_Den P →ₗ[ℂ] (O → ℂ))
    (h : ∀ a, observe a = 0 ∨ ∃ i, observe a = protocolNativeTargetCutOutput front prior V P lam C
      (tape i) (front.rounds (commonInput lam C)) (history i) decode) :
    ProtocolNativeSelectedGraphObserver front prior V P lam C decode observe := by
  intro a
  rcases h a with ha | ⟨i,ha⟩
  · exact Or.inl ha
  · exact Or.inr ⟨tape i,history i,ha⟩

private theorem cvqcPrivate22_finiteRecordPaths_reindex {P : Prover} {p : List MBQCCopyPlan} {S : Type*}
    [Fintype S] [DecidableEq S] {cap start : ℕ} {Y : Type*} [AddCommMonoid Y]
    (r : MBQCOriginalRankedGraphRecord P p S cap start)
    (val : r.Hist → r.Tail → Y) :
    (∑ f : r.Hist, ∑ t : r.Tail, val f t) =
      ∑ a : Path P start r.count, ∑ q : FutureUseMasks r.width 0 r.count, ∑ t : r.Tail,
        val (r.literalHistoryEquiv (a,q)) t := by
  rw [← r.literalHistoryEquiv.sum_comp (fun f => ∑ t : r.Tail, val f t),Fintype.sum_prod_type]

/-- The diagonal of the guarded original Fourier rows on the high
graph event is bounded after the literal selected-pad observer. The
index order is the actual raw graph path, its complete Pauli tape,
and its terminal response, as in the guarded seed expansion. -/
theorem originalRankedPreparationGraphHighAccepted_onPaths {A O S : Type*}
    [Fintype A] [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S] {K : ℕ}
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (decode : Str → Option O) (cap start : ℕ)
    (kind : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (baseRank : Equiv.Perm (Fin (kind.copies ell))) (baseColors : Fin (kind.copies ell) → Bool)
    (marks : Finset (Fin K)) (η : S → ℂ) (hη : bornWeight η = 1) (aux : Matrix S S ℂ) (threshold : ℕ) :
    let m := kind.copies ell
    let plans := originalRankedPreparationPlans kind v ell bits π before after order
    let base := plans baseRank baseColors
    let address := originalRankedPreparationCopy kind v ell bits π before after order baseRank baseColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry kind v ell bits π before after order baseRank r baseColors c
    ∀ (record : MBQCOriginalRankedGraphRecord P base S cap start)
      (u : MBQCOriginalRosterCoherentSide P.n base S 0)
      (w : ∀ r c, MBQCOriginalRosterCoherentSide P.n (plans r c) S 0)
      (selected : ∀ r c, A ↪ cvqcPrivate22_Rows (plans r c))
      (columns : ∀ r c, ∀ i : Fin (plans r c).length, 0 < (plans r c)[i].shape.columns)
      (active : Equiv.Perm (Fin m) → (Fin m → Bool) → Prop) [DecidablePred (Function.uncurry active)]
      (observe : Path P start record.count → FutureUseMasks record.width 0 record.count → record.Tail →
        Equiv.Perm (Fin m) → (Fin m → Bool) → (A → ZMod 2 × ZMod 2) → cvqcPrivate22_Den P →ₗ[ℂ] (O → ℂ)),
    (∀ a q t r c, active r c → ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observe a q t r c)) →
    (∀ r c, active r c → u.cipher = (w r c).cipher.submatrix id (mbqcOriginalRosterGeometryBasis (geom r c) S 0)) →
    (∀ r c, active r c → mbqcOriginalRosterGeometryCharacters (geom r c) 0 u.charge = (w r c).charge) →
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let support (a : Path P start record.count) (q : FutureUseMasks record.width 0 record.count) :=
      originalRankedPreparationDetectedSupport base address marks (record.onPath a q record.terminal).pauli
    let output (a : Path P start record.count) (q : FutureUseMasks record.width 0 record.count) (t : record.Tail)
        (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      if active r c then
        let actual := (record.onPath a q t).transport (geom r c)
        actual.selectedPairedOutput (columns r c) (w r c) (w r c) actual.frames actual.frames
          (selected r c) aux (observe a q t r c)
      else 0
    let exceptional := ∑ a : Path P start record.count, ∑ q : FutureUseMasks record.width 0 record.count,
      ∑ t : record.Tail, if threshold ≤ (support a q).card then
        (m.factorial : ℂ)⁻¹ • (∑ r, ((2 : ℂ)^m)⁻¹ • ∑ c, output a q t r c) else 0
    acceptedL1 exceptional ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (cvqcPrivate22_Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher := by
  intro m plans base address geom record u w selected columns active _ observe hObserve hCipher hCharge hClear hTouched
    support output exceptional
  let E := record.literalHistoryEquiv
  let observer (f : record.Hist) (t : record.Tail) := observe (E.symm f).1 (E.symm f).2 t
  have hPhysical (f : record.Hist) (t : record.Tail) (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) (ha : active r c) :
      ProtocolNativeSelectedGraphObserver front prior V P lam C decode (observer f t r c) :=
    hObserve (E.symm f).1 (E.symm f).2 t r c ha
  let value (f : record.Hist) (t : record.Tail) :=
    if threshold ≤ (originalRankedPreparationDetectedSupport base address marks
      (record.onHistory f record.terminal).pauli).card then
      (m.factorial : ℂ)⁻¹ • ∑ r, ((2 : ℂ)^m)⁻¹ • ∑ c,
        if active r c then ((record.onHistory f t).transport (geom r c)).selectedPositiveOutput
          (columns r c) (w r c) (selected r c) aux (observer f t r c) else 0
    else 0
  have hHigh : acceptedL1 (∑ f : record.Hist, ∑ t : record.Tail, value f t) ≤
      (3/4 : ℝ)^threshold * refMass (liveReference (cvqcPrivate22_Live base) (amplitudeDensity (aux *ᵥ η))) u.cipher :=
    originalRankedPreparationGraphHighAccepted_le front prior V P lam C decode cap start kind v ell bits π before after order
      baseRank baseColors marks η hη aux threshold record u w selected columns active observer hPhysical hCipher hCharge hClear hTouched
  have hEq : (∑ f : record.Hist, ∑ t : record.Tail, value f t) = exceptional := by
    rw [cvqcPrivate22_finiteRecordPaths_reindex]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun t _ => ?_
    unfold value support output
    have hObs : observer (record.literalHistoryEquiv (a,q)) t = observe a q t := by
      change observe (E.symm (E (a,q))).1 (E.symm (E (a,q))).2 t = _
      rw [Equiv.symm_apply_apply]
    change (if threshold ≤ (support a q).card then _ else _) = _
    simp only [hObs,MBQCOriginalRankedGraphRecord.selectedPairedOutput_diag]
    rfl
  exact (congrArg acceptedL1 hEq).symm.le.trans hHigh

end

end QSampVerif.HNTest.NativeMeasurement

end


