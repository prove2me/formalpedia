-- Prove2me | Definitions.hex_67.hex_12.Def_CVQC_ProtocolGroupedBellEffects
-- name    : CVQC_ProtocolGroupedBellEffects
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T02:54:40.544618+00:00
-- url     : https://prove2.me/theorems/671266d3-3155-50d6-b433-cc335adf549d
-- title:
--   Grouped Bell effects and acceptance guards
-- statement:
--   These lemmas express the protocol's grouped observable as the literal Bell reply instrument with its actual score and acceptance guard. They identify the native terminal effect for each realized source record and show that rejection contributes zero.
--
--   Formal sources
--
--   - [Lem_QSampVerif_ProtocolGroupedBellSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGroupedBellSuffix.lean)
--   - [Lem_QSampVerif_ProtocolGroupedBellGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGroupedBellGuard.lean)
--   - [Lem_QSampVerif_ProtocolNativeSourceGuardedTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceGuardedTail.lean)
--   - [Lem_QSampVerif_ProtocolNativeSourceTerminalEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeSourceTerminalEffect.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolGroupedBellSuffix.lean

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
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGroupedBellSuffix


set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 9900

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- The grouped observable has the literal fixed Bell reply instrument
and original accepted adaptive suffix. The prefix reconstruction tape
is only a witness for the grouped log, not an input to the physical
Bell command. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_fixed_bell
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
    (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (log : RSPAttemptLog) (width : ℕ) (ψ : QState P.n)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hWidth : ∀ tr : Transcript, tr.length = V.rounds (commonInput lam C) → ∀ s,
      V.output (V.view (commonInput lam C) tape tr) = some s → s.length = width) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let remain := V.rounds x-(stop+1)
    let msg := (rspFixedBellRequest p.calibration p.modes.length p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape)).take (V.msgBound x)
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun o => D.accept (some (nativeOutputBits width o))) later log * Matrix.vecMulVec ψ (star ψ)).trace.re =
      if rspAttemptChecks p.calibration p.defect p.modes.length log then ∑ raw : Outcome P.steps[stop]?,
        let φ := response P.steps[stop]? msg ψ raw
        let before := history++[(msg,reply P.steps[stop]? raw)]
        acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape (stop+1) remain before
          (Matrix.vecMulVec φ (star φ)) z).re)
      else 0 := by
  intro x plans p N stop remain msg hReal
  let side : NeZero p.side := ⟨(hFront lam C tape).2.2.2.1.2.2.2.1.ne'⟩
  have hClock : front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := (hFront lam C tape).2.2.2.2.2.2.1
  have hStop : stop+1 ≤ V.rounds x := by change front.rounds x ≤ V.rounds x at hRounds; omega
  have hAfter : V.rounds x-stop = remain+1 := by unfold remain; omega
  have hHistory : history.length = stop := hReal.1
  let raw := fun (tr : Transcript) => tr.map (fun row => row.2.take (V.msgBound x))
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape (raw history) = log := hReal.2.2
  have hFull (tr : Transcript) (h : tr.length = remain+1) : (history++tr).length = V.rounds x := by
    rw [List.length_append,hHistory,h]
    omega
  have hScore (tr : Transcript) (hLen : tr.length = remain+1)
      (hPass : (V.output (V.view x tape (history++tr))).isSome = true) :
      rspAttemptChecks p.calibration p.defect p.modes.length log = true := by
    have hFullLen := hFull tr hLen
    have hFA := protocolFinalAccept_implies_sourceGuard hFront hPrior hCap lam C tape (history++tr)
      (by rw [hFullLen]; exact hRounds) hPass side
    change @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
      (sourceFirstDecoder p.evalCode) tape (raw ((history++tr).take (stop+1))) = true at hFA
    have hCheck := @rspAcceptedPrefix_score S p.security p.depth p.bits p.calibration p.defect p.side side
      p.modes (sourceFirstDecoder p.evalCode) tape (raw ((history++tr).take (stop+1))) hFA
    let score (r : List Str) := rspAttemptChecks p.calibration p.defect p.modes.length
      (rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape r)
    let reports := (raw ((history++tr).take (stop+1))).take stop
    have hActual : score reports = true := hCheck
    have hPrefix : (raw ((history++tr).take (stop+1))).take stop = raw history := by
      simp only [raw,← List.map_take,List.take_take,Nat.min_eq_left (Nat.le_succ _),← hHistory,List.take_append_length]
    have hRestore : score (raw history) = rspAttemptChecks p.calibration p.defect p.modes.length log :=
      congrArg (rspAttemptChecks p.calibration p.defect p.modes.length) hLog
    exact (hRestore.symm.trans (congrArg score hPrefix.symm)).trans hActual
  have hMessage (h : rspAttemptChecks p.calibration p.defect p.modes.length log = true) :
      (V.next (V.view x tape history)).take (V.msgBound x) = msg := by
    have hs : rspAttemptChecks p.calibration p.defect p.modes.length (rspVerifierPrefixLog S p.security p.depth p.bits
      p.calibration p.defect p.modes (sourceFirstDecoder p.evalCode) tape (raw history)) = true :=
      (congrArg (rspAttemptChecks p.calibration p.defect p.modes.length) hLog).trans h
    exact protocolOriginalBell_eq_fixed hFront hCap hNext lam C tape history hHistory hs
  have hFixedWidth (tr : Transcript) (hLen : tr.length = remain+1) (s : Str)
      (hs : V.output (V.view x tape (history++tr)) = some s) : s.length = width := hWidth (history++tr) (hFull tr hLen) s hs
  rw [hSuffix.groupedEffect_eq_literal P (fun s => nativeOutputWord width (some s))
    (fun o => D.accept (some (nativeOutputBits width o))) lam C p later log tape history rfl hReal]
  change (nativeAcceptedWeightedEffect P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
    (fun tr => nativeOutputWord width (V.output (V.view x tape tr))) stop (V.rounds x-stop) history
      (fun o => D.accept (some (nativeOutputBits width o))) * Matrix.vecMulVec ψ (star ψ)).trace.re = _
  rw [hAfter,← acceptedExpectation_verifierAcceptedSuffix D V P x tape stop (remain+1) width history
    (Matrix.vecMulVec ψ (star ψ)) hFixedWidth]
  exact acceptedExpectation_split_guarded_first D V P x tape stop remain width history ψ _ msg hScore hMessage hFixedWidth

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolGroupedBellGuard


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- For any realizing source history, the original program's accepted
source cutoff is the grouped score and the exact clipped Bell decision. -/
theorem ProtocolSourceLogRealized.accepted_appendBell {S : QFHEScheme} {p : RSPPublicSetup}
    [NeZero p.side] {cap : ℕ} {later : Str} {log : RSPAttemptLog} {tape : Str} {history : Transcript}
    (h : ProtocolSourceLogRealized S p cap later log (tape,history)) (msg raw : Str) :
    rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes (sourceFirstDecoder p.evalCode)
      tape ((history++[(msg,raw)]).map (fun row => row.2.take cap)) =
      (rspAttemptChecks p.calibration p.defect p.modes.length log && rspTagReplyAccepted p.side log (raw.take cap)) := by
  let source := history.map (fun row => row.2.take cap)
  have hLen : source.length = 2*rspAttemptCount p.calibration p.modes.length p.defect := by
    rw [show source.length = history.length from List.length_map _]
    exact h.1
  have hLaw := rspVerifierAccepted_append_completedBell S p.security p.depth p.bits p.calibration p.defect p.side
    p.modes (sourceFirstDecoder p.evalCode) tape source (raw.take cap) hLen
  have hLog : rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
    (sourceFirstDecoder p.evalCode) tape source = log := h.2.2
  simp only [List.map_append,List.map_cons,List.map_nil]
  change rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side p.modes (sourceFirstDecoder p.evalCode)
    tape (source++[raw.take cap]) = _
  exact hLaw.trans (congrArg (fun v => rspAttemptChecks p.calibration p.defect p.modes.length v &&
    rspTagReplyAccepted p.side v (raw.take cap)) hLog)

private theorem cvqcPrivate2_suffix_reject_zero (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (x tape : Str) (i k : ℕ) (history : Transcript) (ψ : QState P.n)
    (hNone : ∀ tail : Transcript, tail.length = k → V.output (V.view x tape (history++tail)) = none) :
    acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape i k history (Matrix.vecMulVec ψ (star ψ)) s).re) = 0 := by
  have hAt (s : Str) : (verifierAcceptedSuffix V P x tape i k history (Matrix.vecMulVec ψ (star ψ)) s).re = 0 := by
    unfold verifierAcceptedSuffix
    rw [nativeAcceptedOutput_dyad]
    change runFrom (adaptiveParty (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
      (fun tr => some [decide (V.output (V.view x tape tr) = some s)])) P (some [true]) i k history ψ = 0
    rw [runFrom_eq_adaptivePaths]
    have hZero : (∑ a : Path P i k, let leaf := adaptivePath P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)) i k a history ψ
        if some [decide (V.output (V.view x tape leaf.1) = some s)] = some [true] then bornWeight leaf.2 else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro a _
      obtain ⟨tail,hLen,hTail⟩ := adaptivePath_extends_history P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)) i k history a ψ
      simp only [hTail,hNone tail hLen,reduceCtorEq,decide_false]
      exact if_neg (by decide)
    exact hZero
  simp only [acceptedExpectation,hAt,zero_mul,tsum_zero]

/-- Rejecting the protected Bell event gives zero original accepted
weight, including for arbitrary incoming states entangled with the
retained labels. -/
theorem protocolGroupedPostBell_reject_zero
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCap : V.msgBound = front.msgBound)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (log : RSPAttemptLog) (msg report : Str) (ψ : QState P.n)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C)) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N+1
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    (∀ _ : NeZero p.side, rspTagReplyAccepted p.side log (report.take (V.msgBound x)) = false) →
    acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape stop (V.rounds x-stop)
      (history++[(msg,report)]) (Matrix.vecMulVec ψ (star ψ)) z).re) = 0 := by
  intro x plans p N stop hReal hTag
  let _side : NeZero p.side := ⟨(hFront lam C tape).2.2.2.1.2.2.2.1.ne'⟩
  let cut := history++[(msg,report)]
  have hCut : cut.length = stop := by
    have hHist : history.length = 2*N := hReal.1
    simp only [cut,List.length_append,List.length_singleton,hHist,stop]
  have hClock : front.rounds x = stop+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum := (hFront lam C tape).2.2.2.2.2.2.1
  have hOrdered : front.rounds x ≤ V.rounds x := hRounds
  have hLe : stop ≤ V.rounds x := by omega
  apply cvqcPrivate2_suffix_reject_zero D V P x tape stop (V.rounds x-stop) cut ψ
  intro tail hLen
  cases hOutput : V.output (V.view x tape (cut++tail)) with
  | none => rfl
  | some s =>
    have hFinished : front.rounds x ≤ (cut++tail).length := by rw [List.length_append,hCut,hLen]; omega
    have hSome : (V.output (V.view x tape (cut++tail))).isSome = true := by rw [hOutput]; rfl
    have hPass := protocolFinalAccept_implies_sourceGuard hFront hPrior hCap lam C tape (cut++tail) hFinished hSome _side
    have hTake : (cut++tail).take stop = cut := by rw [← hCut,List.take_append_length]
    let accepted (tr : Transcript) := @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side _side p.modes
      (sourceFirstDecoder p.evalCode) tape (tr.map (fun row => row.2.take (V.msgBound x)))
    have hAcc : accepted ((cut++tail).take stop) = true := hPass
    have hReject : accepted cut = false := by
      have hExact := hReal.accepted_appendBell msg report
      change accepted cut = _ at hExact
      exact hExact.trans (by rw [hTag _side,Bool.and_false])
    exact Bool.noConfusion (hReject.symm.trans ((congrArg accepted hTake).symm.trans hAcc))

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceGuardedTail


set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- The original grouped effect reads the actual score and clipped
Bell guard before the terminal circuit. It has the exact original
reserved Bell response on every guarded raw report. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_guarded_bell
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
    (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape later : Str) (history : Transcript)
    (log : RSPAttemptLog) (width : ℕ) (ψ : QState P.n)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hWidth : ∀ tr : Transcript, tr.length = V.rounds (commonInput lam C) → ∀ s,
      V.output (V.view (commonInput lam C) tape tr) = some s → s.length = width) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length tape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let remain := V.rounds x-(stop+1)
    let msg := (rspFixedBellRequest p.calibration p.modes.length p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i tape)).take (V.msgBound x)
    let side : NeZero p.side := ⟨(hFront lam C tape).2.2.2.1.2.2.2.1.ne'⟩
    ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,history) →
    (protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
      (fun o => D.accept (some (nativeOutputBits width o))) later log * Matrix.vecMulVec ψ (star ψ)).trace.re =
      ∑ raw : Outcome P.steps[stop]?,
        let report := reply P.steps[stop]? raw
        if rspAttemptChecks p.calibration p.defect p.modes.length log &&
          @rspTagReplyAccepted p.side side log (report.take (V.msgBound x)) then
          let φ := response P.steps[stop]? msg ψ raw
          let before := history++[(msg,report)]
          acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape (stop+1) remain before
            (Matrix.vecMulVec φ (star φ)) z).re)
        else 0 := by
  intro x plans p N stop remain msg side hReal
  let score := rspAttemptChecks p.calibration p.defect p.modes.length log
  let test (raw : Outcome P.steps[stop]?) :=
    @rspTagReplyAccepted p.side side log ((reply P.steps[stop]? raw).take (V.msgBound x))
  let value (raw : Outcome P.steps[stop]?) :=
    let φ := response P.steps[stop]? msg ψ raw
    let before := history++[(msg,reply P.steps[stop]? raw)]
    acceptedExpectation D (fun z => (verifierAcceptedSuffix V P x tape (stop+1) remain before
      (Matrix.vecMulVec φ (star φ)) z).re)
  have hGrouped := hSuffix.groupedEffect_fixed_bell hFront hCap hPrior hNext D P lam C tape later history log width ψ
    hRounds hWidth hReal
  change _ = (if score then ∑ raw, value raw else 0) at hGrouped
  change _ = ∑ raw, if score && test raw then value raw else 0
  rw [hGrouped]
  by_cases hScore : score = true
  · rw [if_pos hScore]
    apply Finset.sum_congr rfl
    intro raw _
    by_cases hBell : test raw = true
    · simp only [hScore,hBell,Bool.true_and,if_true]
    · have hFalse : test raw = false := Bool.eq_false_of_not_eq_true hBell
      simp only [hScore,hFalse,Bool.true_and,Bool.false_eq_true,if_false]
      exact protocolGroupedPostBell_reject_zero hFront hCap hPrior D P lam C tape later history
        log msg (reply P.steps[stop]? raw) (response P.steps[stop]? msg ψ raw) hRounds hReal (fun _ => hFalse)
  · have hFalse := Bool.eq_false_of_not_eq_true hScore
    simp only [hFalse,Bool.false_and,Bool.false_eq_true,if_false,Finset.sum_const_zero]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeSourceTerminalEffect


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeLabel NativePacket NativeFixedTranscript IndependentEnsembleHybrid HonestSourceEval
open scoped Classical Matrix
attribute [local irreducible] protocolScale protocolPreparationFrontSetup

/-- For every realized source record the genuinely guarded Bell
circuit and original post-Bell circuit evaluate the grouped source
effect used by the protocol's accepted string test. -/
theorem ProtocolNativeSourceSuffixCallbacks.groupedEffect_nativeTerminal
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
    (D : QDistinguisher) (P : Prover) (lam : ℕ) (C : TargetCircuit) (actualTape later : Str)
    (history : Transcript) (log : RSPAttemptLog) (width : ℕ) (ψ : QState P.n)
    (hRounds : front.rounds (commonInput lam C) ≤ V.rounds (commonInput lam C))
    (hWidth : ∀ tr : Transcript, tr.length = V.rounds (commonInput lam C) → ∀ s,
      V.output (V.view (commonInput lam C) actualTape tr) = some s → s.length = width)
    {size tape m : ℕ} (slot : Fin size ↪ Fin tape) (record : Qubits size)
    (B : Layered (P.n+tape)) (ok : Fin tape) (place : Fin (P.n+tape) ↪ Fin m) (W : Layered m) (answer : Fin m) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C (offset x).length actualTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let stop := 2*N
    let rounds := V.rounds x-(stop+1)
    let msg := (rspFixedBellRequest p.calibration p.modes.length p.defect p.side N
      (fun i => rspAttemptCoinsAt S p.security p.depth p.bits i actualTape)).take (V.msgBound x)
    let side : NeZero p.side := ⟨(hFront lam C actualTape).2.2.2.1.2.2.2.1.ne'⟩
    let check (raw : Str) := rspAttemptChecks p.calibration p.defect p.modes.length log &&
      @rspTagReplyAccepted p.side side log (raw.take (V.msgBound x))
    let first := markedOriginalStep P stop
    let seed := Steane.replaceBits slot (fun _ => false) record
    let entry := (nativeSourceTapeSlicePlacement P.n slot).trans (sourceTapeChartPlacement (coreWire P.n m) tape)
    ProtocolSourceLogRealized S p (V.msgBound x) later log (actualTape,history) →
    ∀ (write : Qubits first.outW.length → Qubits tape),
      Function.Injective write →
      (runLayered B (withPacket ψ seed) = ∑ raw : Qubits first.outW.length,
        withPacket (response (some first) msg ψ raw) (write raw)) →
      (∀ raw, write raw ok = check (List.ofFn raw)) →
      (∀ raw, check (List.ofFn raw) = true → ∀ φ : QState P.n,
        (∑ y : Qubits m, if y answer then ‖runLayered W (Steane.onRegister place (withPacket φ (write raw))) y‖^2 else 0) =
          acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x actualTape (stop+1) rounds
            (history++[(msg,List.ofFn raw)]) (Matrix.vecMulVec φ (star φ)) s).re)) →
      let bell := Steane.embedCircuit (sourceTapeChartPlacement (coreWire P.n m) tape) B
      let ending := nativeSourceOrderedCopiedTerminal (Function.Embedding.refl (Fin P.n)) place W
      let e := (nativeSourceTerminalPlacement (coreWire P.n tape) ((coreWire P.n tape).trans place)).trans
        (nativeSourceTerminalOrder P.n tape m).toEmbedding
      let checks : List (Fin (P.n+m+tape) × Bool) := [(packetWire (P.n+m) tape ok,true),(e answer,true)]
      let E := protocolGroupedSourceEffect S p V x P (fun s => nativeOutputWord width (some s))
        (fun o => D.accept (some (nativeOutputBits width o))) later log
      (∑ y : Qubits (P.n+m+tape), if checks.all (fun t => y t.1 == t.2) then
        ‖runLayered (bell++ending) (Steane.onRegister entry (withPacket ψ record)) y‖^2 else 0) = (quad E ψ).re := by
  intro x plans p N stop rounds msg side check first seed entry hReal write hWrite hBell hVote hPost bell ending e checks E
  obtain ⟨_,_,_,_,_,_,hFrontRounds,_,_,_⟩ := hFront lam C actualTape
  have hStart : stop+1 ≤ V.rounds x := by
    change front.rounds x = stop+1+mbqcPlanEdgeRounds plans+
      ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hFrontRounds
    have h := hRounds
    change front.rounds x ≤ V.rounds x at h
    omega
  have hLength : history.length = stop := hReal.1
  have hOutput (raw : Qubits first.outW.length) (_ : check (List.ofFn raw) = true)
      (tail : Transcript) (hTail : tail.length = rounds) (s : Str)
      (hSome : V.output (V.view x actualTape ((history++[(msg,List.ofFn raw)])++tail)) = some s) : s.length = width := by
    apply hWidth _ _ _ hSome
    simp only [List.length_append,List.length_singleton,hLength,hTail,rounds]
    exact Nat.add_sub_cancel' hStart
  have hNative := nativeSourceOriginalBellTerminal_event V P D x actualTape width stop rounds history msg check
    slot record ψ B ok place W answer write hWrite hBell hVote hOutput hPost
  have hGrouped := hSuffix.groupedEffect_guarded_bell hFront hCap hPrior hNext D P lam C actualTape later history log width ψ
    hRounds hWidth hReal
  refine hNative.trans (hGrouped.symm.trans ?_)
  change (E * Matrix.vecMulVec ψ (star ψ)).trace.re = (quad E ψ).re
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,quad,dotProduct_comm]

end QSampVerif.HNTest.NativeMeasurement

end


