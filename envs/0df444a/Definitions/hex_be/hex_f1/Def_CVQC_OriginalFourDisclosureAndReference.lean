-- Prove2me | Definitions.hex_be.hex_f1.Def_CVQC_OriginalFourDisclosureAndReference
-- name    : CVQC_OriginalFourDisclosureAndReference
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:27:39.679978+00:00
-- url     : https://prove2.me/theorems/bef1ec5b-e94f-5be8-a49f-dc5f4b510e0e
-- title:
--   Original Four Disclosed Roster
-- statement:
--   - **Original Four Disclosed Roster.** The original book at a completed disclosure extends the authentic front book. Its verifier view and graph coordinates have the same terminal pads as the roster expressed at the common private suffix.
--   - **Original Four Disclosure Transport.** Synchronized disclosed rosters use the same physical Four paths as their front-cut charts, and their original later comparison receives both strict verdicts under the corresponding disclosed roster.
--   - **Original Four Shared Suffix Pair.** On the two physical passing paths, the original private tapes may vary in their spent Four pad coordinates. The authenticated disclosure and the original CCZ and target actors give exactly the same later effect.
--   - **Original Four Leaf Average.** The original job secret is read from the shared run tapes and is independent of the authenticated recorded leaf words.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalFourDisclosedRoster](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourDisclosedRoster.lean), [Lem_QSampVerif_ProtocolNativeOriginalFourDisclosureTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFourDisclosureTransport.lean), [Lem_QSampVerif_ProtocolNativeOriginalFourSharedSuffixPair](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFourSharedSuffixPair.lean), [Lem_QSampVerif_ProtocolNativeOriginalFourLeafAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFourLeafAverage.lean), [Lem_QSampVerif_ProtocolOriginalGraphFourVisibleReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphFourVisibleReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourDisclosedRoster.lean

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

import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourDisclosedRoster


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

/-- The original book at a completed disclosure extends the authentic
front book. Its verifier view and graph coordinates have the same
terminal pads as the roster expressed at the common private suffix. -/
theorem of_disclosed_at_sharedSuffix
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (lam : ℕ) (C : TargetCircuit) (tape reference : Str) (history disclosed : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let p (s : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary s)
    let sourceRounds (s : Str) := 2*rspAttemptCount (p s).calibration (p s).modes.length (p s).defect+1
    let π (s : Str) := protocolPrivatePermutation lam C boundary s
    let tapes (s : Str) := protocolPreparationRunTapes lam C boundary s
    let recorded (q : Transcript) (s : Str) := protocolCCZRecordedKeys S V lam C boundary tape q (p s)
    let cut := front.rounds x
    tape.drop boundary = reference.drop boundary →
    history.length = cut → (front.output (front.view x tape history)).isSome = true → history <+: disclosed →
    ∀ F : FourRosterReplay v depth bits base ambient (sourceRounds reference) gates reports
      (π reference) jobs (tapes reference) (recorded history reference),
    ∃ R : FourRosterReplay v depth bits base ambient (sourceRounds tape) gates reports
        (π tape) jobs (tapes tape) (recorded disclosed tape),
      (front.output (front.view x tape (disclosed.take cut))).isSome = true ∧ π tape = π reference ∧
      R.originalWirePlacement = F.originalWirePlacement ∧ R.originalLeafPads = F.originalLeafPads ∧
      R.originalJobSecret = F.originalJobSecret ∧ R.originalRosterKeyTape = F.originalRosterKeyTape ∧
      ∀ q : Transcript, disclosed <+: q →
        context (beforeCCZ.view x tape q) = contextWord v depth bits base (sourceRounds tape) (π tape) jobs
          (tapes tape) (recorded disclosed tape) := by
  intro x μ v depth bits boundary base ambient jobs gates reports p sourceRounds π tapes recorded cut hSuffix
    hLength hPass hDisclosed F
  obtain ⟨⟨A⟩,hStable⟩ := of_accepted_front_with_original_keys hFront hAuth hLayout hCap hFrontCap hContext
    lam C tape history hLength hPass
  have hTake (q : Transcript) (hq : history <+: q) : q.take cut = history := by
    obtain ⟨tail,rfl⟩ := hq
    rw [← hLength,List.take_append_length]
  have hBook : recorded disclosed tape = recorded history tape := (hStable disclosed (hTake disclosed hDisclosed)).1
  let R : FourRosterReplay v depth bits base ambient (sourceRounds tape) gates reports
      (π tape) jobs (tapes tape) (recorded disclosed tape) := hBook.symm ▸ A
  have hSetup : p tape = p reference := congrArg
    (protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length)
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix)
  have hTime : sourceRounds tape = sourceRounds reference :=
    congrArg (fun s : RSPPublicSetup => 2*rspAttemptCount s.calibration s.modes.length s.defect+1) hSetup
  have hPerm : π tape = π reference :=
    (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).1
  have hTapes : tapes tape = tapes reference :=
    (protocolPreparationTapes_eq_of_drop lam C boundary boundary tape reference le_rfl hSuffix).2
  have hRecords : recorded disclosed tape = recorded history reference :=
    hBook.trans (congrArg (protocolCCZRecordedKeys S V lam C boundary tape history) hSetup)
  obtain ⟨hPlace,hLeaf,hSecret,hTape⟩ := R.originalRoster_eq_of_recordedData F hTime hPerm hTapes hRecords
  refine ⟨R,?_,hPerm,hPlace,hLeaf,hSecret,hTape,?_⟩
  · rw [hTake _ hDisclosed]
    exact hPass
  · intro q hq
    have hContextAt := (hStable q (hTake q (hDisclosed.trans hq))).2
    exact hContextAt.trans (congrArg (contextWord v depth bits base (sourceRounds tape) (π tape) jobs (tapes tape)) hBook.symm)

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourDisclosureTransport


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate2_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate2_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- Synchronized disclosed rosters use the same physical Four paths as
their front-cut charts, and their original later comparison receives both
strict verdicts under the corresponding disclosed roster. -/
theorem originalRosterReadout_eq_of_disclosedTransport
    {v d bits base ambient source sourceL sourceR gates reports lam : ℕ} {C : TargetCircuit}
    {π πL πR : Equiv.Perm (Fin (3*7^v))} {tapes tapesL tapesR keys keys' actualL actualR : List Str}
    {front beforeCCZ V : ClassicalVerifier}
    (L : FourRosterReplay v d bits base ambient source gates reports π (protocolPreparationJobs lam C) tapes keys)
    (R : FourRosterReplay v d bits base ambient source gates reports π (protocolPreparationJobs lam C) tapes keys')
    (A : FourRosterReplay v d bits base ambient sourceL gates reports πL (protocolPreparationJobs lam C) tapesL actualL)
    (B : FourRosterReplay v d bits base ambient sourceR gates reports πR (protocolPreparationJobs lam C) tapesR actualR)
    (hPermL : πL = π) (hPermR : πR = π)
    (hPlaceL : A.originalWirePlacement = L.originalWirePlacement)
    (hPlaceR : B.originalWirePlacement = R.originalWirePlacement)
    (hLeafL : A.originalLeafPads = L.originalLeafPads) (hLeafR : B.originalLeafPads = R.originalLeafPads)
    (hSecretL : A.originalJobSecret = L.originalJobSecret) (hSecretR : B.originalJobSecret = R.originalJobSecret)
    (hKeyL : A.originalRosterKeyTape = L.originalRosterKeyTape)
    (hKeyR : B.originalRosterKeyTape = R.originalRosterKeyTape)
    (P : Prover) (pub : Transcript → Str) (representative disclosedL disclosedR : Transcript)
    (leftTape rightTape : Str) :
    let x := commonInput lam C
    let jobs := protocolPreparationJobs lam C
    let start := front.rounds x+1
    let N := cvqcPrivate2_Cuts jobs d
    let endFour := start+N
    let literalFour := start+protocolFourDistillationRounds lam C
    let width := originalRosterWidth jobs v
    ∀ (path : Path P start N) (css : ∀ j : cvqcPrivate2_FourJobs jobs, AddSubgroup (Fin (width j) → ZMod 2)),
    (∀ u w : Transcript, u.length = w.length → pub u = pub w) →
    representative.length = start → disclosedL.length = start → disclosedR.length = start →
    rounds jobs d = protocolFourDistillationRounds lam C →
    (∀ j : Fin jobs.length, jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies d),
      L.originalLeafPads j i.val = R.originalLeafPads j i.val) →
    L.originalRosterKeyTape.1 = R.originalRosterKeyTape.1 →
    (∀ (j : cvqcPrivate2_FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y) →
    (∀ (j : cvqcPrivate2_FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y) →
    let packet := originalRosterReadPath P pub start (beforeCCZ.msgBound x) representative path css
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width L.originalRosterKeyTape.2) →
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width R.originalRosterKeyTape.2) →
    ((A.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq B.targetAcceptedLayout →
      ∀ l r : Transcript, disclosedL <+: l → disclosedR <+: r → l.length = literalFour → r.length = literalFour →
      (∀ i : Fin (rounds jobs d), A.literalVerdicts (front := front) (V := beforeCCZ) x l i.val = true) →
      (∀ i : Fin (rounds jobs d), B.literalVerdicts (front := front) (V := beforeCCZ) x r i.val = true) →
      protocolNativeRetainedFourOutput V lam C P literalFour leftTape l =
        protocolNativeRetainedFourOutput V lam C P literalFour rightTape r) →
    protocolNativeRetainedFourOutput V lam C P endFour leftTape (adaptiveResourceHistory P pub start N path disclosedL) =
      protocolNativeRetainedFourOutput V lam C P endFour rightTape (adaptiveResourceHistory P pub start N path disclosedR) := by
  intro x jobs start N endFour literalFour width path css hPub hRep hDisclosedL hDisclosedR hClock hLeaf hRoot
    hCSSL hCSSR packet hPassL hPassR hContinuation
  have hPlace : A.originalWirePlacement = B.originalWirePlacement :=
    hPlaceL.trans ((L.originalRosterPublicGeometry_eq R rfl rfl).1.trans hPlaceR.symm)
  have hPads (j : Fin jobs.length) (hj : jobs[j] = .ccz) (i : Fin (jobs[j].realCopies d)) :
      A.originalLeafPads j i.val = B.originalLeafPads j i.val := by
    rw [hLeafL,hLeafR]
    exact hLeaf j hj i
  have hKeep : A.originalRosterKeyTape.1 = B.originalRosterKeyTape.1 := by rw [hKeyL,hKeyR,hRoot]
  refine A.originalRosterNativeReadout_eq_of_sharedPasses (front := front) (beforeCCZ := beforeCCZ) (V := V)
    (lam := lam) (C := C) B
    P pub representative disclosedL disclosedR leftTape rightTape path css hPub hRep hDisclosedL hDisclosedR
    hClock hPlace (hPermL.trans hPermR.symm) hPads hKeep ?_ ?_ ?_ ?_ hContinuation
  · intro j y
    rw [hSecretL,hPermL]
    exact hCSSL j y
  · intro j y
    rw [hSecretR,hPermR]
    exact hCSSR j y
  · simpa only [hKeyL] using hPassL
  · simpa only [hKeyR] using hPassR

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourSharedSuffixPair


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

private abbrev cvqcPrivate3_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate3_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- On the two physical passing paths, the original private tapes may
vary in their spent Four pad coordinates. The authenticated disclosure
and the original CCZ and target actors give exactly the same later effect. -/
theorem protocolNativeOriginalFour_sharedSuffix_pair
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank fourContext bounds : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCapV : V.msgBound = beforeCCZ.msgBound) (hCapFront : beforeCCZ.msgBound = front.msgBound)
    (hFourContext : ProtocolFourRosterContextSpec beforeCCZ offset bank fourContext)
    (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (reference leftTape rightTape : Str) (historyL historyR disclosedL disclosedR representative : Transcript)
    (hBounds : bounds (commonInput lam C) = tup [unary (Pprep lam C).n,
      unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hReadout : ∀ l r : Transcript,
      ProtocolNativeRetainedFourReadoutSpec S b front beforeCCZ prior V Pprep suffix offset physicalBase
        fourContext bounds family lam C P leftTape rightTape disclosedL disclosedR l r) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount p.calibration p.modes.length p.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let recorded (tape : Str) (q : Transcript) := protocolCCZRecordedKeys S V lam C boundary tape q p
    let cut := front.rounds x
    let start := cut+1
    let N := cvqcPrivate3_Cuts jobs depth
    let endFour := start+N
    let width := FourRosterReplay.originalRosterWidth jobs v
    leftTape.drop boundary = reference.drop boundary → rightTape.drop boundary = reference.drop boundary →
    historyL.length = cut → historyR.length = cut →
    (front.output (front.view x leftTape historyL)).isSome = true →
    (front.output (front.view x rightTape historyR)).isSome = true →
    historyL <+: disclosedL → historyR <+: disclosedR →
    disclosedL.length = start → disclosedR.length = start → representative.length = start →
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (L : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes (recorded leftTape historyL))
      (R : FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes (recorded rightTape historyR))
      (pub : Transcript → Str) (path : Path P start N)
      (css : ∀ j : cvqcPrivate3_FourJobs jobs, AddSubgroup (Fin (width j) → ZMod 2)),
      (∀ u w : Transcript, u.length = w.length → pub u = pub w) →
      (∀ j : Fin jobs.length, jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies depth),
        L.originalLeafPads j i.val = R.originalLeafPads j i.val) →
      L.originalRosterKeyTape.1 = R.originalRosterKeyTape.1 →
      (∀ (j : cvqcPrivate3_FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
        let u := FourRosterReplay.originalRosterJobIndex jobs j
        preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
          supportedCSSReport (css j) y) →
      (∀ (j : cvqcPrivate3_FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
        let u := FourRosterReplay.originalRosterJobIndex jobs j
        preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
          supportedCSSReport (css j) y) →
      let packet := FourRosterReplay.originalRosterReadPath P pub start (beforeCCZ.msgBound x) representative path css
      packet.passes 0 N (fourOriginalRosterMeasuredEquiv width L.originalRosterKeyTape.2) →
      packet.passes 0 N (fourOriginalRosterMeasuredEquiv width R.originalRosterKeyTape.2) →
      protocolNativeRetainedFourOutput V lam C P endFour leftTape (adaptiveResourceHistory P pub start N path disclosedL) =
        protocolNativeRetainedFourOutput V lam C P endFour rightTape (adaptiveResourceHistory P pub start N path disclosedR) := by
  intro x μ v depth bits boundary base ambient jobs gates reports p sourceRounds π tapes recorded cut start N endFour width
    hSuffixL hSuffixR hLenHistoryL hLenHistoryR hFrontL hFrontR hPrefixL hPrefixR hDisclosedL hDisclosedR hRep hFinish hTarget
    L R pub path css hPub hLeaf hRoot hCSSL hCSSR packet hPassL hPassR
  obtain ⟨A,hAcceptL,hPermL,hPlaceL,hLeafL,hSecretL,hKeyL,hCtxL⟩ :=
    FourRosterReplay.of_disclosed_at_sharedSuffix hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C leftTape reference historyL disclosedL hSuffixL hLenHistoryL hFrontL hPrefixL L
  obtain ⟨B,hAcceptR,hPermR,hPlaceR,hLeafR,hSecretR,hKeyR,hCtxR⟩ :=
    FourRosterReplay.of_disclosed_at_sharedSuffix hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C rightTape reference historyR disclosedR hSuffixR hLenHistoryR hFrontR hPrefixR R
  have hOrder := (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl
    (hSuffixL.trans hSuffixR.symm)).2.2.2
  have hWidth : 2*(3*7^v) ≤ gates :=
    (Nat.mul_le_mul_right (3*7^v) (by decide : 2 ≤ 195)).trans (protocolCCZStaticSlots_fit lam C).1
  refine L.originalRosterReadout_eq_of_disclosedTransport (front := front) (beforeCCZ := beforeCCZ) (V := V)
    R A B hPermL hPermR hPlaceL hPlaceR hLeafL hLeafR hSecretL hSecretR hKeyL hKeyR
    P pub representative disclosedL disclosedR leftTape rightTape path css hPub hRep hDisclosedL hDisclosedR
    (FourRosterReplay.original_rounds lam C) hLeaf hRoot hCSSL hCSSR hPassL hPassR ?_
  · intro hBank l r hl hr hll hrr hValidL hValidR
    exact hReadout l r A B hBank hOrder hFinish hTarget hBounds hWidth hDisclosedL hDisclosedR hl hr hll hrr hAcceptL hAcceptR
      (fun tr h => hCtxL tr (hl.trans h)) (fun tr h => hCtxR tr (hr.trans h)) hValidL hValidR

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourLeafAverage


set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection FourOriginalClearFrontier
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys

private abbrev cvqcPrivate4_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate4_Key (n : ℕ) := cvqcPrivate4_Word n × cvqcPrivate4_Word n
private abbrev cvqcPrivate4_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate4_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate4_Leaves (jobs : List PreparationTreeKind) (v d : ℕ) :=
  ∀ j : cvqcPrivate4_FourJobs jobs, Fin (4^d) → cvqcPrivate4_Key (FourRosterReplay.originalRosterWidth jobs v j)

/-- The original job secret is read from the shared run tapes and
is independent of the authenticated recorded leaf words. -/
theorem FourRosterReplay.originalJobSecret_eq_of_recordedKeys
    {v depth bits base ambient rounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes left right : List Str}
    (L : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes left)
    (R : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes right) :
    L.originalJobSecret = R.originalJobSecret := by
  funext j
  rfl

/-- The same per-job CSS reports apply to all recorded keys for a
fixed set of original run tapes and a fixed trap permutation. -/
theorem FourRosterReplay.originalRosterCSS_of_recordedKeys
    {v depth bits base ambient rounds gates reports : ℕ} {π : Equiv.Perm (Fin (3*7^v))}
    {jobs : List PreparationTreeKind} {tapes left right : List Str}
    (L : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes left)
    (R : FourRosterReplay v depth bits base ambient rounds gates reports π jobs tapes right)
    (css : ∀ j : cvqcPrivate4_FourJobs jobs, AddSubgroup (cvqcPrivate4_Word (FourRosterReplay.originalRosterWidth jobs v j)))
    (hCSS : ∀ (j : cvqcPrivate4_FourJobs jobs) (y : Fin 3 → cvqcPrivate4_Word (FourRosterReplay.originalRosterWidth jobs v j)),
      let u := FourRosterReplay.originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css j) y) :
    ∀ (j : cvqcPrivate4_FourJobs jobs) (y : Fin 3 → cvqcPrivate4_Word (FourRosterReplay.originalRosterWidth jobs v j)),
      let u := FourRosterReplay.originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css j) y := by
  intro j y u
  rw [L.originalJobSecret_eq_of_recordedKeys R]
  exact hCSS j y

/-- The original leaf-pad average at the authenticated Four frontier
and its literal target readout. -/
noncomputable def ProtocolNativeOriginalFourLeafAverageSpec
    (S : QFHEScheme) (b : ℕ) (front beforeCCZ prior V : ClassicalVerifier)
    (Pprep : ℕ → TargetCircuit → Prover) {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (suffix offset physicalBase : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let jobs := protocolPreparationJobs lam C
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let π := protocolPrivatePermutation lam C boundary reference
    let tapes := protocolPreparationRunTapes lam C boundary reference
    let width := FourRosterReplay.originalRosterWidth jobs v
    let Leaf := cvqcPrivate4_Leaves jobs v depth
    let cut := front.rounds x
    let start := cut+1
    let decode (s : Str) := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    let disclosure := (protocolPreparationReveal lam C boundary reference).take (V.msgBound x)
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    ∀ (tape : Leaf → Str) (history : Leaf → Transcript),
      let recorded (p : Leaf) := protocolCCZRecordedKeys S V lam C boundary (tape p) (history p) setup
      ∀ (roster : ∀ p : Leaf, FourRosterReplay v depth bits base ambient sourceRounds gates reports π jobs tapes (recorded p))
        (css : ∀ j : cvqcPrivate4_FourJobs jobs, AddSubgroup (cvqcPrivate4_Word (width j))) (s : cvqcPrivate4_FourJobs jobs → ℂ),
      (∀ p, (tape p).drop boundary = reference.drop boundary) →
      (∀ p, (history p).length = cut) →
      (∀ p, (front.output (front.view x (tape p) (history p))).isSome = true) →
      (∀ p, (roster p).originalRosterLeafPads = p) →
      (∀ p p' (j : Fin jobs.length), jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies depth),
        (roster p).originalLeafPads j i.val = (roster p').originalLeafPads j i.val) →
      (∀ j, s j ≠ 0) →
      (∀ (p : Leaf) (j : cvqcPrivate4_FourJobs jobs) (y : Fin 3 → cvqcPrivate4_Word (width j)),
        let u := FourRosterReplay.originalRosterJobIndex jobs j
        preparationDistillationDecodedChecks jobs[u] ((roster p).originalJobSecret u)
          (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css j) y) →
      FourRosterReplay.OriginalRosterTargetLeafAverageResult (S := Ref) (v := v) (d := depth) (jobs := jobs)
        P front beforeCCZ prior V lam C tape history disclosure decode css s ((roster (fun _ _ => 0)).originalRosterPublicNext start)

private theorem cvqcPrivate4_protocolNativeOriginalFour_leafAverage_of_actors
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    {reveal fourContext bounds send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    (hCB : ProtocolFourTypedCallbacks front fourContext bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks fourContext bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute beforeCCZ send terminalSend)
    (hFourContext : ProtocolFourRosterContextSpec beforeCCZ offset bank fourContext)
    (hFit : ProtocolSharedEvalFits beforeCCZ Pprep)
    (hBounds : ∀ lam C, let x := commonInput lam C
      beforeCCZ.rounds x = front.rounds x+1+protocolFourAndGadgetRounds lam C ∧
      (Pprep lam C).steps.length = front.rounds x ∧
      bounds x = tup [unary (Pprep lam C).n,unary (protocolFourGateSlots lam C),unary (protocolFourReportSlots lam C)])
    (hReveal : ∀ lam C tape, let x := commonInput lam C
      reveal (tup [x,tape]) = protocolPreparationReveal lam C (offset x).length tape)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (reference : Str)
    (hNextPrior : ∀ tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptFront : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref)
      suffix offset physicalBase family lam C P reference := by
  unfold ProtocolNativeOriginalFourLeafAverageSpec
  intro x μ v depth bits boundary base ambient jobs gates reports setup sourceRounds π tapes width Leaf cut start
    decode disclosure hPrior hTarget tape history recorded roster css s hSuffix hLength hPass hKeys hLeaves hScale hCSS
  let pattern (j : cvqcPrivate4_FourJobs jobs) := jobs[FourRosterReplay.originalRosterJobIndex jobs j].distillationOrientation v
  let N := cvqcPrivate4_Cuts jobs depth
  let endFour := start+N
  let D := Path P cut 1
  let Raw := Path P start N
  let book := fourOriginalRosterKeyEquiv depth width pattern
  let history₀ := history (fun _ _ => 0)
  let next (p : Leaf) (tr : Transcript) := (V.next (V.view x (tape p) tr)).take (V.msgBound x)
  let pub := (roster (fun _ _ => 0)).originalRosterPublicNext start
  let past (a : D) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a history₀
  let actualPast (a : D) (p : Leaf) := adaptiveResourceHistory P (next p) cut 1 a (history p)
  let after (a : D) (b : Raw) (p : Leaf) := adaptiveResourceHistory P pub start N b (actualPast a p)
  have hReadout (tapeL tapeR : Str) (disclosedL disclosedR l r : Transcript) :
      ProtocolNativeRetainedFourReadoutSpec S b front beforeCCZ prior V Pprep suffix offset physicalBase
        fourContext bounds family lam C P tapeL tapeR disclosedL disclosedR l r :=
    protocolNativeRetainedFourReadout hFront hAuth hLayout hCCZ hCap hFrontCap hContext hSeed hRuntime
      hCB hState hRoute hTerminal hTerminalRoute lam C hOut P tapeL tapeR disclosedL disclosedR l r hNextPrior hAcceptPrior
  let referenceRoster := roster (fun _ _ => 0)
  have hCCZCap : prior.msgBound = beforeCCZ.msgBound := hCCZ.2.2.2.2.2
  have hCapV : V.msgBound = beforeCCZ.msgBound := hCap.trans hCCZCap
  have hCapFront : beforeCCZ.msgBound = front.msgBound := hCCZCap.symm.trans hFrontCap
  have hDecoration : beforeCCZ.rounds x = start+protocolFourAndGadgetRounds lam C := hCCZ.2.2.2.1 lam C
  have hBefore : beforeCCZ.rounds x ≤ prior.rounds x := by
    rw [hDecoration,hPrior,protocolThroughCCZRounds,← Nat.add_assoc]
    exact Nat.le_add_right _ _
  have hCutPrior : cut < prior.rounds x := by rw [hPrior]; omega
  have hClock : FourRosterReplay.rounds jobs depth = protocolFourDistillationRounds lam C := FourRosterReplay.original_rounds lam C
  have hCount : N = protocolFourDistillationRounds lam C :=
    (FourRosterReplay.originalRosterCount jobs depth).symm.trans hClock
  have hEnd : endFour ≤ V.rounds x := by
    have hMid : endFour ≤ beforeCCZ.rounds x := by
      dsimp only [endFour]
      rw [hCount,hDecoration,protocolFourAndGadgetRounds]
      exact Nat.add_le_add_left (Nat.le_add_right _ _) _
    have hPriorEnd : prior.rounds x ≤ V.rounds x := by rw [hTarget]; exact Nat.le_add_right _ _
    exact hMid.trans (hBefore.trans hPriorEnd)
  have hBeforeNext (p : Leaf) (tr : Transcript) (hClock : tr.length < beforeCCZ.rounds x) :
      V.next (V.view x (tape p) tr) = beforeCCZ.next (beforeCCZ.view x (tape p) tr) :=
    (hNextPrior (tape p) tr (hClock.trans_le hBefore)).trans (hCCZ.2.2.2.2.1 x (tape p) tr hClock)
  have hDisclose (p : Leaf) : next p (history p) = disclosure := by
    have hShort : (history p).length < beforeCCZ.rounds x := by rw [hLength,hDecoration]; omega
    have hRevealWord := (protocolPreparationPrivateData_eq_of_drop lam C boundary boundary (tape p) reference
      le_rfl (hSuffix p)).2.2.1
    unfold next disclosure
    rw [hBeforeNext p _ hShort,(hState.disclose lam C (tape p) (history p) (hLength p) (hPass p)).1,
      hReveal lam C (tape p),hRevealWord]
  have hOriginalContext (p : Leaf) (tr : Transcript) (ht : tr.take cut = history p) :
      fourContext (beforeCCZ.view x (tape p) tr) =
        FourRosterReplay.contextWord v depth bits base sourceRounds π jobs tapes (recorded p) :=
    ((FourRosterReplay.of_accepted_front_at_sharedSuffix hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C (tape p) reference (history p) (hSuffix p) (hLength p) (hPass p)).2 tr ht).2
  have hDecorationPass (p : Leaf) (tr : Transcript) (ha : (V.output (V.view x (tape p) tr)).isSome = true) :
      (beforeCCZ.output (beforeCCZ.view x (tape p) (tr.take (beforeCCZ.rounds x)))).isSome = true :=
    protocolAcceptedPrior_passesDecoration hCCZ hState lam C (tape p) tr hPrior
      (hAcceptFront (tape p) tr ha) (hAcceptPrior (tape p) tr ha)
  have hSelection (p : Leaf) (r : Fin (FourRosterReplay.rounds jobs depth)) :
      ((roster p).leaves r).selected = (referenceRoster.leaves r).selected :=
    ((roster p).originalRosterPublicGeometry_eq referenceRoster rfl rfl).2.1 r
  have hBook (p : Leaf) : (roster p).originalRosterKeyTape = book p :=
    congrArg (fourOriginalRosterKeyEquiv depth width pattern) (hKeys p)
  have hPub (u w : Transcript) (he : u.length = w.length) : pub u = pub w := by
    simp only [pub,FourRosterReplay.originalRosterPublicNext,he]
  have hPair : FourRosterReplay.OriginalRosterTargetPassingReadout (v := v) (d := depth) (jobs := jobs)
      P front beforeCCZ V lam C tape history disclosure decode css pub := by
    unfold FourRosterReplay.OriginalRosterTargetPassingReadout
    dsimp only
    intro a b p p' hPassing hPassing' hRoot
    have hpLen (l : Leaf) : (actualPast a l).length = start := by
      simp only [actualPast,adaptiveResourceHistory_length,hLength,start]
    have hRep : (past a).length = start := by
      simp only [past,adaptiveResourceHistory_length,history₀,hLength,start]
    have hPref (l : Leaf) : history l <+: actualPast a l := List.prefix_append _ _
    change protocolNativeRetainedFourOutput V lam C P endFour (tape p) (after a b p) =
      protocolNativeRetainedFourOutput V lam C P endFour (tape p') (after a b p')
    apply protocolNativeOriginalFour_sharedSuffix_pair hFront hAuth hLayout hCapV hCapFront hFourContext
      lam C P reference (tape p) (tape p') (history p) (history p') (actualPast a p) (actualPast a p') (past a)
      (hBounds lam C).2.2 (hReadout (tape p) (tape p') (actualPast a p) (actualPast a p'))
      (hSuffix p) (hSuffix p') (hLength p)
      (hLength p') (hPass p) (hPass p') (hPref p) (hPref p') (hpLen p) (hpLen p') hRep hPrior hTarget
      (roster p) (roster p') pub b css hPub (hLeaves p p')
    · rw [hBook p,hBook p']
      exact hRoot
    · exact hCSS p
    · exact hCSS p'
    · simpa only [hBook] using hPassing
    · simpa only [hBook] using hPassing'
  exact FourRosterReplay.originalRosterTargetOutput_leafAverage_clean (Vfy := V) (prior := prior)
    P recorded roster referenceRoster hKeys hCB hState hRoute lam C tape history disclosure decode css s
    hScale hCSS hSelection hClock hLength hPass hDisclose hCutPrior.le hEnd hTarget hDecoration (congrFun hCapV.symm x)
    hBeforeNext hOriginalContext (hBounds lam C).2.2 (hFit lam C).2.1
    (fun p => hAcceptFront (tape p)) hDecorationPass (fun p => hAcceptPrior (tape p)) hPair

/-- Average the original selected Four leaf pads in the literal target
output. The verifier callbacks identify the authenticated roster,
the public disclosure, and the continuation at each surviving key. -/
theorem protocolNativeOriginalFour_leafAverage_clean
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hOriginalFour : ProtocolOriginalFourSuffix front beforeCCZ Pprep offset bank)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (reference : Str)
    (hNextPrior : ∀ tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptFront : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolNativeOriginalFourLeafAverageSpec S b front beforeCCZ prior V Pprep (Ref := Ref)
      suffix offset physicalBase family lam C P reference := by
  obtain ⟨reveal,fourContext,bounds,send,check,fourSend,fourCheck,terminalSend,terminalCommand,
    hCB,hState,hRoute,hTerminal,hTerminalRoute,hFourContext,hFit,hBounds,hReveal⟩ := hOriginalFour
  exact cvqcPrivate4_protocolNativeOriginalFour_leafAverage_of_actors hFront hAuth hLayout hCCZ hCap hFrontCap hCB hState hRoute
    hTerminal hTerminalRoute hFourContext hFit hBounds hReveal hContext hSeed hRuntime
    lam C hOut P reference hNextPrior hAcceptFront hAcceptPrior

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourVisibleReference


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12800
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate5_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate5_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate5_Rows (v d : ℕ) (jobs : List PreparationTreeKind) :=
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)
private abbrev cvqcPrivate5_Width (jobs : List PreparationTreeKind) (v : ℕ) := originalRosterWidth jobs v
private abbrev cvqcPrivate5_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate5_Key (n : ℕ) := cvqcPrivate5_Word n × cvqcPrivate5_Word n
private abbrev cvqcPrivate5_Pattern (jobs : List PreparationTreeKind) (v : ℕ) (j : cvqcPrivate5_FourJobs jobs) :=
  jobs[originalRosterJobIndex jobs j].distillationOrientation v
private abbrev cvqcPrivate5_Q (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ k : Fin (cvqcPrivate5_Cuts jobs d), cvqcPrivate5_Key (3*fourOriginalRosterWidth d (cvqcPrivate5_Width jobs v) k.val)

variable {v d bits base ambient sourceRounds gates reports : ℕ} {jobs : List PreparationTreeKind}
  {π π' π'' : Equiv.Perm (Fin (3*7^v))} {tapes tapes' tapes'' keys keys' keys'' : List Str}

/-- The outer ciphertext matrix of a visible original Four row, including its
disclosure reply, framed Four replies, and terminal decoration reply. -/
def originalGraphFourVisibleOuter
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (D : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (P : Prover) (cut readCap decoCap deco count : ℕ) (initial : Transcript) (disclosure : Str)
    (css : ∀ i : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (cvqcPrivate5_Width jobs v i))) (s : cvqcPrivate5_FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (cvqcPrivate5_Width jobs v) (cvqcPrivate5_Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (cvqcPrivate5_Rows v d jobs → Bool) ℂ)
    (a : Path P cut 1) (r : Path P (cut+1) (cvqcPrivate5_Cuts jobs d)) (q : cvqcPrivate5_Q v d jobs) (t : Path P deco count) :
    Matrix (Qubits P.n) (Qubits ambient) ℂ :=
  let E := originalRosterSelectedGraphSplit v d jobs Unit
  let past := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a initial
  let path := originalRosterReadPath P (R.originalRosterPublicNext (cut+1)) (cut+1) readCap past r css
  let K := adaptivePathKraus P (fun _ => disclosure) cut 1 a initial
  let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
    (K * (G.submatrix id (Prod.fst : ((cvqcPrivate5_Rows v d jobs → Bool) × Unit) → (cvqcPrivate5_Rows v d jobs → Bool))).submatrix id E.symm)
    F (fourOriginalRosterPauliRow q) (cvqcPrivate5_Cuts jobs d) (fun _ => 0)).1
  (adaptivePathKraus P (D.originalRosterPublicDecorationNext decoCap) deco count t [] *
    D.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id D.originalRosterAfterFourCCZDecoration

/-- A fixed visible Four row uses a common ciphertext operator on the
disclosed placement and exceptional-copy ledger. -/
theorem originalGraphFourVisibleOuter_eq
    (L : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π' jobs tapes' keys')
    (D : FourRosterReplay v d bits base ambient sourceRounds gates reports π'' jobs tapes'' keys'')
    (P : Prover) (cut readCap decoCap deco count : ℕ) (past past' : Transcript) (disclosure : Str)
    (hLen : past.length = past'.length)
    (hSelected : ∀ i : Fin (rounds jobs d), (L.leaves i).selected = (R.leaves i).selected)
    (hPlace : L.originalWirePlacement = D.originalWirePlacement)
    (css css' : ∀ i : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (cvqcPrivate5_Width jobs v i))) (s s' : cvqcPrivate5_FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (cvqcPrivate5_Width jobs v) (cvqcPrivate5_Pattern jobs v) css s 0)
    (F' : FourOriginalRosterClear d (cvqcPrivate5_Width jobs v) (cvqcPrivate5_Pattern jobs v) css' s' 0)
    (hBad : ∀ i, (F i).bad = (F' i).bad)
    (G : Matrix (Qubits P.n) (cvqcPrivate5_Rows v d jobs → Bool) ℂ)
    (a : Path P cut 1) (r : Path P (cut+1) (cvqcPrivate5_Cuts jobs d)) (q : cvqcPrivate5_Q v d jobs) (t : Path P deco count) :
    L.originalGraphFourVisibleOuter L P cut readCap decoCap deco count past disclosure css s F G a r q t =
      R.originalGraphFourVisibleOuter D P cut readCap decoCap deco count past' disclosure css' s' F' G a r q t := by
  let E := originalRosterSelectedGraphSplit v d jobs Unit
  let G' := (G.submatrix id (Prod.fst : ((cvqcPrivate5_Rows v d jobs → Bool) × Unit) → (cvqcPrivate5_Rows v d jobs → Bool))).submatrix id E.symm
  let pad (T : Transcript) (R₁ : Transcript → Str) (css₁ : ∀ i : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (cvqcPrivate5_Width jobs v i))) :=
    originalRosterReadPath P R₁ (cut+1) readCap (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a T) r css₁
  let K (T : Transcript) := adaptivePathKraus P (fun _ => disclosure) cut 1 a T
  let l := pad past (L.originalRosterPublicNext (cut+1)) css
  let b := pad past' (R.originalRosterPublicNext (cut+1)) css'
  let M := (fourOriginalRosterFramedHistory l.step l.msg l.raw l.select (K past * G') F
    (fourOriginalRosterPauliRow q) (cvqcPrivate5_Cuts jobs d) (fun _ => 0)).1
  let N := (fourOriginalRosterFramedHistory b.step b.msg b.raw b.select (K past' * G') F'
    (fourOriginalRosterPauliRow q) (cvqcPrivate5_Cuts jobs d) (fun _ => 0)).1
  have hFrame : M = N := originalGraphFour_frameOuter_eq_of_publicSelection L R P cut readCap disclosure past past'
    hLen hSelected a r css css' s s' F F' hBad G' (fourOriginalRosterPauliRow q)
  change (adaptivePathKraus P (L.originalRosterPublicDecorationNext decoCap) deco count t [] *
    L.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id L.originalRosterAfterFourCCZDecoration =
    (adaptivePathKraus P (D.originalRosterPublicDecorationNext decoCap) deco count t [] *
      D.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) N).submatrix id D.originalRosterAfterFourCCZDecoration
  rw [← hFrame]
  exact (originalGraphFour_decoratedOuter_common L D hPlace P decoCap deco count (fun _ : Unit => 1) M).1 t

/-- The common visible Four references exhaust the fixed selected graph
ciphertext's mass. -/
theorem originalGraphFourVisibleOuter_reference
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (P : Prover) (cut readCap decoCap deco count : ℕ) (past : Transcript) (disclosure : Str)
    (css : ∀ i : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (cvqcPrivate5_Width jobs v i))) (s : cvqcPrivate5_FourJobs jobs → ℂ)
    (F : FourOriginalRosterClear d (cvqcPrivate5_Width jobs v) (cvqcPrivate5_Pattern jobs v) css s 0)
    (G : Matrix (Qubits P.n) (cvqcPrivate5_Rows v d jobs → Bool) ℂ) :
    let L := R.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
    (∑ a : Path P cut 1, ∑ r : Path P (cut+1) (cvqcPrivate5_Cuts jobs d), ∑ q : cvqcPrivate5_Q v d jobs, ∑ t : Path P deco count,
      refMass Ω (R.originalGraphFourVisibleOuter R P cut readCap decoCap deco count past disclosure css s F G a r q t)) =
      graphEffectiveCipherMass G := by
  intro L Ω
  have h := originalRosterDisclosure_decorationBudget P disclosure (R.originalRosterPublicNext (cut+1))
    cut readCap decoCap deco count past css s F (fun _ : Unit => 1)
    (G.submatrix id (Prod.fst : ((cvqcPrivate5_Rows v d jobs → Bool) × Unit) → (cvqcPrivate5_Rows v d jobs → Bool)))
    (fun _ _ _ => keys) (fun _ _ _ => R)
  rw [originalRosterUnitSpectator_attach] at h
  exact h

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end


