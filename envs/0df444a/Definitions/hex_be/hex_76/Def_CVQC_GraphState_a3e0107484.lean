-- Prove2me | Definitions.hex_be.hex_76.Def_CVQC_GraphState_a3e0107484
-- name    : CVQC_GraphState_a3e0107484
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T09:01:51.516808+00:00
-- url     : https://prove2.me/theorems/be76af23-fc8c-5ad0-aef2-49e5ebb6d9ab
-- title:
--   Pristine Ranked Authenticated Raw Cell
-- statement:
--   - **Pristine Ranked Authenticated Raw Cell.** In each canonical raw cell of the exact ranked source chart, the original marked sector vanishes on a failed original score or a different marked record. On each admitted cell the exact source mean is the original authenticated seed mean, with witnesses shared across output coordinates.
--   - **Pristine Shared Raw Reference.** One arm of the original source, read before Bell on the exact full retained path. Its raw coefficient uses the physical source record and its score is the original source score.
--   - **Graph Four Decorated Outer.** The decoration replies retain an outer operator shared by all private refinements of a fixed visible Four graph record. Their total reference mass is exactly the reference mass at that Four record.
--   - **Graph Four Physical Average.** The exact original post-Four output, with the private graph and Four root keys replaced by the original uniform physical CCZ pad word at each genuine decoration reply.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativePristineRankedAuthenticatedRawCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedAuthenticatedRawCell.lean), [Lem_QSampVerif_ProtocolNativePristineSharedRawReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineSharedRawReference.lean), [Lem_QSampVerif_ProtocolNativeGraphFourDecoratedOuter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourDecoratedOuter.lean), [Lem_QSampVerif_ProtocolNativeGraphFourPhysicalAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourPhysicalAverage.lean), [Lem_QSampVerif_ProtocolNativeGraphFourPhysicalStart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourPhysicalStart.lean), [Lem_QSampVerif_ProtocolNativeGraphFourSharedGuard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourSharedGuard.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineRankedAuthenticatedRawCell.lean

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

import Definitions.hex_c8.hex_15.Def_CVQC_GraphState_be85d556ba
import Definitions.hex_d8.hex_83.Def_CVQC_TargetCircuit_e2f86e6b01


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineRankedAuthenticatedRawCell


set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 16000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativePristinePhysicalSourceBranch protocolNativeGraphSourcePauliOnSeed
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput

private abbrev cvqcPrivate1_Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev cvqcPrivate1_Seed (m : ℕ) := (Fin m → Key) × Qubits m

private theorem cvqcPrivate1_canonicalRawCell_retained {S : QFHEScheme} {κ L K N : ℕ} {P : Prover}
    (pick : ℕ → Bool) (hFull : (rspSourceKeepWindows pick K N).before.length = K)
    {family : Fin (rspSourceKeepWindows pick K N).before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L (rspSourceKeepWindows pick K N) family)
    (hRequest : sourceRequestPrepares path.request = pick) :
    K ≤ (path.log K).retained.length := by
  have hSchedule : (rspSourceKeepWindows pick K N).before.map Prod.snd =
      rspKeptIndices (sourceRequestPrepares path.request) K N := by
    rw [hRequest]
    exact (rspSourceKeepWindows_spec pick K N).1
  exact (((path.retained_length K N (rspSourceKeepWindows_spec pick K N).2 hSchedule).trans hFull)).ge

/-- In each canonical raw cell of the exact ranked source chart, the
original marked sector vanishes on a failed original score or a different
marked record. On each admitted cell the exact source mean is the original
authenticated seed mean, with witnesses shared across output coordinates. -/
theorem protocolNativePristineCanonicalRawCell_authenticated {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config source geometry physicalBase bank retained : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source pubFamily)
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str) (reference : Question 9)
    {t : ℕ} (q : Fin t → Fin 4) :
    let x := commonInput lam C
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary referenceTape
    let originalSetup := protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix x).length plans
    ∀ (p : RSPPublicSetup) (hp : p = originalSetup),
    let hPublic : p.Valid :=
      hp.symm ▸ protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C (suffix x).length plans
    let r := p.side
    let _ : NeZero r := ⟨hPublic.2.2.2.1.ne'⟩
    let K := r*r
    let hK : p.modes.length = K := hPublic.2.2.2.2
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let cap := V.msgBound x
    let after := referenceTape.drop boundary
    ∀ (_advice : RSPPreparedSourceAdvice S p.security p.depth cap) (_hCode : p.evalCode = sourceCircuit.code)
      {packetSize data gates reports : ℕ} (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap →
    ∀ (hSize : m ≤ K) (bg : Fin N → Qubits p.bits × Qubits (p.bits+120))
      (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth),
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let windows := rspSourceKeepWindows pick K N
    ∀ (hFull : windows.before.length = K) (marks : Finset (RSPTagVertex r)),
    ∀ (T : Finset (Fin p.modes.length)) (majority : Bool) (sectorWord : ↥T → Qubits 9) (neg : Bool)
      (copied : Fin K → Bool) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let order := nativeSourcePristineRetainedOrder pick hFull
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let hSlot : m ≤ windows.before.length := hSize.trans hFull.symm.le
    let hSource : m ≤ (rspSourceKeepWindows pick p.modes.length N).before.length := by rw [hK]; exact hSlot
    let clock := (finCongr (Nat.min_eq_left hSource).symm).toEmbedding.trans
      (nativeSourceOriginalGraphAxisClock pick p.modes.length N m)
    let hFit : m ≤ (rspKeptIndices pick K N).length :=
      hSlot.trans (by rw [← (rspSourceKeepWindows_spec pick K N).1,List.length_map])
    let site := originalGraphRetainedAttemptEmbedding pick K N m hFit
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (_hRawMarked : ∀ i : ↥T, (family (Fin.cast (hK.trans hFull.symm) i.val)).isSome = true)
      (outside : {j : Fin N // j ∉ Set.range clock} → Qubits 2)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (first i.val) (next i.val) reference (windows.before.get i).1 (family i))
      (outsideTags : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
        windows.after),
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let baseAxis : Fin m → Qubits 2 := fun _ _ => false
    let baseReply : NativeSourcePristineSite r marks → Bool := fun _ => false
    let chart := nativeSourcePristineLabelEquiv r marks
    let baseTags := (nativeSourceExactTagTicketSplit e).symm
      ((fun v => (chart.symm ((initial,unchecked),baseReply) v).1),outsideTags)
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setupForAxes (active : Fin m → Qubits 2) := nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes active i))
    let baseSetup : Fin N → RSPAttemptSetupCoins p.bits := setupForAxes baseAxis baseTags
    let coins := rspSourceSectionCoins baseSetup cipher
    let request (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (setupForAxes active tag) cipher)
    let hAxis (active : Fin m → Qubits 2) (tape : Fin N → Fin 8 → Axis) :
        sourceRequestPrepares (request active tape) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes
        (rspSourceSectionCoins (setupForAxes active tape) cipher)).trans
      ((nativeSourceOriginalComputationSetup_controls bg (axes active) (fun _ _ => false) tape cipher
        p.calibration p.defect p.modes).1.trans
        (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tape (fun _ _ => Z) cipher
          p.calibration p.defect p.modes).1)
    let path (active : Fin m → Qubits 2) :=
      nativeSourcePristineComputationCell (S := S) (κ := p.security) (L := p.depth) (N := N) (r := r)
        P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        (nativeSourceWindowKeptAnchor (N := N) windows (fun _ => 0)) (request active) family hMarked raw tail outsideTags unchecked initial
    let base := path baseAxis baseReply
    let address := nativeSourceGraphPrefixAddresses hSize
    let marked := Finset.univ.filter (fun i : Fin m => address (.inl i) ∈ marks)
    let F := nativeSourceOriginalGraphPristineAnswerEquiv hSize marks
    let markedReply (j : ↥marked) := nativeSourceLowActiveKeptLabel (family (j.val.castLE hSlot))
      (base.raw (j.val.castLE hSlot)).2 0
    let activeReply (comp : NativeSourcePristineSite r marks → Bool) (j : {i : Fin m // i ∉ marked}) :=
      (F comp).1 ⟨j.val,by simpa only [marked,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let unused (comp : NativeSourcePristineSite r marks → Bool) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks (F comp).2 ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let tickets (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) (j : Fin m) :=
      ((active j,nativeSourceComputationMarkedAnswers marked markedReply (activeReply comp) j),pad j)
    let _answer (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4)
        (i : Fin windows.before.length) :=
      if hi : i.val < m then (tickets active comp pad ⟨i.val,hi⟩).1.2 else unused comp i
    let _replay (active : Fin m → Qubits 2) (comp : NativeSourcePristineSite r marks → Bool) (pad : Fin m → Qubits 4) :=
      rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site (tickets active comp pad) coins)
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // address (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let unusedByWord (u : Unused) (i : Fin windows.before.length) :=
      nativeSourceGraphUnusedReply hSize marks u ((rspTagVertexOrder r).symm (Fin.cast hFull i))
    let requestByTicket (c : Fin m → cvqcPrivate1_Ticket) := rspIndexedRequest p.calibration p.defect p.modes (originalGraphReticketCoins site c coins)
    let answerByWords (c : Fin m → cvqcPrivate1_Ticket) (u : Unused) (i : Fin windows.before.length) :=
      if hi : i.val < m then (c ⟨i.val,hi⟩).1.2 else unusedByWord u i
    let refill (c : Fin m → cvqcPrivate1_Ticket) (u : Unused) := base.withFreshLabels (requestByTicket c) (base.computationReplies (answerByWords c u))
    let pathKeep (axis : AxisBook) (comp : Comp) : K ≤ ((path axis comp).log K).retained.length :=
      cvqcPrivate1_canonicalRawCell_retained pick hFull (path axis comp) (hAxis axis _)
    let hKeep (c : Fin m → cvqcPrivate1_Ticket) (u : Unused) : K ≤ ((refill c u).log K).retained.length :=
      let hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins = pick :=
        (nativeSourceOriginalComputationSetup_controls bg (axes baseAxis) (fun _ _ => false) baseTags cipher
          p.calibration p.defect p.modes).1.trans
          (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) baseTags (fun _ _ => Z) cipher
            p.calibration p.defect p.modes).1
      cvqcPrivate1_canonicalRawCell_retained pick hFull (refill c u)
        ((nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes
          (originalGraphReticketCoins site c coins)).trans hPick)
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
    let X (c : Fin m → cvqcPrivate1_Ticket) (u : Unused) : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {(refill c u).orientationHistory (r := r) hFull (hKeep c u) input hInput false with copied := copied}
    let other (c : Fin m → cvqcPrivate1_Ticket) (u : Unused) (i : Fin (r*r)) :=
      ((refill c u).retained (Fin.cast hFull.symm i) true).marked
    let tailDensity (c : Fin m → cvqcPrivate1_Ticket) (u : Unused) := cast (congrArg (fun k => Matrix
        (Qubits (nativeSourceWidth P.n k)) (Qubits (nativeSourceWidth P.n k)) ℂ) hFull) (refill c u).trailing.2
    let recordedMajority := nativeSourceMajority r marks (nativeSourceCopiedOrientation marks copied)
    let physical (o : O) (axis : AxisBook) (comp : Comp) (pad : Pad) (mask : Mask) : ℂ :=
      let later := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
      let v := path axis comp
      let keep := pathKeep axis comp
      let log := (v.log K).withCheckedTags r marks tags
      let ρ := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags
      let reader : NativeSourceCanonicalBranchReader (S := S) P p N ℂ :=
        protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hSize later decode
          (fun i => if i = o then 1 else 0) t q
      nativeSourcePristineMarkedSectorBranch P p N hK T q reader majority sectorWord neg
        pick marks hFull family hMarked v keep copied tags log ρ
    let current (o : O) :=
      (Fintype.card AxisBook : ℝ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
        (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask, physical o axis comp pad mask
    let record := (recordedMajority,
      fun i : ↥T => nativeSourceLowActiveKeptLabel (family (Fin.cast (hK.trans hFull.symm) i.val))
        (base.raw (Fin.cast (hK.trans hFull.symm) i.val)).2,
      decide (nativeSourceMinorityPauliSign (nativeSourceMinoritySites r marks (nativeSourceCopiedOrientation marks copied)) q = -1))
    let passed := record = (majority,sectorWord,neg) ∧ rspAttemptChecks p.calibration p.defect K (base.log K) = true
    let priorLog := (base.log p.modes.length).withCheckedTags r marks tags
    ((¬ passed) → ∀ o : O, current o = 0) ∧
    (passed →
    ∃ (rl : cvqcPrivate1_Seed m → RSPAttemptLog) (rwitness : cvqcPrivate1_Seed m → Str × Transcript),
      (∀ seed, ProtocolSourceLogRealized S p cap ((rwitness seed).1.drop bits) (rl seed) (rwitness seed) ∧
        (rwitness seed).1.drop boundary = after ∧
        protocolRosterPlansFromTape lam C boundary (rwitness seed).1 = plans ∧
        originalRSPGraphSeed plans (rl seed) (rwitness seed).1 bits = seed ∧
        p.modes.length ≤ (rl seed).retained.length ∧ rspAttemptChecks p.calibration p.defect p.modes.length (rl seed) = true ∧
        rspVerifierTagMessage r (rl seed) = rspVerifierTagMessage r priorLog ∧
        ∀ raw, rspTagReplyAccepted r (rl seed) raw = rspTagReplyAccepted r priorLog raw) ∧
      ∀ o : O,
        let read (seed : cvqcPrivate1_Seed m) (u : Unused) : ℂ :=
          let c : Fin m → cvqcPrivate1_Ticket := originalRSPGraphSeedTickets mode seed.1
          protocolNativeGraphSourcePauliOnSeed (S := S) (κ := p.security) (L := p.depth) (r := r) (t := t) (I := I)
            front prior V P lam C (Nat.mul 2 N) bits decode o plans hSize
            (X c u) marks tags (other c u) (tailDensity c u) small (zeroState P.n) recordedMajority q (rwitness seed) (rl seed)
        current o =
        ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) • ((Fintype.card Unused : ℂ)⁻¹ • ∑ u : Unused,
          (Fintype.card (cvqcPrivate1_Seed m) : ℂ)⁻¹ • ∑ seed : cvqcPrivate1_Seed m,
            if (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (seed.1 j.val)).2) = markedReply then
              read seed u else 0)) := by
  intro x boundary plans originalSetup p hp hPublic r inst K hK N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    hSize bg cipher pick windows hFull marks T majority sectorWord neg copied tags order first next hSlot hSource clock hFit site e
    family hMarked hRawMarked outside raw outsideTags unchecked tail initial baseAxis baseReply chart baseTags axes setupForAxes baseSetup coins
    request hAxis path base address marked F markedReply activeReply unused tickets answer replay mode Comp Unused AxisBook Pad Mask
    unusedByWord requestByTicket answerByWords refill pathKeep hKeep small input hInput I X other tailDensity recordedMajority
    physical current record passed priorLog
  let _ : NeZero r := inst
  have hChart := nativeSourcePristineComputationCell_graphBase P p N m hK hSize reference (fun _ => 0) bg cipher
    hFull marks family hMarked outside raw outsideTags unchecked tail
  dsimp only at hChart
  have hPick := hChart.1
  have hRequest := hChart.2.1
  have hDecode := hChart.2.2.1
  have hPaths := hChart.2.2.2
  have hPath (axis : AxisBook) (comp : Comp) (pad : Pad) : path axis comp = refill (tickets axis comp pad) (F comp).2 :=
    (hPaths axis comp pad).1
  have hScore (axis : AxisBook) (comp : Comp) : rspAttemptChecks p.calibration p.defect K ((path axis comp).log K) =
      rspAttemptChecks p.calibration p.defect K (base.log K) :=
    (hPaths axis comp (fun _ _ => false)).2.1
  let later (pad : Pad) (mask : Mask) : Str := List.ofFn (originalRSPGraphSeedWord pad)++List.ofFn mask++after
  have hGuard (o : O) := protocolNativePristineMarkedRawCell_guarded front prior V P lam C p N hK plans hSize later decode o q
    T majority sectorWord neg pick marks hFull family hMarked hRawMarked base (pathKeep baseAxis baseReply) path pathKeep copied tags
    replay (fun axis comp pad => base.computationReplies (answer axis comp pad)) (fun axis comp pad => (hPaths axis comp pad).1) hScore
  refine ⟨fun hFail o => (hGuard o).trans (if_neg hFail),fun hPass => ?_⟩
  have hScoreMode : rspAttemptChecks p.calibration p.defect p.modes.length (base.log p.modes.length) = true :=
    (congrArg (fun k => rspAttemptChecks p.calibration p.defect k (base.log k)) hK).trans hPass.2
  have hAuthenticated := @protocolNativePristinePhysicalSourceBranch_authenticatedSchedule O _ _ S b front beforeCCZ prior V
    Pprep suffix setup offset config source geometry physicalBase bank retained pubFamily split tracks hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q p hp
  have hAdvised := @hAuthenticated advice hCode packetSize data gates reports hPackets hReport hNine
  have hMarksAuth := hAdvised marks
  have hTagsAuth := hMarksAuth tags
  have hCopiedAuth := hTagsAuth copied
  have hSetupAuth := hCopiedAuth baseSetup
  let cipherForAuth : Fin (rspAttemptCount p.calibration p.modes.length p.defect) →
      RSPAttemptCipherCoins S p.security p.depth := cipher
  let hAuthRead := @hSetupAuth cipherForAuth
  have hRecordedPick : rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins baseSetup cipherForAuth) = pick := hPick
  let hAuthOnSchedule := @hAuthRead pick hRecordedPick
  let hAtPath := @hAuthOnSchedule family base
  let hAtGeometry := hAtPath hSlot hFull hMarked
  let hAtSource := hAtGeometry hRequest hDecode hScoreMode
  let hResult := hAtSource small
  let rl := hResult.choose
  let rwitness := hResult.choose_spec.choose
  have hFamily := hResult.choose_spec.choose_spec.1
  have hOutput := hResult.choose_spec.choose_spec.2
  refine ⟨rl,rwitness,hFamily,fun o => ?_⟩
  refine (hGuard o).trans ((if_pos hPass).trans ?_)
  refine Eq.trans ?_ (hOutput o)
  apply congrArg (((Fintype.card AxisBook : ℂ)⁻¹) • ·)
  refine Finset.sum_congr rfl fun axis _ => Finset.sum_congr rfl fun comp _ => congrArg (((Fintype.card Pad : ℂ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun pad _ => congrArg (((Fintype.card Mask : ℂ)⁻¹) • ·) ?_
  refine Finset.sum_congr rfl fun mask _ => ?_
  let B := NativeSourceLowFixedPath P S p.security p.depth windows family
  let eval (v : B) (keep : K ≤ (v.log K).retained.length) :=
    protocolNativePristinePhysicalSourceBranch front prior V P lam C p N plans hSize (later pad mask) decode
      (fun i => if i = o then 1 else 0) t q pick marks hFull family hMarked v keep copied tags
      ((v.log K).withCheckedTags r marks tags)
      (NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags)
  have hEval (v w : B) (hv : K ≤ (v.log K).retained.length) (hw : K ≤ (w.log K).retained.length)
      (he : v = w) : eval v hv = eval w hw := by subst w; rfl
  exact hEval (path axis comp) (refill (tickets axis comp pad) (F comp).2) (pathKeep axis comp)
    (hKeep (tickets axis comp pad) (F comp).2) (hPath axis comp pad)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineSharedRawReference


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 15300

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate2_Density (n j : ℕ) := Matrix (Qubits (nativeSourceWidth n j)) (Qubits (nativeSourceWidth n j)) ℂ

/-- One arm of the original source, read before Bell on the exact full
retained path. Its raw coefficient uses the physical source record and
its score is the original source score. -/
noncomputable def nativeSourceOriginalGraphAxisReference
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hFull : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (calibration defect : ℕ) (right : Bool) : ℝ :=
  let input := amplitudeDensity (zeroState P.n)
  let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
  let X := {path.orientationHistory hFull hKeep input hInput right with copied := copied}
  let tail := cast (congrArg (cvqcPrivate2_Density P.n) hFull) path.trailing.2
  if rspAttemptChecks calibration defect (r*r) ((path.log (r*r)).withCheckedTags r marks tags) then
    ∑ j, refMass (liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags))
      (X.computationReferenceOperator marks tail j)
  else 0

theorem nativeSourceOriginalGraphAxisReference_nonneg
    {S : QFHEScheme} {κ L r : ℕ} [NeZero r] {P : Prover} {windows : RSPKeepWindows}
    {family : Fin windows.before.length → Option SourceDefectFamily}
    (path : NativeSourceLowFixedPath P S κ L windows family)
    (hFull : windows.before.length = r*r) (hKeep : r*r ≤ (path.log (r*r)).retained.length)
    (marks : Finset (RSPTagVertex r)) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
    (copied : Fin (r*r) → Bool) (calibration defect : ℕ) (right : Bool) :
    0 ≤ nativeSourceOriginalGraphAxisReference path hFull hKeep marks tags copied calibration defect right := by
  let input := amplitudeDensity (zeroState P.n)
  let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
  let X := {path.orientationHistory hFull hKeep input hInput right with copied := copied}
  let tail : cvqcPrivate2_Density P.n (r*r) := cast (congrArg (cvqcPrivate2_Density P.n) hFull) path.trailing.2
  let Ω := liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux marks tags)
  have hΩ : Ω.PosSemidef := liveReference_pos _ (X.graphSpectatorWorkspace_pos marks tags (zeroState P.n) rfl)
  by_cases hScore : rspAttemptChecks calibration defect (r*r) ((path.log (r*r)).withCheckedTags r marks tags) = true
  · let K := X.computationReferenceOperator marks tail
    have hValue : nativeSourceOriginalGraphAxisReference path hFull hKeep marks tags copied calibration defect right =
        ∑ j, refMass Ω (K j) := by
      simp only [nativeSourceOriginalGraphAxisReference,if_pos hScore]
      rfl
    rw [hValue]
    exact Finset.sum_nonneg fun j _ => (RCLike.nonneg_iff.mp ((hΩ.mul_mul_conjTranspose_same (K j)).trace_nonneg)).1
  · unfold nativeSourceOriginalGraphAxisReference
    rw [if_neg hScore]

/-- The reference of a full raw cell uses the original uniform source
axes and the exact multiplicity of pristine first replies. -/
noncomputable def nativeSourcePristineRawReferenceCell
    {S : QFHEScheme} {A : Type*} [Fintype A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (right : Bool)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    : NativeSourcePristineRawCellReader (S := S) (Y := ℝ) P p N K hK pick reference T f hFull :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let kept := nativeSourceWindowKeptAnchor windows anchor
    let initial : Tags := fun _ => ((Z,false),(Z,false))
    let Comp := NativeSourcePristineSite r marks → Bool
    let aWeight := (Fintype.card A : ℝ)⁻¹
    let path (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :=
      nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        kept (request x) family hMarked raw tail outside unchecked initial (fun _ => false)
    let hKeep (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :
        r*r ≤ ((path raw outside unchecked tail x).log (r*r)).retained.length := by
      let v := path raw outside unchecked tail x
      have hPrep : sourceRequestPrepares v.request = pick := hRequest x _
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) (r*r) N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick (r*r) N).1
      exact ((v.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
    fun raw outside unchecked tail s tags =>
      (Fintype.card Comp : ℝ) * (aWeight * ∑ x : A,
        nativeSourceOriginalGraphAxisReference (path raw outside unchecked tail x) hFull
          (hKeep raw outside unchecked tail x) marks tags s p.calibration p.defect right)

private theorem cvqcPrivate2_rawPositiveFold_reference_le {A Raw Other Unchecked Tail Orient Tags : Type*}
    [Fintype A] [Fintype Raw] [Fintype Other] [Fintype Unchecked] [Fintype Tail] [Fintype Orient] [Fintype Tags]
    (ok : Finset Orient) (w W c a : ℝ) (hw : 0 ≤ w) (hW : 0 ≤ W) (hc : 0 ≤ c) (ha : 0 ≤ a)
    (v : A → Raw → Other → Unchecked → Tail → Orient → Tags → ℝ)
    (hv : ∀ x raw outside unchecked tail s tags, 0 ≤ v x raw outside unchecked tail s tags) :
    w * (∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ s ∈ ok, W * ∑ tags, c * (a * ∑ x, v x raw outside unchecked tail s tags)) ≤
      a * ∑ x, w*c * ∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ tags, ∑ s, W * v x raw outside unchecked tail s tags := by
  let full := w * (∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ s, W * ∑ tags,
    c * (a * ∑ x, v x raw outside unchecked tail s tags))
  have hLe : w * (∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ s ∈ ok, W * ∑ tags,
      c * (a * ∑ x, v x raw outside unchecked tail s tags)) ≤ full := by
    apply mul_le_mul_of_nonneg_left _ hw
    refine Finset.sum_le_sum fun raw _ => Finset.sum_le_sum fun outside _ => Finset.sum_le_sum fun unchecked _ =>
      Finset.sum_le_sum fun tail _ => ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ =>
      mul_nonneg hW (Finset.sum_nonneg fun tags _ =>
        mul_nonneg hc (mul_nonneg ha (Finset.sum_nonneg fun x _ => hv x raw outside unchecked tail s tags))))
  refine hLe.trans_eq ?_
  unfold full
  simp only [Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Raw)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Other)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Unchecked)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Tail)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Tags)),
    Finset.sum_comm (s := (Finset.univ : Finset A)) (t := (Finset.univ : Finset Orient)),
    Finset.sum_comm (s := (Finset.univ : Finset Tags)) (t := (Finset.univ : Finset Orient))]
  refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun outside _ =>
    Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ => Finset.sum_congr rfl fun s _ =>
      Finset.sum_congr rfl fun tags _ => Finset.sum_congr rfl fun x _ => ?_
  ring

/-- The existing normalized mixed source reference on a named full
retained schedule and its actual original first-axis tape. -/
noncomputable def nativeSourcePristineMixedReferenceOnSchedule
    {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ tags, sourceRequestPrepares (request tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (right : Bool)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) : ℝ :=
    let r := p.side
    let windows := rspSourceKeepWindows pick (r*r) N
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    nativeSourcePristineMixedReferenceFold P S p.security p.depth pick reference marks hFull
      (sourceFirstDecoder p.evalCode) (nativeSourceWindowKeptAnchor windows anchor) request hRequest
      input hInput p.calibration p.defect right family hMarked initial

/-- Sweeping all original copied orientations removes the cutoff and
gives the original mixed positive reference averaged over the same
first-axis words. Every weight and the pristine-reply multiplicity
comes from the original source experiment. -/
theorem nativeSourcePristineRawCellFold_reference_le
    {S : QFHEScheme} {A : Type*} [Fintype A]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (pick : ℕ → Bool) (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x tags, sourceRequestPrepares (request x tags) = pick)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K))
    (f : ↥T → SourceDefectFamily) (right : Bool)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side)
    (t : ℝ) :
    nativeSourcePristineRawCellFold (S := S) P p N K hK pick reference T f hFull t
      (nativeSourcePristineRawReferenceCell (S := S) P p N K hK pick request hRequest reference anchor T f right hFull) ≤
    (Fintype.card A : ℝ)⁻¹ * ∑ a : A, nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK
      pick (request a) (hRequest a) reference anchor T f right hFull := by
  let r := p.side
  let windows := rspSourceKeepWindows pick (r*r) N
  let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
  let family (i : Fin windows.before.length) :=
    if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
  let hMarked : ∀ i, (family i).isSome = true ↔ (nativeSourcePristineRetainedOrder pick hFull).symm i ∈ marks :=
    (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
  let Tags := Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
  let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
    (first i.val) (next i.val) reference (windows.before.get i).1 (family i)
  let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
    (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
  let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
  let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
  let kept := nativeSourceWindowKeptAnchor windows anchor
  let initial : Tags := fun _ => ((Z,false),(Z,false))
  let Comp := NativeSourcePristineSite r marks → Bool
  let aWeight := (Fintype.card A : ℝ)⁻¹
  let path (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :=
    nativeSourcePristineComputationCell P pick reference marks hFull (sourceFirstDecoder p.evalCode)
      kept (request x) family hMarked raw tail outside unchecked initial (fun _ => false)
  let hKeep (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail) (x : A) :
      r*r ≤ ((path raw outside unchecked tail x).log (r*r)).retained.length := by
    let v := path raw outside unchecked tail x
    have hPrep : sourceRequestPrepares v.request = pick := hRequest x _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) (r*r) N := by
      rw [hPrep]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    exact ((v.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hFull).ge
  let C := Fintype.card Comp
  let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder r).toEmbedding)
  let Orient := Fin (r*r) → Bool
  let ok := (Finset.univ : Finset Orient).filter
    (fun s => (tagMinority marks (nativeSourceCopiedOrientation marks s) : ℝ) < t)
  let v (x : A) (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail)
      (s : Orient) (tags : Tags) :=
    nativeSourceOriginalGraphAxisReference (path raw outside unchecked tail x) hFull
      (hKeep raw outside unchecked tail x) marks tags s p.calibration p.defect right
  have hV (x : A) (raw : ∀ i, Background i) (outside : Other) (unchecked : Unchecked) (tail : Tail)
      (s : Orient) (tags : Tags) : 0 ≤ v x raw outside unchecked tail s tags :=
    nativeSourceOriginalGraphAxisReference_nonneg _ hFull _ marks tags s p.calibration p.defect right
  have hW : 0 ≤ W := by unfold W nativeSourceFixedOrientationWeight; positivity
  have hMix (x : A) :
      nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK
        pick (request x) (hRequest x) reference anchor T f right hFull =
        w*C * ∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ tags, ∑ s, W * v x raw outside unchecked tail s tags := by
    unfold nativeSourcePristineMixedReferenceOnSchedule nativeSourcePristineMixedReferenceFold
    dsimp only
    apply congrArg ((w*(C : ℝ)) * ·)
    refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun outside _ =>
      Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ => ?_
    unfold nativeSourceScoredMixedComputationReferenceMass
    refine Finset.sum_congr rfl fun tags _ => Finset.sum_congr rfl fun s _ => ?_
    change W * _ = W * _
    apply congrArg (W * ·)
    unfold v nativeSourceOriginalGraphAxisReference
    rfl
  rw [show (Fintype.card A : ℝ)⁻¹ * (∑ x : A, nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK
    pick (request x) (hRequest x) reference anchor T f right hFull) =
      aWeight * ∑ x, w*C * ∑ raw, ∑ outside, ∑ unchecked, ∑ tail, ∑ tags, ∑ s, W * v x raw outside unchecked tail s tags by
        simp only [hMix,aWeight]]
  exact cvqcPrivate2_rawPositiveFold_reference_le ok w W C aWeight (by positivity) hW (by positivity) (by positivity) v hV

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourDecoratedOuter


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 11200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate3_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate3_OuterBasis (v d : ℕ) (jobs : List PreparationTreeKind) (S : Type*) :=
  FourOriginalRosterWords d (originalRosterWidth jobs v) (cvqcPrivate3_Cuts jobs d) × ((OriginalRosterCCZRows v d jobs → Bool) × S)

/-- The decoration replies retain an outer operator shared by all private
refinements of a fixed visible Four graph record. Their total reference
mass is exactly the reference mass at that Four record. -/
theorem originalGraphFour_decoratedOuter_common
    {v d bits bits' base ambient source₁ source₂ gates reports : ℕ}
    {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes tapes' keys keys' : List Str}
    (L : FourRosterReplay v d bits base ambient source₁ gates reports π jobs tapes keys)
    (R : FourRosterReplay v d bits' base ambient source₂ gates reports π' jobs tapes' keys')
    (hPlace : L.originalWirePlacement = R.originalWirePlacement)
    {S : Type*} [Fintype S] [DecidableEq S]
    (P : Prover) (cap start count : ℕ)
    (η : S → ℂ) (G : Matrix (Qubits P.n) (cvqcPrivate3_OuterBasis v d jobs S) ℂ) :
    let A := OriginalRosterAfterFourCCZWords v d jobs
    let Ω := L.originalRosterAfterFourCCZPlacement * nativePacketUniformReference A * L.originalRosterAfterFourCCZPlacementᴴ
    let outer₀ := L.originalRosterAfterFourCCZOuter η G
    let outer₁ := R.originalRosterAfterFourCCZOuter η G
    let left (a : Path P start count) :=
      (adaptivePathKraus P (L.originalRosterPublicDecorationNext cap) start count a [] * outer₀).submatrix
        id L.originalRosterAfterFourCCZDecoration
    let right (a : Path P start count) :=
      (adaptivePathKraus P (R.originalRosterPublicDecorationNext cap) start count a [] * outer₁).submatrix
        id R.originalRosterAfterFourCCZDecoration
    (∀ a, left a = right a) ∧ (∑ a : Path P start count, refMass Ω (left a)) = refMass Ω outer₀ := by
  intro A Ω outer₀ outer₁ left right
  have hOuter : outer₀ = outer₁ := L.originalRosterAfterFourCCZOuter_eq_of_wirePlacement R hPlace η G
  have hNext := L.originalRosterPublicDecorationNext_eq_of_wirePlacement R hPlace cap
  have hDec := L.originalRosterAfterFourCCZDecoration_eq_of_wirePlacement R hPlace
  let K (a : Path P start count) := adaptivePathKraus P (L.originalRosterPublicDecorationNext cap) start count a []
  refine ⟨?_,?_⟩
  · intro a
    unfold left right
    rw [hOuter,hNext,hDec]
  · have hMass (a : Path P start count) : refMass Ω (left a) = refMass Ω (K a * outer₀) :=
      L.originalRosterAfterFourCCZDecoration_refMass (K a * outer₀)
    rw [Finset.sum_congr rfl (fun a _ => hMass a)]
    exact refMass_complete_outer Ω outer₀ K (adaptivePathKraus_gram P (L.originalRosterPublicDecorationNext cap) start count [])

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPhysicalAverage


set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate4_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate4_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate4_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate4_Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C) → ZMod 2 × ZMod 2
private abbrev cvqcPrivate4_RootPads (lam : ℕ) (C : TargetCircuit) := TargetOriginalFourRootPads (cvqcPrivate4_V lam C) lam C
private abbrev cvqcPrivate4_Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate4_Jobs lam C).length, Fin ((cvqcPrivate4_Jobs lam C)[j].realCopies (cvqcPrivate4_D lam C)) →
    (Fin ((cvqcPrivate4_Jobs lam C)[j].resourceRows (cvqcPrivate4_V lam C)) → ZMod 2) → ℂ
private abbrev cvqcPrivate4_Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (cvqcPrivate4_Jobs lam C)).length → Fin (14^cvqcPrivate4_D lam C) → Bool
private abbrev cvqcPrivate4_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate4_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ
private abbrev cvqcPrivate4_Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks

variable {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit}

private abbrev cvqcPrivate4_Pads (A : cvqcPrivate4_Boundary Vfy beforeCCZ Pprep split tracks lam C) :=
  A.run.originalCCZForestSlots lam C 0 A.member → Pad (Positions (cvqcPrivate4_V lam C))
private abbrev cvqcPrivate4_Family (A : cvqcPrivate4_Boundary Vfy beforeCCZ Pprep split tracks lam C) :=
  OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy (commonInput lam C) (beforeCCZ.rounds (commonInput lam C))
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev cvqcPrivate4_Replay (ambient lam : ℕ) (C : TargetCircuit) (bits base sourceRounds : ℕ)
    (π : Equiv.Perm (Fin (3*7^cvqcPrivate4_V lam C))) (tapes keys : List Str) :=
  FourRosterReplay (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) bits base ambient sourceRounds
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (cvqcPrivate4_Jobs lam C) tapes keys

private theorem cvqcPrivate4_weightedDecorationAverage {Q U W : Type*} [Fintype Q] [Fintype U] [Fintype W]
    {K : Q → Type*} [∀ q, Fintype (K q)] (E : ∀ q, K q ≃ U × W)
    (kept : U → W → ℂ) (read : Q → U → W → ℂ) (normalized : ∀ q, K q → ℂ) (weight : Q → ℂ)
    (hRead : ∀ u w, kept u w = ∑ q, read q u w)
    (hNormalize : ∀ q p, read q (E q p).1 (E q p).2 = weight q * normalized q p) :
    (Fintype.card U : ℂ)⁻¹ * ∑ u, (Fintype.card W : ℂ)⁻¹ * ∑ w, kept u w =
      ∑ q : Q, weight q * ((Fintype.card (K q) : ℂ)⁻¹ * ∑ p, normalized q p) := by
  let a := (Fintype.card U : ℂ)⁻¹
  let b := (Fintype.card W : ℂ)⁻¹
  calc
    _ = a * ∑ u, ∑ q, b * ∑ w, read q u w := by
      apply congrArg (a * ·)
      refine Finset.sum_congr rfl fun u _ => ?_
      simp_rw [hRead]
      rw [Finset.sum_comm,Finset.mul_sum]
    _ = ∑ q, a * ∑ u, b * ∑ w, read q u w := by
      simp only [Finset.mul_sum,mul_assoc]
      exact Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun q _ => ?_
      let f (p : U × W) := read q p.1 p.2
      have hAvg : (Fintype.card (K q) : ℂ)⁻¹ * (∑ p, f (E q p)) = a * ∑ u, b * ∑ w, read q u w := by
        rw [(E q).sum_comp f,Fintype.card_congr (E q),Fintype.card_prod,Nat.cast_mul,mul_inv_rev,Fintype.sum_prod_type]
        unfold a b
        rw [← Finset.mul_sum,← mul_assoc,mul_comm (Fintype.card W : ℂ)⁻¹]
      refine hAvg.symm.trans ?_
      simp_rw [f,hNormalize,← Finset.mul_sum]
      rw [mul_left_comm]

/-- The exact original post-Four output, with the private graph and
Four root keys replaced by the original uniform physical CCZ pad word
at each genuine decoration reply. -/
def ProtocolNativeGraphFourPhysicalAverageSpec
    (prior : ClassicalVerifier) (bank retained offset : Str → Str)
    {bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^cvqcPrivate4_V lam C))} {tapes : List Str}
    {Q : Type*} [Fintype Q] (P : Prover)
    (A : Q → cvqcPrivate4_Boundary Vfy beforeCCZ Pprep split tracks lam C) (L : ∀ q, cvqcPrivate4_Family (A q))
    (hDepth : 0 < cvqcPrivate4_D lam C) (slots : cvqcPrivate4_Slots lam C)
    (columns : cvqcPrivate4_Cols lam C) (fault : cvqcPrivate4_Fault lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (G : Q → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
    (kept : cvqcPrivate4_Graph lam C → cvqcPrivate4_RootPads lam C → cvqcPrivate4_Output lam C) (read : Q → cvqcPrivate4_Graph lam C → cvqcPrivate4_RootPads lam C → cvqcPrivate4_Output lam C) : Prop :=
  let start := beforeCCZ.rounds (commonInput lam C)
  let placed (q : Q) := (A q).run.targetOriginalCCZForestPlace (A q).layout (A q).jobs (A q).roster hDepth (A q).seed
  let chart (q : Q) := (A q).run.originalCCZForestPlaceOn (placed q) ((A q).run.originalCCZForestSlots lam C 0 (A q).member)
  let blank (q : Q) (x : Qubits (Pprep lam C).n) : ℂ := if (ambientPacketBasis (chart q) x).2 = (fun _ => false) then 1 else 0
  let fresh (q : Q) := targetOriginalFreshPacketPlacement (A q).layout (A q).run (A q).jobs (A q).roster hDepth (A q).seed
  let marked (q : Q) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
    fault ((A q).run.originalCCZForestStartJobIndex (A q).jobs j)
  let leaf (q : Q) := (A q).run.originalCCZForestStartGraphLeaf (A q).jobs columns (marked q)
  let clear (q : Q) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
    Sum.elim (leaf q j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
  let weight (q : Q) := (A q).run.originalCCZForestStartGraphWeight (A q).jobs columns
  let normalized (q : Q) (p : cvqcPrivate4_Pads (A q)) :=
    let W := (L q).witness p
    let ψ := (A q).run.originalCCZForestPureKet W.layout (A q).jobs 0 (A q).member
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots (clear q)
      (occupiedPadValue p) order (fresh q) (fun _ _ => 1) (blank q)
    protocolNativeRetainedFourOutput Vfy lam C P start W.tape W.prior (amplitudeDensity (G q *ᵥ ψ))
  (∀ c root, kept c root = ∑ q, read q c root) →
  (∀ i l, fault i l = false →
    let a := originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) i
    ∃ c : ℂ, columns a (originalCCZRosterLeafIndex (cvqcPrivate4_D lam C) i l) = c •
      (cvqcPrivate4_Jobs lam C)[a].plainResourceColumn (cvqcPrivate4_V lam C) ((secrets tapes).getD a.val false) π) →
  (∀ q (p : cvqcPrivate4_Pads (A q)),
    let word := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
    let W := (L q).witness p
    ∃ (keys : List Str) (F : cvqcPrivate4_Replay (Pprep lam C).n lam C bits base sourceRounds π tapes keys),
      (A q).run.SuffixGeometryEq W.run ∧
      ProtocolOriginalForestTargetData prior bank retained offset (A q).layout.place order slots W ((L q).fresh p) ∧
      W.layout.MatchesFourData bits base sourceRounds π tapes keys ∧
      read q word.1 word.2 = protocolNativeRetainedFourOutput Vfy lam C P start W.tape W.prior
        (amplitudeDensity (G q *ᵥ F.originalRosterAfterFourCCZDecoratedCipher
          (originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns)))) →
  (∀ q, (A q).run.OriginalCCZForestClearInvariant (marked q) 0 (clear q) ∧ 0 ≤ weight q) ∧
  (Fintype.card (cvqcPrivate4_Graph lam C) : ℂ)⁻¹ • ∑ c : cvqcPrivate4_Graph lam C, (Fintype.card (cvqcPrivate4_RootPads lam C) : ℂ)⁻¹ • ∑ root, kept c root =
    ∑ q : Q, (weight q : ℂ) • ((Fintype.card (cvqcPrivate4_Pads (A q)) : ℂ)⁻¹ • ∑ p, normalized q p)

/-- The exact original admitted decoration read enters the CCZ forest
on its normalized plaintext product and unrestricted initial pads. -/
theorem protocolNativeGraphFour_physicalAverage
    {prior : ClassicalVerifier} {bank retained offset context seed : Str → Str}
    {bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^cvqcPrivate4_V lam C))} {tapes : List Str}
    {Q : Type*} [Fintype Q] (P : Prover)
    (A : Q → cvqcPrivate4_Boundary Vfy beforeCCZ Pprep split tracks lam C) (L : ∀ q, cvqcPrivate4_Family (A q))
    (hSeed : TargetInitialFromViewSpec context seed) (hDepth : 0 < cvqcPrivate4_D lam C) (slots : cvqcPrivate4_Slots lam C)
    (columns : cvqcPrivate4_Cols lam C) (fault : cvqcPrivate4_Fault lam C) (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (G : Q → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
    (kept : cvqcPrivate4_Graph lam C → cvqcPrivate4_RootPads lam C → cvqcPrivate4_Output lam C) (read : Q → cvqcPrivate4_Graph lam C → cvqcPrivate4_RootPads lam C → cvqcPrivate4_Output lam C) :
    ProtocolNativeGraphFourPhysicalAverageSpec prior bank retained offset (bits := bits) (base := base) (sourceRounds := sourceRounds)
      (π := π) (tapes := tapes) P A L hDepth slots columns fault order G kept read := by
  delta ProtocolNativeGraphFourPhysicalAverageSpec
  intro start placed chart blank fresh marked leaf clear weight normalized hKept hClean hRows
  let word (q : Q) (p : cvqcPrivate4_Pads (A q)) := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
  have hCell (q : Q) (p : cvqcPrivate4_Pads (A q)) :
      ((A q).run.OriginalCCZForestClearInvariant (marked q) 0 (clear q) ∧ 0 ≤ weight q) ∧
      read q (word q p).1 (word q p).2 = (weight q : ℂ) • normalized q p := by
    obtain ⟨keys,F,hGeometry,hData,hRecord,hRead⟩ := hRows q p
    have hSecret (a : Fin (cvqcPrivate4_Jobs lam C).length) : (secrets tapes).getD a.val false = F.originalJobSecret a := by
      have hRows : (secrets tapes).length = (cvqcPrivate4_Jobs lam C).length :=
        (List.length_map (fun w : Str => w.getD 0 false)).trans F.rows.symm
      exact List.getD_eq_getElem _ _ (hRows.symm ▸ a.isLt)
    have hCleanF (j : Fin (cczRootJobIndices (A q).run.jobs).length) (l : Fin (14^cvqcPrivate4_D lam C))
        (h : marked q j l = false) :
        let i := (A q).run.originalCCZForestStartJobIndex (A q).jobs j
        let a := originalCCZRosterJobIndex (cvqcPrivate4_Jobs lam C) i
        ∃ c : ℂ, columns a (originalCCZRosterLeafIndex (cvqcPrivate4_D lam C) i l) = c •
          (cvqcPrivate4_Jobs lam C)[a].plainResourceColumn (cvqcPrivate4_V lam C) (F.originalJobSecret a) π := by
      intro i a
      rw [← hSecret]
      exact hClean i l h
    obtain ⟨hInv,hWeight,hDyad⟩ := protocolNativeGraphFour_physicalStartRow (A q) (L q) p F hSeed hDepth
      slots columns (marked q) order hGeometry hData hRecord hCleanF
    let W := (L q).witness p
    let effect := protocolNativeRetainedFourOutput Vfy lam C P start W.tape W.prior
    have hEval := congrArg effect (hDyad P.n (G q))
    refine ⟨⟨hInv,hWeight⟩,hRead.trans ?_⟩
    exact hEval.trans (map_smul effect (weight q : ℂ) _)
  refine ⟨fun q => (hCell q (fun _ => ⟨0,0⟩)).1,?_⟩
  funext z
  simp only [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
  let E (q : Q) := originalGraphFourStartPadEquiv (A q).run (A q).jobs (A q).member
  refine cvqcPrivate4_weightedDecorationAverage (K := fun q => cvqcPrivate4_Pads (A q)) E (fun c root => kept c root z)
    (fun q c root => read q c root z) (fun q p => normalized q p z) (fun q => (weight q : ℂ)) ?_ ?_
  · intro c root
    rw [hKept,Finset.sum_apply]
  · intro q p
    have h := congrArg (fun f : cvqcPrivate4_Output lam C => f z) (hCell q p).2
    simp only [Pi.smul_apply,smul_eq_mul] at h
    exact h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourPhysicalStart


set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys

private abbrev cvqcPrivate5_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate5_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate5_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate5_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate5_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate5_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate5_Key (n : ℕ) := cvqcPrivate5_Word n × cvqcPrivate5_Word n
private abbrev cvqcPrivate5_Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : cvqcPrivate5_FourJobs (cvqcPrivate5_Jobs lam C), Fin (4^cvqcPrivate5_D lam C) → cvqcPrivate5_Key (originalRosterWidth (cvqcPrivate5_Jobs lam C) (cvqcPrivate5_V lam C) j)
private abbrev cvqcPrivate5_CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (cvqcPrivate5_Jobs lam C) → ZMod 2 × ZMod 2
private abbrev cvqcPrivate5_Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate5_Jobs lam C).length, Fin ((cvqcPrivate5_Jobs lam C)[j].realCopies (cvqcPrivate5_D lam C)) →
    (Fin ((cvqcPrivate5_Jobs lam C)[j].resourceRows (cvqcPrivate5_V lam C)) → ZMod 2) → ℂ
private abbrev cvqcPrivate5_Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (cvqcPrivate5_Jobs lam C)).length → Fin (14^cvqcPrivate5_D lam C) → Bool

private theorem cvqcPrivate5_originalRosterSamePlacement
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys₁ keys₂ : List Str}
    (P : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys₁)
    (Q : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys₂) :
    P.originalWirePlacement = Q.originalWirePlacement :=
  preparationRosterWirePlacement_eq_of_publicSelection v d base ambient jobs bits sourceRounds bits sourceRounds
    π π tapes keys₁ tapes keys₂ P.rows Q.rows P.fits Q.fits P.keyCount Q.keyCount (fun _ => rfl)

private abbrev cvqcPrivate5_InitialBoundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (lam : ℕ) (C : TargetCircuit) :=
  OriginalCCZBoundaryRealization (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks

private theorem cvqcPrivate5_physicalStart_geometry
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam bits base sourceRounds : ℕ} {C : TargetCircuit} {bank retained : Str → Str} {keys keys₀ tapes : List Str}
    {π : Equiv.Perm (Fin (3*7^cvqcPrivate5_V lam C))}
    (A W : cvqcPrivate5_InitialBoundary Vfy beforeCCZ Pprep split tracks lam C)
    (F : FourRosterReplay (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (cvqcPrivate5_Jobs lam C) tapes keys)
    (F₀ : FourRosterReplay (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (cvqcPrivate5_Jobs lam C) tapes keys₀)
    {tape reference : Str} {first : ℕ} {original : Transcript} {c : cvqcPrivate5_CCZ lam C} {root : TargetOriginalFourRootPads (cvqcPrivate5_V lam C) lam C}
    (m : ProtocolNativeGraphFourAdmittedBoundary (prior := prior) W bank retained tape reference first original
      F.targetAcceptedLayout π (FourRosterReplay.secrets tapes) F.slots c root)
    (hPlaceA : A.layout.place = F₀.originalWirePlacement)
    (hPermA : A.layout.perm = flatTrapPermutation A.run.π)
    (hCodeA : flatTrapPermutation A.run.π = π) (hOrdersA : A.run.orders = FourRosterReplay.secrets tapes)
    (hClock : prior.rounds (commonInput lam C) =
      beforeCCZ.rounds (commonInput lam C)+protocolCCZDistillationRounds lam C) :
    A.run.SuffixGeometryEq W.run ∧ W.layout.place = A.layout.place ∧
      beforeCCZ.rounds (commonInput lam C)+W.run.horizon = prior.rounds (commonInput lam C) ∧
      ProtocolOriginalForestTargetView prior bank retained W := by
  have hLayout := m.layout_eq
  have hLayoutPlace := congrArg
    (fun B : TargetAcceptedLayout (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (Pprep lam C).n lam C => B.place) hLayout
  have hOwnPlace : W.layout.place = F.originalWirePlacement := hLayoutPlace
  have hPlace : W.layout.place = A.layout.place := hOwnPlace.trans ((cvqcPrivate5_originalRosterSamePlacement F F₀).trans hPlaceA.symm)
  have hOrders : A.run.orders = W.run.orders := hOrdersA.trans m.orders_eq.symm
  have hLayoutPerm := congrArg
    (fun B : TargetAcceptedLayout (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (Pprep lam C).n lam C => B.perm) hLayout
  have hPerm : W.layout.perm = flatTrapPermutation W.run.π := hLayoutPerm.trans m.permutation_eq.symm
  have hCommonPerm : A.layout.perm = W.layout.perm := hPermA.trans (hCodeA.trans (m.permutation_eq.symm.trans hPerm.symm))
  have hGeom := A.layout.originalCCZSuffixGeometry_eq W.layout A.run W.run A.jobs W.jobs
    hPermA hPerm A.roster W.roster hPlace.symm hCommonPerm hOrders
  have hEnd : beforeCCZ.rounds (commonInput lam C)+W.run.horizon = prior.rounds (commonInput lam C) :=
    (congrArg (beforeCCZ.rounds (commonInput lam C)+·) m.horizon_eq).trans hClock.symm
  exact ⟨hGeom,hPlace,hEnd,hPerm,hEnd.le,m.read⟩

/-- The original physical CCZ start covers every unopened CCZ and
retained Four root pad with the same geometry and the actual replay data. -/
def ProtocolNativeGraphFourPhysicalStartSpec
    (S : QFHEScheme) (b : ℕ) (front beforeCCZ prior Vfy : ClassicalVerifier) {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase bank retained : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (w : cvqcPrivate5_CCZ lam C → cvqcPrivate5_Leaves lam C → Str × Transcript) (pub : cvqcPrivate5_CCZ lam C → Transcript → Str)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourReportSlots lam C) : Prop :=
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let jobs := cvqcPrivate5_Jobs lam C
    let v := cvqcPrivate5_V lam C
    let d := cvqcPrivate5_D lam C
    let N := cvqcPrivate5_Cuts jobs d
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let deco := start+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let last := beforeCCZ.rounds x
    let first := (offset x).length
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate5_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let book := fourOriginalRosterKeyEquiv d width pattern
    let tapes := protocolPreparationRunTapes lam C first reference
    let π := protocolPrivatePermutation lam C first reference
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C first reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let targetOrder (i : TargetCCZIndex lam C) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C first reference)
    prior.rounds x = last+protocolCCZDistillationRounds lam C →
    (∀ tape (q : Transcript), q.length < prior.rounds x → Vfy.next (Vfy.view x tape q) = prior.next (prior.view x tape q)) →
    ∀ (css : ∀ i : cvqcPrivate5_FourJobs jobs, AddSubgroup (cvqcPrivate5_Word (width i)))
      (_hCSS : ∀ (i : cvqcPrivate5_FourJobs jobs) (y : Fin 3 → cvqcPrivate5_Word (width i)),
        let j := originalRosterJobIndex jobs i
        preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
          (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y)
      (columns : cvqcPrivate5_Cols lam C) (fault : cvqcPrivate5_Fault lam C)
      (_hClean : ∀ i l, fault i l = false →
        let j := originalCCZRosterJobIndex jobs i
        ∃ s : ℂ, columns j (originalCCZRosterLeafIndex d i l) = s •
          jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π)
      (disclosure : Str) (a : Path P cut 1) (raw : Path P start N) (q : Path P deco count)
      (measured : cvqcPrivate5_CCZ lam C → ∀ j : cvqcPrivate5_FourJobs jobs, Fin (fourTreeNodeOrder d).length → cvqcPrivate5_Key (3*width j)),
      let referencePast (c : cvqcPrivate5_CCZ lam C) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2
      let accepts (c : cvqcPrivate5_CCZ lam C) := (originalRosterReadPath (v := v) (d := d) (jobs := jobs) P
        (pub c) start (beforeCCZ.msgBound x) (referencePast c) raw css).passes 0 N
          (fourOriginalRosterMeasuredEquiv width (measured c))
      let origin (c : cvqcPrivate5_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := w c (book.symm (root,measured c))
      let next (c : cvqcPrivate5_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) (tr : Transcript) :=
        (Vfy.next (Vfy.view x (origin c root).1 tr)).take (Vfy.msgBound x)
      let preDecoration (c : cvqcPrivate5_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
        let seed := origin c root
        let disclosed := adaptiveResourceHistory P (next c root) cut 1 a seed.2
        adaptiveResourceHistory P (pub c) start N raw disclosed
      let original (c : cvqcPrivate5_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
        adaptiveResourceHistory P (next c root) deco count q (preDecoration c root)
      let record (key : cvqcPrivate5_CCZ lam C × TargetOriginalFourRootPads v lam C)
          (B : TargetAcceptedLayout v d (Pprep lam C).n lam C) :=
        let source := origin key.1 key.2
        B.MatchesFourData bits (physicalBase x).length sourceRounds π tapes
          (protocolCCZRecordedKeys S Vfy lam C first source.1 source.2 setup) ∧
        adaptivePathKraus P (next key.1 key.2) deco count q (preDecoration key.1 key.2) =
          adaptivePathKraus P ((B.fourReplay g r hSlots).originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q []
      (∀ c, accepts c) →
      ∃ (A : OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x last g r 0 split tracks)
        (L : OriginalCCZPhysicalBoundaryFamily A.run A.member 0 Vfy x last g r split tracks lam C),
        (∃ (keys : List Str) (F : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds
            g r π jobs tapes keys),
          A.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes keys ∧
          A.layout.place = F.originalWirePlacement) ∧
        A.seed = NativeCCZKeyState.initial (Pprep lam C).n A.run.nodes ∧
        A.layout.perm = flatTrapPermutation A.run.π ∧ flatTrapPermutation A.run.π = π ∧
        A.run.orders = FourRosterReplay.secrets tapes ∧ A.tape.drop first = reference.drop first ∧
        (∀ p, A.run.SuffixGeometryEq (L.witness p).run) ∧
        (∀ p, (L.witness p).run.orders = A.run.orders ∧
          (L.witness p).run.orders = FourRosterReplay.secrets (L.witness p).layout.tapes) ∧
        ∀ p,
          let key := originalGraphFourStartPadWord A.run A.jobs A.member p
          let W := L.witness p
          W.tape = (origin key.1 key.2).1 ∧ W.prior = original key.1 key.2 ∧
          W.tape.drop first = reference.drop first ∧
          ProtocolOriginalForestTargetData prior bank retained offset A.layout.place targetOrder hSlots W (L.fresh p) ∧
          record key W.layout ∧ (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true

/-- A passing strict original Four row supplies the entire physical
pad family for the original CCZ fold. -/
theorem protocolNativeGraphFour_physicalStart
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase bank retained : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (hStarts : ProtocolNativeGraphFourAdmittedPadStarts (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ)
      (prior := prior) (Vfy := Vfy) (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase)
      (family := family) bank retained split tracks lam C P reference)
    (w : cvqcPrivate5_CCZ lam C → cvqcPrivate5_Leaves lam C → Str × Transcript) (pub : cvqcPrivate5_CCZ lam C → Transcript → Str)
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourReportSlots lam C) :
    ProtocolNativeGraphFourPhysicalStartSpec S b front beforeCCZ prior Vfy (Pprep := Pprep) (suffix := suffix)
      (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained) (family := family)
      (split := split) (tracks := tracks) lam C P reference w pub hSlots := by
  delta ProtocolNativeGraphFourPhysicalStartSpec
  intro x cut start jobs v d N g r deco count last first width pattern book tapes π setup sourceRounds bits targetOrder
    hClock hNext css hCSS columns fault hClean disclosure a raw q measured referencePast accepts origin next preDecoration original record hAll
  let starts (c : cvqcPrivate5_CCZ lam C) :=
    hStarts hClock hNext w pub hSelected css hCSS columns fault hClean disclosure a raw c (measured c) (hAll c)
  let zero : TargetOriginalFourRootPads v lam C := fun _ => 0
  obtain ⟨F₀,_,_,firstStart⟩ := starts (fun _ => 0) zero
  obtain ⟨_,_,A,aMeta⟩ := firstStart q
  have hALayout := aMeta.layout_eq
  have hAPlace := congrArg (fun B : TargetAcceptedLayout v d (Pprep lam C).n lam C => B.place) hALayout
  have hALayoutPerm := congrArg (fun B : TargetAcceptedLayout v d (Pprep lam C).n lam C => B.perm) hALayout
  have hAPerm : A.layout.perm = flatTrapPermutation A.run.π := hALayoutPerm.trans aMeta.permutation_eq.symm
  have entry (anchor : cvqcPrivate5_InitialBoundary Vfy beforeCCZ Pprep split tracks lam C)
      (hAnchorPlace : anchor.layout.place = F₀.originalWirePlacement)
      (hAnchorPerm : anchor.layout.perm = flatTrapPermutation anchor.run.π)
      (hAnchorCode : flatTrapPermutation anchor.run.π = π)
      (hAnchorOrders : anchor.run.orders = FourRosterReplay.secrets tapes)
      (key : cvqcPrivate5_CCZ lam C × TargetOriginalFourRootPads v lam C) :
      ∃ W : cvqcPrivate5_InitialBoundary Vfy beforeCCZ Pprep split tracks lam C,
        W.seed = NativeCCZKeyState.initial (Pprep lam C).n W.run.nodes ∧
        W.run.originalCCZForestStartPads W.layout W.jobs hSlots =
          targetOriginalForestPhysicalPadEquiv W.run (targetOriginalForestPadBanks W.run W.jobs key) ∧
        W.tape = (origin key.1 key.2).1 ∧ W.prior = original key.1 key.2 ∧
        W.tape.drop first = reference.drop first ∧ anchor.run.SuffixGeometryEq W.run ∧ W.layout.place = anchor.layout.place ∧
        last+W.run.horizon = prior.rounds x ∧ ProtocolOriginalForestTargetView prior bank retained W ∧
        W.layout.originalTargetCCZOrder = targetOrder ∧
        W.run.orders = anchor.run.orders ∧ W.run.orders = FourRosterReplay.secrets W.layout.tapes ∧
        record key W.layout ∧ (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true := by
    obtain ⟨F,_,_,row⟩ := starts key.1 key.2
    obtain ⟨hPassed,hOperator,W,m⟩ := row q
    have h := cvqcPrivate5_physicalStart_geometry anchor W F F₀ m hAnchorPlace hAnchorPerm hAnchorCode hAnchorOrders hClock
    have hLayout := m.layout_eq
    have hOrder := congrArg
      (fun L : TargetAcceptedLayout v d (Pprep lam C).n lam C => FourRosterReplay.secrets L.tapes) hLayout
    have hMatches : record key F.targetAcceptedLayout := ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,hOperator⟩
    have hRecord : record key W.layout := Eq.mpr (congrArg (record key) hLayout) hMatches
    have hAdmitted : (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true := by
      rw [m.tape_eq,m.prior_eq]
      exact hPassed
    exact ⟨W,m.initial_eq,m.pads_eq,m.tape_eq,m.prior_eq,m.private_suffix,h.1,h.2.1,h.2.2.1,h.2.2.2,
      m.target_orders_eq,m.orders_eq.trans hAnchorOrders.symm,m.orders_eq.trans hOrder.symm,hRecord,hAdmitted⟩
  let anchorKeys := protocolCCZRecordedKeys S Vfy lam C first
    (origin (fun _ => 0) zero).1 (origin (fun _ => 0) zero).2 setup
  have hAnchorRecord : A.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes anchorKeys := by
    rw [aMeta.layout_eq]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨L,hGeometry,hOrders,hRows⟩ :=
    originalGraphFourPhysicalFamily_of_actual reference hSlots A (fun p => (origin p.1 p.2).1)
      (fun p => original p.1 p.2) (fun p W => record p W.layout ∧ (beforeCCZ.output (beforeCCZ.view x W.tape W.prior)).isSome = true)
      (entry A hAPlace hAPerm aMeta.permutation_eq aMeta.orders_eq)
  exact ⟨A,L,⟨anchorKeys,F₀,hAnchorRecord,hAPlace⟩,aMeta.initial_eq,hAPerm,aMeta.permutation_eq,aMeta.orders_eq,aMeta.private_suffix,hGeometry,hOrders,hRows⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourSharedGuard


set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 10700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open FourRosterReplay Distillation
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate6_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate6_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate6_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate6_Key (n : ℕ) := cvqcPrivate6_Word n × cvqcPrivate6_Word n
private abbrev cvqcPrivate6_Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : cvqcPrivate6_FourJobs (cvqcPrivate6_Jobs lam C), Fin (4^cvqcPrivate6_D lam C) → cvqcPrivate6_Key (originalRosterWidth (cvqcPrivate6_Jobs lam C) (cvqcPrivate6_V lam C) j)
private abbrev cvqcPrivate6_CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (cvqcPrivate6_Jobs lam C) → ZMod 2 × ZMod 2

private theorem cvqcPrivate6_originalFourPublicNext_length
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (start : ℕ) (u y : Transcript) (h : u.length = y.length) :
    R.originalRosterPublicNext start u = R.originalRosterPublicNext start y := by
  let atLength n :=
    if hn : n-start < FourRosterReplay.rounds jobs d then
      NativeProgramEncoding.evalProgram ambient gates reports (R.eval ⟨n-start,hn⟩) le_rfl
    else []
  exact congrArg atLength h

/-- The public Four command is common to all original authenticated
selected pad tables at any given transcript length. -/
private theorem cvqcPrivate6_originalFour_publicPolicy
    {S : QFHEScheme} {b : ℕ} {front Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {lam : ℕ} {C : TargetCircuit} {reference : Str}
    {w : cvqcPrivate6_CCZ lam C → cvqcPrivate6_Leaves lam C → Str × Transcript} {pub : cvqcPrivate6_CCZ lam C → Transcript → Str}
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub) :
    ∀ c k (u y : Transcript), u.length = y.length → pub c u = pub k y := by
  intro c k u y hy
  unfold ProtocolNativeGraphFourSelectedPrefixes at hSelected
  let l : cvqcPrivate6_Leaves lam C := fun _ _ => 0
  let start := front.rounds (commonInput lam C)+1
  let hL := (hSelected c l).2.2.2
  let hR := (hSelected k l).2.2.2
  let R := hL.choose
  let Q := hR.choose
  have hPubR : R.originalRosterPublicNext start = pub c := hL.choose_spec.2
  have hPubQ : Q.originalRosterPublicNext start = pub k := hR.choose_spec.2
  have hSame : R.originalRosterPublicNext start u = Q.originalRosterPublicNext start y :=
    (congrFun (R.originalRosterPublicNext_eq_of_recordedKeys Q start) u).trans
      (cvqcPrivate6_originalFourPublicNext_length Q start u y hy)
  exact (congrFun hPubR u).symm.trans (hSame.trans (congrFun hPubQ y))

/-- A selected source representative ends at the original graph
cut independently of its terminal pad assignment. -/
private theorem cvqcPrivate6_originalFour_cutLength
    {S : QFHEScheme} {b : ℕ} {front Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {lam : ℕ} {C : TargetCircuit} {reference : Str}
    {w : cvqcPrivate6_CCZ lam C → cvqcPrivate6_Leaves lam C → Str × Transcript} {pub : cvqcPrivate6_CCZ lam C → Transcript → Str}
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub) :
    ∀ c l, (w c l).2.length = front.rounds (commonInput lam C) := by
  intro c l
  exact (hSelected c l).2.1

/-- The original Four read path is shared across the selected source
pad assignments of a fixed raw disclosure and Four row. -/
def ProtocolNativeGraphFourSharedReadPaths (front beforeCCZ : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (w : cvqcPrivate6_CCZ lam C → cvqcPrivate6_Leaves lam C → Str × Transcript) (pub : cvqcPrivate6_CCZ lam C → Transcript → Str) : Prop :=
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let jobs := cvqcPrivate6_Jobs lam C
    let width := originalRosterWidth jobs (cvqcPrivate6_V lam C)
    ∀ (css : ∀ i : cvqcPrivate6_FourJobs jobs, AddSubgroup (cvqcPrivate6_Word (width i)))
      (disclosure : Str) (a : Path P cut 1) (r : Path P start (cvqcPrivate6_Cuts jobs (cvqcPrivate6_D lam C)))
      (c k : cvqcPrivate6_CCZ lam C) (l m : cvqcPrivate6_Leaves lam C),
      let past (c : cvqcPrivate6_CCZ lam C) (l : cvqcPrivate6_Leaves lam C) := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c l).2
      originalRosterReadPath (v := cvqcPrivate6_V lam C) (d := cvqcPrivate6_D lam C) (jobs := jobs) P (pub c) start
        (beforeCCZ.msgBound x) (past c l) r css =
      originalRosterReadPath (v := cvqcPrivate6_V lam C) (d := cvqcPrivate6_D lam C) (jobs := jobs) P (pub k) start
        (beforeCCZ.msgBound x) (past k m) r css

/-- All authentic selected graph pads have the same Four guard for
each fixed original raw disclosure and Four path. -/
theorem ProtocolNativeGraphFourSelectedPrefixes.readPath_eq
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ Vfy : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (w : cvqcPrivate6_CCZ lam C → cvqcPrivate6_Leaves lam C → Str × Transcript) (pub : cvqcPrivate6_CCZ lam C → Transcript → Str)
    (hSelected : ProtocolNativeGraphFourSelectedPrefixes S b front Vfy Pprep suffix offset physicalBase family
      lam C reference w pub) :
    ProtocolNativeGraphFourSharedReadPaths front beforeCCZ lam C P w pub := by
  delta ProtocolNativeGraphFourSharedReadPaths
  intro x cut start jobs width css disclosure a r c k l m past
  have hLength : (w c l).2.length = (w k m).2.length :=
    (cvqcPrivate6_originalFour_cutLength hSelected c l).trans (cvqcPrivate6_originalFour_cutLength hSelected k m).symm
  have hHist : (past c l).length = (past k m).length :=
    (adaptiveResourceHistory_length P (fun _ => disclosure) cut 1 a (w c l).2).trans
      ((congrArg (·+1) hLength).trans (adaptiveResourceHistory_length P (fun _ => disclosure) cut 1 a (w k m).2).symm)
  exact originalRosterReadPath_eq_of_length (v := cvqcPrivate6_V lam C) (d := cvqcPrivate6_D lam C) (jobs := jobs)
    P (pub c) (pub k) start (beforeCCZ.msgBound x) (past c l) (past k m) r css hHist (cvqcPrivate6_originalFour_publicPolicy hSelected c k)

/-- The passing measured Four representatives exist simultaneously
at every unopened CCZ word for the same original raw row. -/
def ProtocolNativeGraphFourSharedAcceptance (front beforeCCZ : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (w : cvqcPrivate6_CCZ lam C → cvqcPrivate6_Leaves lam C → Str × Transcript) (pub : cvqcPrivate6_CCZ lam C → Transcript → Str) : Prop :=
  let x := commonInput lam C
  let cut := front.rounds x
  let start := cut+1
  let jobs := cvqcPrivate6_Jobs lam C
  let d := cvqcPrivate6_D lam C
  let width := originalRosterWidth jobs (cvqcPrivate6_V lam C)
  let N := cvqcPrivate6_Cuts jobs d
  ∀ (css : ∀ i : cvqcPrivate6_FourJobs jobs, AddSubgroup (cvqcPrivate6_Word (width i)))
    (disclosure : Str) (a : Path P cut 1) (raw : Path P start N),
    let pass (c : cvqcPrivate6_CCZ lam C) :=
      let past := adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2
      let path := originalRosterReadPath P (pub c) start (beforeCCZ.msgBound x) past raw css
      ∃ measured, path.passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
    (∀ c, pass c) ∨ (∀ c, ¬ pass c)

theorem ProtocolNativeGraphFourSharedReadPaths.sharedAcceptance
    {front beforeCCZ : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {P : Prover}
    {w : cvqcPrivate6_CCZ lam C → cvqcPrivate6_Leaves lam C → Str × Transcript} {pub : cvqcPrivate6_CCZ lam C → Transcript → Str}
    (h : ProtocolNativeGraphFourSharedReadPaths front beforeCCZ lam C P w pub) :
    ProtocolNativeGraphFourSharedAcceptance front beforeCCZ lam C P w pub := by
  delta ProtocolNativeGraphFourSharedAcceptance
  intro x cut start jobs d width N css disclosure a raw pass
  let zero : cvqcPrivate6_CCZ lam C := fun _ => 0
  have atZero (c : cvqcPrivate6_CCZ lam C) : pass c = pass zero := by
    have eq := h css disclosure a raw c zero (fun _ _ => 0) (fun _ _ => 0)
    exact congrArg (fun path => ∃ measured, path.passes 0 N (fourOriginalRosterMeasuredEquiv width measured)) eq
  by_cases ok : pass zero
  · exact Or.inl (fun c => Eq.mpr (atZero c) ok)
  · exact Or.inr (fun c hc => ok (Eq.mp (atZero c) hc))

end

end QSampVerif.HNTest.NativeMeasurement

end


