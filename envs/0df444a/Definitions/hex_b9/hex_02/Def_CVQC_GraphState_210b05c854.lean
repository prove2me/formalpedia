-- Prove2me | Definitions.hex_b9.hex_02.Def_CVQC_GraphState_210b05c854
-- name    : CVQC_GraphState_210b05c854
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T09:28:19.887272+00:00
-- url     : https://prove2.me/theorems/b902d687-dae7-5d76-9e01-d6c42baa931c
-- title:
--   Recorded graph readout and common raw reference bounds
-- statement:
--   Identifies the recorded graph readout at a canonical raw source cell. The failed sector contributes zero, and the certified passing sector uses the original recorded continuation. The common ranked reference for either source arm has mass at most one. The Four preparation results express the passing average with a common decoration and relate the initial reference weight to the physical CCZ input. Transport to the original mode book preserves evaluation and the minority test.
--
--   [Recorded canonical-cell readout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineCanonicalRecordedCell.lean) · [Unit reference mass bound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineSharedReferenceBound.lean) · [Four preparation common-decoration average](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourCommonDecoration.lean) · [Four preparation start reference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphFourStartReference.lean) · [Raw coordinate transport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineCanonicalRawCoordinates.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineCanonicalRecordedCell.lean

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

import Definitions.hex_95.hex_06.Def_CVQC_OriginalGraphAxisOperator
import Definitions.hex_be.hex_76.Def_CVQC_GraphState_a3e0107484


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRecordedCell
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation RSPMBQCSharedReplay
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolNativeGraphSourcePauliOnSeed
  protocolNativeGraphSourcePauliSeedReadout protocolNativeGraphSourcePhysicalPauliReadout
  protocolPreparationFrontSetup protocolNativeTargetCutOutput originalGraphSeedHistory
  NativeFixedTranscript.Path commonInput preparationRosterPlans protocolPreparationJobs
  protocolNativeOriginalGraph_geometryRoster

private abbrev Ticket := (Qubits 2 × Bool) × Qubits 4
private abbrev Seed (m : ℕ) := (Fin m → Key) × Qubits m
private abbrev Workspace (n r : ℕ) := Qubits n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev GraphRef (n r m : ℕ) := Qubits (r*r-m) × Workspace n r
private abbrev RawArm (n r : ℕ) (I : Fin (r*r) → Type) :=
  (∀ i : Fin (r*r), Qubits 9 ⊕ (I i × Qubits 9)) ×
    ({j : Fin (nativeSourceWidth n (r*r)) // j ∉ Set.range (nativeSourceLiveCore n (r*r))} → Bool)

private abbrev OriginalSelectedRows (lam : ℕ) (C : TargetCircuit) :=
  let μ : ℕ := protocolScale lam C.encode.length
  let v : ℕ := Nat.clog 3 (μ^3)
  let d : ℕ := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let jobs := protocolPreparationJobs lam C
  Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)

@[instance_reducible] private noncomputable def originalSelectedRowsFintype (lam : ℕ) (C : TargetCircuit) :
    Fintype (OriginalSelectedRows lam C) := by
  unfold OriginalSelectedRows
  infer_instance

private theorem canonicalRawCell_retained {S : QFHEScheme} {κ L K N : ℕ} {P : Prover}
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

private def canonicalRawCellReadoutResult {O : Type*} (replaceReader : Bool) (current : O → ℂ)
    (result : (O → ℂ) → Prop) : Prop :=
  if replaceReader then ∀ read : O → ℂ, (∀ o, read o = current o) → result read else result current

private theorem canonicalRawCellReadoutResult_intro {O : Type*} (replaceReader : Bool) (current : O → ℂ)
    (result : (O → ℂ) → Prop) (prove : ∀ read : O → ℂ, (∀ o, read o = current o) → result read) :
    canonicalRawCellReadoutResult replaceReader current result := by
  cases replaceReader
  · exact prove current (fun _ => rfl)
  · exact prove

/-- At a canonical raw cell, the failed original sector vanishes and
every admitted sector has the physical paired recorded graph readout.
The same original witnesses, responses and source factors serve all
output coordinates. -/
def ProtocolNativePristineCanonicalRawCellRecorded {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (decode : Str → Option O) (referenceTape : Str) (reference : Question 9)
    {t : ℕ} (q : Fin t → Fin 4) (Result : Prop) (replaceReader : Bool := false) (retainWitness : Bool := false) : Prop :=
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
    let marked := originalGraphRecordedActiveSlots hSize marks
    let markedReply := originalGraphRecordedActiveReply hSize hSlot marks base
    let mode (j : Fin m) := decide (p.modes.getD j.val .computational = .computational)
    let Comp := NativeSourcePristineSite r marks → Bool
    let Unused := {j : Fin (r*r-m) // address (.inr j) ∉ marks} → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let pathKeep (axis : AxisBook) (comp : Comp) : K ≤ ((path axis comp).log K).retained.length :=
      canonicalRawCell_retained pick hFull (path axis comp) (hAxis axis _)
    ∀ (small : tagMinority marks (nativeSourceCopiedOrientation marks copied) ≤ t),
    let input := amplitudeDensity (zeroState P.n)
    let hInput : 0 ≤ input := (Matrix.posSemidef_vecMulVec_self_star (zeroState P.n)).nonneg
    let I (i : Fin (r*r)) := NativeSourceMarkedSideKrausIndex S p.security p.depth (nativeOriginalRetainedStep P windows false i.val)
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

    let hKeepBase := pathKeep baseAxis baseReply
    let D := marks.map (rspTagVertexOrder r).toEmbedding
    let chargedSites := mbqcOriginalActiveMarkedSlots plans hSize D
    let equator := chargedSites.filter fun j => mode j = false
    let comp := chargedSites.filter fun j => mode j = true
    let Letters : Type := (Fin equator.card → ZMod 8) × (Fin comp.card → ZMod 2)
    let describe := mbqcOriginalRosterSourceDescriptions (mbqcOriginalGraphMarkedEmbedding plans equator)
      (mbqcOriginalGraphMarkedEmbedding plans comp)
    let originalHistory : NativeSourceOrientationHistory S p.security p.depth P.n r I :=
      {base.orientationHistory (r := r) hFull hKeepBase input hInput false with copied := copied}
    let orientation := if recordedMajority then originalHistory.graphBankOrientation marks true else originalHistory.orientation marks
    let minority := nativeSourceMinoritySites r marks orientation
    let hMinor : minority.card ≤ t := by
      have h : tagMinority marks (originalHistory.orientation marks) ≤ t := small
      unfold minority orientation
      split
      · exact (nativeSourceMinoritySites_card r marks (originalHistory.graphBankOrientation marks true)).trans_le
          ((originalHistory.graphBankOrientation_minority marks true).trans_le h)
      · exact (nativeSourceMinoritySites_card r marks (originalHistory.orientation marks)).trans_le h
    let pauli := nativeSourcePauliReadoutWord minority hMinor q
    let missing := Finset.univ.filter (fun i : Fin (r*r-m) => address (.inr i) ∈ marks)
    let unusedMarked (j : ↥missing) :=
      let i := (nativeSourcePristineRetainedOrder pick hFull) (address (.inr j.val))
      nativeSourceLowActiveKeptLabel (family i) (base.raw i).2 0
    let free (unused : Unused) (j : {i : Fin (r*r-m) // i ∉ missing}) :=
      unused ⟨j.val,by simpa only [missing,Finset.mem_filter,Finset.mem_univ,true_and] using j.property⟩
    let completion (u : Unused) := nativeSourceComputationMarkedAnswers missing unusedMarked (free u)
    let ψ (u : Qubits m) := ∏ j : Fin m, (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (u j)
    let η (u : Unused) : Qubits (r*r-m) × Workspace P.n r → ℂ := nativeSourceGraphSpectatorKet hSize marks orientation
      (nativeSourceGraphSpectatorLabelCompletion hSize (originalHistory.graphLabels marks tags) (completion u)) (zeroState P.n)
    let Ref := GraphRef P.n r m
    let Raw := RawArm P.n r I
    let Src := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))) ℂ
    let Den := Matrix (Qubits P.n) (MBQCOriginalRosterBasis plans Ref 0) ℂ
    let sourceOp (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i))
        (side : Bool) (z : Raw) : Src :=
      originalGraphRecordedAxisOperator P p p.modes hFull site coins base D copied tickets fresh side z
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let normalized : Src → Den := protocolNativeGraphSourceEntryCipher plans hSize recordedMajority pauli minority.card t
    let graphProver : Prover := ⟨P.n,if recordedMajority then P.conjugated.steps else P.steps⟩
    let spectator (u : Unused) := if recordedMajority then star (η u) else η u
    let R := protocolNativeOriginalGraph_geometryRoster hLayout pubFamily b suffix lam C referenceTape
    let hCols := protocolRosterPlansFromTape_columns_pos lam C boundary referenceTape
    let bell := graphProver.steps[2*N]?
    let Ax := Outcome bell
    let Row := Path graphProver (2*N+1) (mbqcPlanEdgeRounds plans)
    let End := Path graphProver (2*N+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum
    let A := OriginalSelectedRows lam C
    let _ : Fintype A := originalSelectedRowsFintype lam C
    let selected : A ↪ (Σ i : Fin plans.length, Fin plans[i].shape.rows) := by
      unfold plans protocolRosterPlansFromTape
      exact R.originalRosterTerminalByLeaf
    let Observer := Ax → Row → End → (A → ZMod 2 × ZMod 2) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)
    let sourceLaw (log : Seed m → RSPAttemptLog) (w : Seed m → Str × Transcript) :=
      ∀ seed, ProtocolSourceLogRealized S p cap ((w seed).1.drop bits) (log seed) (w seed) ∧
        (w seed).1.drop boundary = after ∧ protocolRosterPlansFromTape lam C boundary (w seed).1 = plans ∧
        originalRSPGraphSeed plans (log seed) (w seed).1 bits = seed ∧ p.modes.length ≤ (log seed).retained.length ∧
        rspAttemptChecks p.calibration p.defect p.modes.length (log seed) = true ∧
        rspVerifierTagMessage r (log seed) = rspVerifierTagMessage r priorLog ∧
        ∀ raw, rspTagReplyAccepted r (log seed) raw = rspTagReplyAccepted r priorLog raw
    let observerLaw (w : Seed m → Str × Transcript) (observe : Observer) :=
      protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe
    let representsLaw (w : Seed m → Str × Transcript) (observe : Observer) :=
      protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) (A := A) front prior V graphProver
        lam C (2*N) r decode plans hCols w priorLog selected observe
    let axisLaw (axisL axisR : (Fin m → Axis) → Raw → Src) :=
      ∀ (tickets : Fin m → Ticket) (fresh : ∀ i, NativeSourceLowFreshLabel (family i)),
        let axes (j : Fin m) := (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (tickets j).1.1)
        axisL axes = sourceOp tickets fresh false ∧ axisR axes = sourceOp tickets fresh true
    let coefficientLaw (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (axisL axisR : (Fin m → Axis) → Raw → Src) :=
      ∀ book : MBQCOriginalRosterKeys plans 0,
        let key := mbqcOriginalRosterInputKeysEquiv plans book
        let axes (j : Fin m) := (nativeSourceComputationKeyAxisReply (mode j) (key j)).1
        let guard := (fun j : ↥marked => (nativeSourceComputationKeyAxisReply (mode j.val) (key j.val)).2) = markedReply
        (allowL (describe book) ↔ guard) ∧ (allowR (describe book) ↔ guard) ∧
          (∀ z, left (describe book) z = if guard then axisL axes z else 0) ∧
          ∀ z, right (describe book) z = if guard then axisR axes z else 0
    let outputLaw (read : O → ℂ) (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (observe : Observer) :=
      ∀ o : O, read o =
        ((Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card) •
          ((Fintype.card Unused : ℂ)⁻¹ • (∑ u : Unused,
          protocolNativeGraphOriginalRecordedOutput (A := A) front graphProver x (2*N) cap r plans hCols priorLog E ψ ψ
            (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Ref Ref ℂ)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (mbqcOriginalGraphMarkedEmbedding plans equator) (mbqcOriginalGraphMarkedEmbedding plans comp)
            (fun ν z => normalized (left ν z)) (fun ν z => normalized (right ν z)) selected allowL allowR observe o))
    let witness (read : O → ℂ) :=
      ∃ (log : Seed m → RSPAttemptLog) (w : Seed m → Str × Transcript)
        (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (axisL axisR : (Fin m → Axis) → Raw → Src) (observe : Observer),
        sourceLaw log w ∧ observerLaw w observe ∧ representsLaw w observe ∧ axisLaw axisL axisR ∧
          coefficientLaw left right allowL allowR axisL axisR ∧ outputLaw read left right allowL allowR observe
    let withRecord (read : O → ℂ) :=
      ∀ (log : Seed m → RSPAttemptLog) (w : Seed m → Str × Transcript),
      sourceLaw log w → ∀ (left right : Letters → Raw → Src) (allowL allowR : Letters → Prop)
        (axisL axisR : (Fin m → Axis) → Raw → Src) (observe : Observer),
        observerLaw w observe → axisLaw axisL axisR → coefficientLaw left right allowL allowR axisL axisR →
          outputLaw read left right allowL allowR observe → Result
    canonicalRawCellReadoutResult replaceReader current fun read =>
      ((¬ passed) → ∀ o : O, read o = 0) ∧
      (passed → if retainWitness then witness read else withRecord read → Result)

/-- The original marked-sector reader on the canonical source tape
uses the actual certified recorded graph continuation. -/
theorem protocolNativePristineCanonicalRawCell_recorded {O : Type*} [Fintype O] [DecidableEq O]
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
    {t : ℕ} (q : Fin t → Fin 4) (Result : Prop) (replaceReader : Bool := false) (retainWitness : Bool := false) :
    ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C decode referenceTape reference q Result replaceReader retainWitness := by
  unfold ProtocolNativePristineCanonicalRawCellRecorded
  intro x boundary plans originalSetup p hp hPublic r inst K hK N bits m cap after advice hCode packetSize data gates reports hPackets hReport hNine
    hSize bg cipher pick windows hFull marks T majority sectorWord neg copied tags order first next hSlot hSource clock hFit site e
    family hMarked hRawMarked outside raw outsideTags unchecked tail initial baseAxis baseReply chart baseTags axes setupForAxes baseSetup coins
    request hAxis path base address marked markedReply mode Comp Unused AxisBook Pad Mask pathKeep small input hInput I recordedMajority
    physical current record passed priorLog hKeepBase D chargedSites equator comp Letters describe originalHistory orientation minority
    hMinor pauli missing unusedMarked free completion ψ η Ref Raw Src Den sourceOp E normalized graphProver spectator R hCols bell Ax Row End
    A instA selected Observer sourceLaw observerLaw representsLaw axisLaw coefficientLaw outputLaw witness withRecord
  let _ : NeZero r := inst
  let _ : Fintype A := instA
  have hChart := nativeSourcePristineComputationCell_graphBase P p N m hK hSize reference (fun _ => 0) bg cipher
    hFull marks family hMarked outside raw outsideTags unchecked tail
  dsimp only at hChart
  have hPick : rspIndexedChoice p.calibration p.modes.length p.defect coins = pick := hChart.1
  have hRequest : base.request = rspIndexedRequest p.calibration p.defect p.modes coins := hChart.2.1
  have hAuthCell := @protocolNativePristineCanonicalRawCell_authenticated O _ _ S b front beforeCCZ prior V Pprep
    suffix setup offset config source geometry physicalBase bank retained pubFamily split tracks hFront hAuth hLayout hRun hFour hCCZ
    hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape reference t q p hp
  have hAdvised := @hAuthCell advice hCode packetSize data gates reports hPackets hReport hNine
  have hBg := hAdvised hSize bg cipher
  have hMarkedCell := hBg hFull marks T majority sectorWord neg copied tags
  have hRawCell := hMarkedCell family hMarked hRawMarked outside raw outsideTags unchecked tail small
  apply canonicalRawCellReadoutResult_intro replaceReader current
  intro read hRead
  refine ⟨fun failed o => (hRead o).trans (hRawCell.1 failed o),fun admissible => ?_⟩
  have stored : witness read := by
    let hTrue := hRawCell.2 admissible
    let log := hTrue.choose
    let w := hTrue.choose_spec.choose
    have hFamily := hTrue.choose_spec.choose_spec.1
    have hValue := hTrue.choose_spec.choose_spec.2
    have hRecorded := @protocolNativePristineAuthenticatedSeedMean_recordedOnSchedule O _ _ S b front beforeCCZ prior V Pprep
      suffix setup offset config source geometry physicalBase bank retained pubFamily split tracks hFront hAuth hLayout hRun hFour hCCZ
      hTarget hMsg hCap hClocks hNextFront hNextPrior hAcceptPrior P lam C decode referenceTape t q (witness read)
    unfold ProtocolNativePristineSeedReadoutOnSchedule at hRecorded
    have hGivenMarks := hRecorded p hp marks tags copied baseSetup
    let hSlots := @hGivenMarks cipher pick hPick family base hSlot hFull hMarked hRequest
    let hPositive := hSlots small hKeepBase log w hFamily
    apply hPositive
    intro left right allowL allowR axisL axisR observe hObserver hRepresents hPhysical hCoefficient hOutcome
    refine ⟨log,w,left,right,allowL,allowR,axisL,axisR,observe,hFamily,hObserver,hRepresents,hPhysical,hCoefficient,?_⟩
    intro o
    let coefficient : ℂ := (Fintype.card Comp : ℂ)*(2 : ℂ)^marked.card
    have hFirst := hValue o
    have hGraph := hOutcome o
    have hScaled := congrArg (fun z : ℂ => coefficient • z) hGraph
    exact (hRead o).trans (hFirst.trans hScaled)
  cases retainWitness
  · intro consume
    obtain ⟨log,w,left,right,allowL,allowR,axisL,axisR,observe,hFamily,hObserver,_,hPhysical,hCoefficient,hOutcome⟩ := stored
    exact consume log w hFamily left right allowL allowR axisL axisR observe hObserver hPhysical hCoefficient hOutcome
  · exact stored

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineSharedReferenceBound


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 15400

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- On a certified full keep schedule, this is exactly the original
mixed reference of the specified complete setup sample. -/
theorem nativeSourcePristineMixedReferenceOnSchedule_eq_setup {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K : ℕ) (hK : K = p.side*p.side)
    (hModes : p.modes.length = K)
    (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool) (pick : ℕ → Bool)
    (hPick : rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins (fun _ _ => Z)) cipher) = pick)
    (hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side) :
    let request (tag : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins tag) cipher)
    let hRequest (tag : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request tag) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalTagSetup_controls setupCoins tag (fun _ _ => Z) cipher p.calibration p.defect p.modes).1.trans hPick)
    let marked := nativeSourceCastFamily hModes.symm T f
    nativeSourcePristineMixedReferenceOnSchedule (S := S) P p N K hK pick request hRequest reference anchor T f right hFull =
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setupCoins cipher reference anchor marked.1 marked.2 right := by
  intro request hRequest marked
  cases hModes
  subst pick
  unfold nativeSourceCanonicalPristineMixedReferenceMass withNativeSourceCanonicalPristineChart
  dsimp only
  rw [dif_pos hFull]
  rfl

private theorem cvqcPrivate1_inverseCard_smul_sum_le_one {A : Type*} [Fintype A] [Nonempty A] (v : A → ℝ)
    (h : ∀ i, v i ≤ 1) : (Fintype.card A : ℝ)⁻¹ * ∑ i, v i ≤ 1 := by
  have hCard : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ (Fintype.card A : ℝ)⁻¹ * ∑ _ : A, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)
    _ = 1 := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hCard]

/-- The physical positive source reference at the common ranked
raw chart. The mode book is the actual source setup being bounded. -/
noncomputable def nativeSourcePristineGraphReferenceReader {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool) :
    NativeSourcePristineGraphRawReader (S := S) (Y := ℝ) P p N K m hK hSize cipher reference T f :=
  fun bg hFull outside =>
    let pick := nativeSourcePristineGraphPick p N K cipher bg
    let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setup (active : Fin m → Qubits 2) := fun i : Fin N => (bg i,axes active i)
    let coins (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (setup a) tags) cipher
    let request (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (coins a tags)
    let hPick (a : Fin m → Qubits 2) :
        rspIndexedChoice p.calibration p.modes.length p.defect (coins a (fun _ _ => Z)) = pick :=
      (nativeSourceOriginalComputationSetup_controls bg (axes a) (fun _ _ => false) (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1.trans (congrArg (fun k =>
          rspIndexedChoice p.calibration k p.defect
            (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)) hModes)
    let hRequest (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a tags) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (coins a tags)).trans
        ((nativeSourceOriginalTagSetup_controls (setup a) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1.trans (hPick a))
    nativeSourcePristineRawReferenceCell (S := S) P p N K hK pick request hRequest reference anchor T f right hFull

/-- The ranked raw reference of either source arm has unit budget as
soon as the original mixed positive source reference is normalized on
each setup. This uses the exact original source proof and the raw fold
with the same geometry, score, and minority cutoff as the output. -/
theorem nativeSourcePristineGraphReferenceFold_le_one {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (hModes : p.modes.length = K)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : Fin N → Fin 9) (t : ℝ) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (right : Bool)
    (hNormalized : ∀ setup,
      let marked := nativeSourceCastFamily hModes.symm T f
      nativeSourceCanonicalPristineMixedReferenceMass P p N (hModes.trans hK) setup cipher reference anchor marked.1 marked.2 right ≤ 1) :
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes cipher reference anchor T f right
    (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
      (fun bg full outside raw outTags unchecked tail s tags => (ref bg full outside raw outTags unchecked tail s tags : ℂ))).re ≤ 1 := by
  intro ref
  unfold nativeSourcePristineGraphRawFold nativeSourcePristineGraphOuterFold
  have hComplexRe (c : ℝ) (z : ℂ) : (((c : ℂ) • z).re) = c*z.re := by simp [smul_eq_mul,Complex.mul_re]
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_inv,hComplexRe,Complex.re_sum]
  apply cvqcPrivate1_inverseCard_smul_sum_le_one
  intro bg
  let pick := nativeSourcePristineGraphPick p N K cipher bg
  by_cases hFull : (rspSourceKeepWindows pick (p.side*p.side) N).before.length = p.side*p.side
  · rw [dif_pos hFull,Complex.smul_re,Complex.re_sum]
    apply cvqcPrivate1_inverseCard_smul_sum_le_one
    intro outside
    let clock := nativeSourcePristineGraphClock p N K m pick hK hSize hFull
    let axisWord (a : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (a,outside)
    let setup (a : Fin m → Qubits 2) := fun i : Fin N => (bg i,axisWord a i)
    let coins (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (setup a) tags) cipher
    let request (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (coins a tags)
    have hPick (a : Fin m → Qubits 2) : rspIndexedChoice p.calibration p.modes.length p.defect (coins a (fun _ _ => Z)) = pick :=
      (nativeSourceOriginalComputationSetup_controls bg (axisWord a) (fun _ _ => false) (fun _ _ => Z) cipher
        p.calibration p.defect p.modes).1.trans (congrArg (fun k =>
          rspIndexedChoice p.calibration k p.defect
            (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)) hModes)
    have hRequest (a : Fin m → Qubits 2) (tags : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a tags) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes (coins a tags)).trans
        ((nativeSourceOriginalTagSetup_controls (setup a) tags (fun _ _ => Z) cipher p.calibration p.defect p.modes).1.trans (hPick a))
    have hRef : (nativeSourcePristineRawCellFold P p N K hK pick reference T f hFull t
        (fun raw outTags unchecked tail s tags => (ref bg hFull outside raw outTags unchecked tail s tags : ℂ))).re =
        nativeSourcePristineRawCellFold (S := S) P p N K hK pick reference T f hFull t
          (nativeSourcePristineRawReferenceCell (S := S) P p N K hK pick request hRequest reference anchor T f right hFull) := by
      simp only [nativeSourcePristineRawCellFold,Complex.smul_re,Complex.re_sum,Complex.ofReal_re,smul_eq_mul]
      rfl
    refine hRef.le.trans ((nativeSourcePristineRawCellFold_reference_le (S := S) P p N K hK pick request hRequest
      reference anchor T f right hFull t).trans ?_)
    apply cvqcPrivate1_inverseCard_smul_sum_le_one
    intro a
    exact (nativeSourcePristineMixedReferenceOnSchedule_eq_setup P p N K hK hModes (setup a) cipher reference anchor T f right
      pick (hPick a) hFull).le.trans (hNormalized (setup a))
  · rw [dif_neg hFull,Complex.zero_re]
    exact zero_le_one

/-- The ranked raw source budget follows from the original source
verifier's normalized positive reference under the same source
callbacks, actual cipher advice and original score. -/
theorem protocolNativePristineGraphReferenceFold_le_one_of_original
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let d := p.defect
    let N := rspAttemptCount p.calibration K d
    let cap := V.msgBound x
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (hK : K = p.side*p.side) (m : ℕ) (hSize : m ≤ p.side*p.side) (t : ℝ)
      (reference : Question 9) (anchor : Fin N → Fin 9) (baseline : Fin N → NativeSourceMarkedAdvice S p.security p.depth)
      (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily), T.card < d →
    (∀ (θ : Fin N → RSPAttemptSetupCoins p.bits) (i : Fin N) (a : NativeSourceMarkedAdvice S p.security p.depth),
      let msg := (nativeSourceHistoryInputs_ofAdvice S p.security p.depth θ (sourceStoppedCanonicalTape T f)
        (fun _ => a)).message S reference p.calibration d p.security p.depth p.modes i false
      (S.eval (packetEvaluationKey msg) p.evalCode (packetCiphertext msg)).outW.length ≤ cap) →
    (∀ test : Qubits (p.bits+120), (sourceTrial (sampleSourceCoins (p.bits+120) test)).second.answerBits ≤ cap) →
    ∀ right,
    let cipher (i : Fin N) := (baseline i).1
    let ref := nativeSourcePristineGraphReferenceReader P p N K m hK hSize rfl cipher reference anchor T f right
    (nativeSourcePristineGraphRawFold P p N K m hK hSize cipher reference t T f
      (fun bg full outside raw outTags unchecked tail s tags => (ref bg full outside raw outTags unchecked tail s tags : ℂ))).re ≤ 1 := by
  intro x K d N cap inst advice packetSize data gates reports hPackets hReport hNine hStop hRounds
    hK m hSize t reference anchor baseline T f hT hFit hTrial right cipher ref
  let _ : NeZero p.side := inst
  apply nativeSourcePristineGraphReferenceFold_le_one P p N K m hK hSize rfl cipher reference anchor t T f right
  intro setupCoins
  have h := protocolNativePristineMixedReferenceMass_range hFront hProj hSuffix hPrior hCap hNext P lam C base p hP
    advice packetSize data gates reports hPackets hReport hNine hStop hRounds hK setupCoins
    reference anchor baseline T f hT hFit hTrial right
  exact h.2

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourCommonDecoration


set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup
  protocolPrivatePermutation protocolPreparationRunTapes protocolCCZRecordedKeys
  adaptiveResourceHistory adaptivePathKraus originalGraphFourKeptOutput fourOriginalRosterKeyEquiv
  protocolNativeRetainedFourOutput

open TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

private abbrev cvqcPrivate2_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate2_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate2_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate2_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate2_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Key (n : ℕ) := cvqcPrivate2_Word n × cvqcPrivate2_Word n
private abbrev cvqcPrivate2_Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : cvqcPrivate2_FourJobs (cvqcPrivate2_Jobs lam C), Fin (4^cvqcPrivate2_D lam C) → cvqcPrivate2_Key (originalRosterWidth (cvqcPrivate2_Jobs lam C) (cvqcPrivate2_V lam C) j)
private abbrev cvqcPrivate2_Rows (lam : ℕ) (C : TargetCircuit) :=
  Σ a : PreparationRosterLeaf (cvqcPrivate2_D lam C) (cvqcPrivate2_Jobs lam C), Fin ((cvqcPrivate2_Jobs lam C)[a.1].resourceRows (cvqcPrivate2_V lam C))
private abbrev cvqcPrivate2_CCZ (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (cvqcPrivate2_Jobs lam C) → ZMod 2 × ZMod 2
private abbrev cvqcPrivate2_Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate2_Jobs lam C).length, Fin ((cvqcPrivate2_Jobs lam C)[j].realCopies (cvqcPrivate2_D lam C)) →
    cvqcPrivate2_Word ((cvqcPrivate2_Jobs lam C)[j].resourceRows (cvqcPrivate2_V lam C)) → ℂ
private abbrev cvqcPrivate2_Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (cvqcPrivate2_Jobs lam C)).length → Fin (14^cvqcPrivate2_D lam C) → Bool
private abbrev cvqcPrivate2_Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (cvqcPrivate2_V lam C) ≤ protocolFourReportSlots lam C

private theorem cvqcPrivate2_samePlacement
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys keys' : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys') :
    R.originalWirePlacement = F.originalWirePlacement :=
  preparationRosterWirePlacement_eq_of_publicSelection v d base ambient jobs bits sourceRounds bits sourceRounds
    π π tapes keys tapes keys' R.rows F.rows R.fits F.fits R.keyCount F.keyCount (fun _ => rfl)

private theorem cvqcPrivate2_publicDecoration_eq_of_matchesFourData
    {v d bits base ambient sourceRounds gates reports lam : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (B : TargetAcceptedLayout v d ambient lam C)
    (F : FourRosterReplay v d bits base ambient sourceRounds gates reports π (cvqcPrivate2_Jobs lam C) tapes keys)
    (h : B.MatchesFourData bits base sourceRounds π tapes keys)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (cap : ℕ) :
    (B.fourReplay gates reports slots).originalRosterPublicDecorationNext cap =
      F.originalRosterPublicDecorationNext cap := by
  have hEq := B.eq_of_matchesFourData F h
  subst B
  rfl

def ProtocolNativeGraphFourCommonDecorationAverageSpec
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (w : cvqcPrivate2_CCZ lam C → cvqcPrivate2_Leaves lam C → Str × Transcript) (pub : cvqcPrivate2_CCZ lam C → Transcript → Str)
    (slots : cvqcPrivate2_Slots lam C) (hDepth : 0 < cvqcPrivate2_D lam C)
    (fourWeight : ℝ) : Prop :=
    let x := commonInput lam C
    let cut := front.rounds x
    let start := cut+1
    let jobs := cvqcPrivate2_Jobs lam C
    let v := cvqcPrivate2_V lam C
    let d := cvqcPrivate2_D lam C
    let N := cvqcPrivate2_Cuts jobs d
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let deco := start+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let last := beforeCCZ.rounds x
    let first := (offset x).length
    let width := originalRosterWidth jobs v
    let pattern (j : cvqcPrivate2_FourJobs jobs) := jobs[originalRosterJobIndex jobs j].distillationOrientation v
    let _book := fourOriginalRosterKeyEquiv d width pattern
    let tapes := protocolPreparationRunTapes lam C first reference
    let π := protocolPrivatePermutation lam C first reference
    let setup := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C first reference)
    let sourceRounds := 2*rspAttemptCount setup.calibration setup.modes.length setup.defect+1
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let targetOrder (i : TargetCCZIndex lam C) :=
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C first reference)
    prior.rounds x = cut+1+protocolThroughCCZRounds lam C →
    Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take cut))).isSome = true) →
    (∀ tape τ, (Vfy.output (Vfy.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    prior.rounds x = last+protocolCCZDistillationRounds lam C →
    (∀ tape (tr : Transcript), tr.length < prior.rounds x →
      Vfy.next (Vfy.view x tape tr) = prior.next (prior.view x tape tr)) →
    ∀ (observe : (cvqcPrivate2_Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
        (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)),
    ProtocolNativeOriginalGraphFourLiteralHistories S b front prior Vfy Pprep suffix offset physicalBase family
      lam C P reference observe w pub →
    ∀ (css : ∀ i : cvqcPrivate2_FourJobs jobs, AddSubgroup (cvqcPrivate2_Word (width i))) (s : cvqcPrivate2_FourJobs jobs → ℂ),
    (∀ i : cvqcPrivate2_FourJobs jobs, let j := originalRosterJobIndex jobs i
      mixedSingleWalsh (publicFrameSplit (pattern i))
        (jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) = cssAmplitudes (css i) (s i)) →
    (∀ (i : cvqcPrivate2_FourJobs jobs) (y : Fin 3 → cvqcPrivate2_Word (width i)),
      let j := originalRosterJobIndex jobs i
      preparationDistillationDecodedChecks jobs[j] ((secrets tapes).getD j.val false)
        (PreparationTreeKind.reportPerm v π) y ↔ supportedCSSReport (css i) y) →
    ∀ (columns : cvqcPrivate2_Cols lam C) (fault : cvqcPrivate2_Fault lam C),
    (∀ i l, fault i l = false →
      let j := originalCCZRosterJobIndex jobs i
      ∃ z : ℂ, columns j (originalCCZRosterLeafIndex d i l) =
        z • jobs[j].plainResourceColumn v ((secrets tapes).getD j.val false) π) →
    ∀ (η : Ref → ℂ) (aux : Matrix Ref Ref ℂ) (disclosure : Str)
      (a : Path P cut 1) (raw : Path P start N)
      (G : Matrix (Qubits P.n) (FourOriginalRosterWords d width N ×
        ((OriginalRosterCCZRows v d jobs → Bool) × Ref)) ℂ),
    let decode o := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some o)
    let path (c : cvqcPrivate2_CCZ lam C) :=
      originalRosterReadPath (v := v) (d := d) (jobs := jobs) P (pub c) start (beforeCCZ.msgBound x)
        (adaptiveResourceHistory P (fun _ => disclosure) cut 1 a (w c (fun _ _ => 0)).2) raw css
    let pass (c : cvqcPrivate2_CCZ lam C) := ∃ measured, (path c).passes 0 N (fourOriginalRosterMeasuredEquiv width measured)
    let kept (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
      originalGraphFourKeptOutput P front beforeCCZ Vfy lam C (fun l => (w c l).1) (fun l => (w c l).2)
        disclosure decode css (pub c) a raw root (amplitudeDensity (G *ᵥ
          (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
            (mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η)))
    (∀ c, pass c) →
    ∃ (A : Path P deco count → OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x last g r 0 split tracks)
      (L : ∀ q, OriginalCCZPhysicalBoundaryFamily (A q).run (A q).member 0 Vfy x last g r split tracks lam C)
      (G' : Path P deco count → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
      (anchorKeys : List Str)
      (anchor : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds g r π jobs tapes anchorKeys),
      let placed (q : Path P deco count) :=
        (A q).run.targetOriginalCCZForestPlace (A q).layout (A q).jobs (A q).roster hDepth (A q).seed
      let chart (q : Path P deco count) :=
        (A q).run.originalCCZForestPlaceOn (placed q) ((A q).run.originalCCZForestSlots lam C 0 (A q).member)
      let blank (q : Path P deco count) (z : Qubits (Pprep lam C).n) : ℂ :=
        if (ambientPacketBasis (chart q) z).2 = (fun _ => false) then 1 else 0
      let fresh (q : Path P deco count) :=
        targetOriginalFreshPacketPlacement (A q).layout (A q).run (A q).jobs (A q).roster hDepth (A q).seed
      let marked (q : Path P deco count) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
        fault ((A q).run.originalCCZForestStartJobIndex (A q).jobs j)
      let leaf (q : Path P deco count) := (A q).run.originalCCZForestStartGraphLeaf (A q).jobs columns (marked q)
      let clear (q : Path P deco count) (j : Fin (cczRootJobIndices (A q).run.jobs).length) :=
        Sum.elim (leaf q j) (fun _ => authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
      let forestWeight (q : Path P deco count) := (A q).run.originalCCZForestStartGraphWeight (A q).jobs columns
      let normalized (q : Path P deco count)
          (p : (A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)) :=
        let W := (L q).witness p
        let ψ := (A q).run.originalCCZForestPureKet W.layout (A q).jobs 0 (A q).member
          g r slots (clear q) (occupiedPadValue p) targetOrder (fresh q) (fun _ _ => 1) (blank q)
        protocolNativeRetainedFourOutput Vfy lam C P last W.tape W.prior (amplitudeDensity (G' q *ᵥ ψ))
      (∀ q, G' q = (adaptivePathKraus P (anchor.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q [] *
        anchor.originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id anchor.originalRosterAfterFourCCZDecoration) ∧
      (∀ q, (A q).layout.place = anchor.originalWirePlacement ∧
        (A q).seed = NativeCCZKeyState.initial (Pprep lam C).n (A q).run.nodes ∧
        (A q).layout.perm = flatTrapPermutation (A q).run.π ∧ flatTrapPermutation (A q).run.π = π ∧
        (A q).run.orders = FourRosterReplay.secrets tapes ∧ (A q).tape.drop first = reference.drop first) ∧
      (∀ q (p : (A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)),
        let W := (L q).witness p
        (A q).run.SuffixGeometryEq W.run ∧
          ProtocolOriginalForestTargetData prior bank retained offset (A q).layout.place targetOrder slots W ((L q).fresh p) ∧
          W.tape.drop first = reference.drop first ∧ W.run.orders = FourRosterReplay.secrets tapes ∧
          ∃ keys : List Str, W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes keys) ∧
      (∀ q, (A q).run.OriginalCCZForestClearInvariant (marked q) 0 (clear q) ∧ 0 ≤ fourWeight * forestWeight q) ∧
      (fourWeight : ℂ) • ((Fintype.card (cvqcPrivate2_CCZ lam C) : ℂ)⁻¹ •
        ∑ c, (Fintype.card (TargetOriginalFourRootPads v lam C) : ℂ)⁻¹ • ∑ root, kept c root) =
        ∑ q : Path P deco count, ((fourWeight * forestWeight q : ℝ) : ℂ) •
          ((Fintype.card ((A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)) : ℂ)⁻¹ •
            ∑ p, normalized q p)

/-- The kept average of a passing Four row is a weighted sum of
original CCZ start-pad averages. Each decoration reply shares one
outer operator across the physical pad and history witnesses. -/
theorem protocolNativeGraphFour_commonDecorationAverage
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior Vfy : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset physicalBase bank retained context targetSeed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Str)
    (hPassing : ProtocolNativeGraphFourPassingCCZSpec (S := S) (b := b) (front := front)
      (beforeCCZ := beforeCCZ) (prior := prior) (V := Vfy) (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (family := family)
      (Ref := Ref) lam C P reference)
    (w : cvqcPrivate2_CCZ lam C → cvqcPrivate2_Leaves lam C → Str × Transcript) (pub : cvqcPrivate2_CCZ lam C → Transcript → Str)
    (slots : cvqcPrivate2_Slots lam C) (hDepth : 0 < cvqcPrivate2_D lam C) (hSeed : TargetInitialFromViewSpec context targetSeed)
    (fourWeight : ℝ) (hFourWeight : 0 ≤ fourWeight)
    (hStart : ProtocolNativeGraphFourPhysicalStartSpec S b front beforeCCZ prior Vfy (Pprep := Pprep)
      (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank) (retained := retained)
      (family := family) (split := split) (tracks := tracks) lam C P reference w pub slots) :
    ProtocolNativeGraphFourCommonDecorationAverageSpec (S := S) (b := b) (front := front) (beforeCCZ := beforeCCZ) (prior := prior) (Vfy := Vfy)
      (Pprep := Pprep) (suffix := suffix) (offset := offset) (physicalBase := physicalBase) (bank := bank)
      (retained := retained) (family := family) (split := split) (tracks := tracks) (Ref := Ref)
      lam C P reference w pub slots hDepth fourWeight := by
  unfold ProtocolNativeGraphFourCommonDecorationAverageSpec
  intro x cut start jobs v d N g r deco count last first width pattern book tapes π setup sourceRounds bits targetOrder
    hPrior hTarget hFrontPass hPriorPass hClock hNext observe hLiteral css s hFrame hCSS columns fault hClean
    η aux disclosure a raw G decode path pass kept hAll
  let measured (c : cvqcPrivate2_CCZ lam C) := (hAll c).choose
  let origin (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := w c (book.symm (root,measured c))
  let next (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) (tr : Transcript) :=
    (Vfy.next (Vfy.view x (origin c root).1 tr)).take (Vfy.msgBound x)
  let full (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    adaptiveResourceHistory P (pub c) start N raw (adaptiveResourceHistory P (next c root) cut 1 a (origin c root).2)
  let record (q : Path P deco count) (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    adaptiveResourceHistory P (next c root) deco count q (full c root)
  let keys (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    protocolCCZRecordedKeys S Vfy lam C first (origin c root).1 (origin c root).2 setup
  have hStarts (q : Path P deco count) :=
    hStart hClock hNext css hCSS columns fault hClean disclosure a raw q measured (fun c => (hAll c).choose_spec)
  let A (q : Path P deco count) := (hStarts q).choose
  let L (q : Path P deco count) := (hStarts q).choose_spec.choose
  have hAnchor (q : Path P deco count) := (hStarts q).choose_spec.choose_spec
  have hGeometry (q : Path P deco count) := (hAnchor q).2.2.2.2.2.2.1
  have hOrders (q : Path P deco count) := (hAnchor q).2.2.2.2.2.2.2.1
  have hRows (q : Path P deco count) := (hAnchor q).2.2.2.2.2.2.2.2
  have hPasses (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    (hPassing hPrior hTarget hFrontPass hPriorPass observe w pub disclosure hLiteral css s hFrame
      columns η aux c a raw root G).2 (hAll c)
  let F (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := (hPasses c root).choose
  have hPad (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) := (hPasses c root).choose_spec.1
  have hOutput (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    (hPasses c root).choose_spec.2.2.2.2.2.2.2.2.2
  let zero : TargetOriginalFourRootPads v lam C := fun _ => 0
  let H := F (fun _ => 0) zero
  let G' (q : Path P deco count) :=
    (adaptivePathKraus P (H.originalRosterPublicDecorationNext (Vfy.msgBound x)) deco count q [] *
      H.originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id H.originalRosterAfterFourCCZDecoration
  let read (q : Path P deco count) (c : cvqcPrivate2_CCZ lam C) (root : TargetOriginalFourRootPads v lam C) :=
    protocolNativeRetainedFourOutput Vfy lam C P last (origin c root).1 (record q c root)
      (amplitudeDensity (G' q *ᵥ (F c root).originalRosterAfterFourCCZDecoratedCipher
        (originalRosterGraphPaddedColumns (F c root).originalRosterSelectedGraphPadTable columns)))
  have hKept : ∀ c root, kept c root = ∑ q, read q c root := by
    intro c root
    refine (hOutput c root).trans (Finset.sum_congr rfl (fun q _ => ?_))
    let E := originalGraphFourStartPadEquiv (A q).run (A q).jobs (A q).member
    let p := E.symm (c,root)
    let word := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
    have hWord : word = (c,root) := E.apply_symm_apply _
    have h := hRows q p
    dsimp only at h
    have hTape₀ := h.1
    have hRecord₀ := h.2.1
    have hMatch₀ := h.2.2.2.2.1.1
    have hKraus₀ := h.2.2.2.2.1.2
    have hAccepted₀ := h.2.2.2.2.2
    let W := (L q).witness p
    change W.tape = (origin word.1 word.2).1 at hTape₀
    change W.prior = record q word.1 word.2 at hRecord₀
    have hTape : W.tape = (origin c root).1 :=
      Eq.ndrec (motive := fun key : cvqcPrivate2_CCZ lam C × TargetOriginalFourRootPads v lam C => W.tape = (origin key.1 key.2).1) hTape₀ hWord
    have hRecord : W.prior = record q c root :=
      Eq.ndrec (motive := fun key : cvqcPrivate2_CCZ lam C × TargetOriginalFourRootPads v lam C => W.prior = record q key.1 key.2) hRecord₀ hWord
    have hAccepted : (beforeCCZ.output (beforeCCZ.view x (origin c root).1 (record q c root))).isSome = true := by
      rw [← hTape, ← hRecord]
      exact hAccepted₀
    have hF : (F c root).originalRosterSelectedGraphPadTable =
        (originalRosterSelectedGraphPadSplit v d jobs).symm (book.symm (root,measured c),c) := hPad c root
    have hMatch : W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes (keys c root) :=
      Eq.ndrec (motive := fun key : cvqcPrivate2_CCZ lam C × TargetOriginalFourRootPads v lam C => W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes
        (keys key.1 key.2)) hMatch₀ hWord
    have hPolicy := cvqcPrivate2_publicDecoration_eq_of_matchesFourData W.layout (F c root) hMatch slots (Vfy.msgBound x)
    have hKraus : adaptivePathKraus P (next c root) deco count q (full c root) =
        adaptivePathKraus P ((W.layout.fourReplay g r slots).originalRosterPublicDecorationNext (Vfy.msgBound x))
          deco count q [] :=
      Eq.ndrec (motive := fun key : cvqcPrivate2_CCZ lam C × TargetOriginalFourRootPads v lam C => adaptivePathKraus P (next key.1 key.2) deco count q (full key.1 key.2) =
        adaptivePathKraus P ((W.layout.fourReplay g r slots).originalRosterPublicDecorationNext (Vfy.msgBound x))
          deco count q []) hKraus₀ hWord
    rw [hPolicy] at hKraus
    have hOuter := (originalGraphFour_decoratedOuter_common (F c root) H (cvqcPrivate2_samePlacement (F c root) H)
      P (Vfy.msgBound x) deco count (aux *ᵥ η) G).1 q
    change (if (beforeCCZ.output (beforeCCZ.view x (origin c root).1 (record q c root))).isSome then
      protocolNativeRetainedFourOutput Vfy lam C P last (origin c root).1 (record q c root)
        (amplitudeDensity (((adaptivePathKraus P (next c root) deco count q (full c root) *
          (F c root).originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id
          (F c root).originalRosterAfterFourCCZDecoration) *ᵥ
          (F c root).originalRosterAfterFourCCZDecoratedCipher (originalRosterGraphPaddedColumns
            ((originalRosterSelectedGraphPadSplit v d jobs).symm (book.symm (root,measured c),c)) columns)))
      else 0) = read q c root
    refine (if_pos hAccepted).trans ?_
    apply congrArg (fun ket => protocolNativeRetainedFourOutput Vfy lam C P last (origin c root).1
      (record q c root) (amplitudeDensity ket))
    refine congrArg₂ (fun (K : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) ψ => K *ᵥ ψ) ?_ ?_
    · exact (congrArg (fun K => (K * (F c root).originalRosterAfterFourCCZOuter (aux *ᵥ η) G).submatrix id
        (F c root).originalRosterAfterFourCCZDecoration) hKraus).trans hOuter
    · exact congrArg (fun pad => (F c root).originalRosterAfterFourCCZDecoratedCipher
        (originalRosterGraphPaddedColumns pad columns)) hF.symm
  have hPhysical (q : Path P deco count) (p : (A q).run.originalCCZForestSlots lam C 0 (A q).member → Pad (Positions v)) :
      let word := originalGraphFourStartPadWord (A q).run (A q).jobs (A q).member p
      let W := (L q).witness p
      ∃ (keys : List Str) (F : FourRosterReplay v d bits (physicalBase x).length (Pprep lam C).n sourceRounds g r π jobs tapes keys),
        (A q).run.SuffixGeometryEq W.run ∧
        ProtocolOriginalForestTargetData prior bank retained offset (A q).layout.place targetOrder slots W ((L q).fresh p) ∧
        W.layout.MatchesFourData bits (physicalBase x).length sourceRounds π tapes keys ∧
        read q word.1 word.2 = protocolNativeRetainedFourOutput Vfy lam C P last W.tape W.prior
          (amplitudeDensity (G' q *ᵥ F.originalRosterAfterFourCCZDecoratedCipher
            (originalRosterGraphPaddedColumns F.originalRosterSelectedGraphPadTable columns))) := by
    intro word W
    have h := hRows q p
    dsimp only at h
    have hTape := h.1
    have hRecord := h.2.1
    have hData := h.2.2.2.1
    have hMatch := h.2.2.2.2.1.1
    refine ⟨keys word.1 word.2,F word.1 word.2,hGeometry q p,hData,hMatch,?_⟩
    change W.tape = (origin word.1 word.2).1 at hTape
    change W.prior = record q word.1 word.2 at hRecord
    let ψ := (F word.1 word.2).originalRosterAfterFourCCZDecoratedCipher
      (originalRosterGraphPaddedColumns (F word.1 word.2).originalRosterSelectedGraphPadTable columns)
    exact congrArg₂ (fun (tape : Str) (tr : Transcript) =>
      protocolNativeRetainedFourOutput Vfy lam C P last tape tr (amplitudeDensity (G' q *ᵥ ψ)))
      hTape.symm hRecord.symm

  have hAverage := protocolNativeGraphFour_physicalAverage (prior := prior) (bank := bank) (retained := retained)
    (offset := offset) (bits := bits) (base := (physicalBase x).length) (sourceRounds := sourceRounds)
    (π := π) (tapes := tapes) P A L hSeed hDepth slots columns fault targetOrder G' kept read hKept hClean hPhysical
  refine ⟨A,L,G',keys (fun _ => 0) zero,H,fun _ => rfl,?_,?_,
    fun q => ⟨(hAverage.1 q).1,mul_nonneg hFourWeight (hAverage.1 q).2⟩,?_⟩
  · intro q
    let h := hAnchor q
    let F₀ := h.1.choose_spec.choose
    have hPlace : (A q).layout.place = F₀.originalWirePlacement := h.1.choose_spec.choose_spec.2
    exact ⟨hPlace.trans (cvqcPrivate2_samePlacement F₀ H),h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2.1⟩
  · intro q p W
    let h := hRows q p
    have hOrder := (hOrders q p).1.trans (hAnchor q).2.2.2.2.1
    exact ⟨hGeometry q p,h.2.2.2.1,h.2.2.1,hOrder,⟨_,h.2.2.2.2.1.1⟩⟩
  · rw [hAverage.2,Finset.smul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_smul,Complex.ofReal_mul]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphFourStartReference


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 13500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript PauliBinary
open TriorthogonalCCZ FourOriginalClearFrontier
open scoped Classical Matrix Kronecker

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate3_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate3_Cuts (jobs : List PreparationTreeKind) (d : ℕ) := (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length
private abbrev cvqcPrivate3_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate3_Cols (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → (Fin (jobs[j].resourceRows v) → ZMod 2) → ℂ
private abbrev cvqcPrivate3_FourRootWords (v d : ℕ) (jobs : List PreparationTreeKind) :=
  FourOriginalRosterWords d (originalRosterWidth jobs v) (cvqcPrivate3_Cuts jobs d)
private abbrev cvqcPrivate3_CCZWords (v d : ℕ) (jobs : List PreparationTreeKind) := OriginalRosterCCZRows v d jobs → Bool

private theorem cvqcPrivate3_tensor_mulVec_apply {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix A A ℂ) (N : Matrix B B ℂ) (f : A → ℂ) (g : B → ℂ) (a : A) (b : B) :
    ((M ⊗ₖ N) *ᵥ (fun z : A × B => f z.1 * g z.2)) (a,b) = (M *ᵥ f) a * (N *ᵥ g) b := by
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.kronecker_apply,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private theorem cvqcPrivate3_startGraphWeight_eq_complement
    {ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient)
    (hJobs : R.jobs = cvqcPrivate3_Jobs lam C) (columns : cvqcPrivate3_Cols (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C)) :
    R.originalCCZForestStartGraphWeight hJobs columns =
      bornWeight (fun z : cvqcPrivate3_CCZWords (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) =>
        originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())) := by
  let jobs := cvqcPrivate3_Jobs lam C
  let d := cvqcPrivate3_D lam C
  let Roots := Fin (cczRootJobIndices R.jobs).length
  let OriginalRoots := Fin (cczRootJobIndices jobs).length
  let Good := {a : PreparationRosterLeaf d jobs // jobs[a.1] = .ccz}
  let via : {a : PreparationRosterLeaf d jobs // ¬jobs[a.1] ≠ .ccz} ≃ Good :=
    Equiv.subtypeEquivProp (funext fun _ => propext not_not)
  let e := (originalCCZRosterLeafEquiv jobs d).trans via
  let j : Roots ≃ OriginalRoots := finCongr (congrArg (fun u => (cczRootJobIndices u).length) hJobs)
  let leafWeight (a : Good) := bornWeight (columns a.val.1 a.val.2)
  have hProd := e.prod_comp leafWeight
  change (∏ t : Σ _ : OriginalRoots, Fin (14^d), bornWeight
    (columns (originalCCZRosterJobIndex jobs t.1) (originalCCZRosterLeafIndex d t.1 t.2))) = _ at hProd
  rw [Fintype.prod_sigma] at hProd
  let f (k : OriginalRoots) := ∏ l : Fin (14^d), bornWeight
    (columns (originalCCZRosterJobIndex jobs k) (originalCCZRosterLeafIndex d k l))
  change (∏ k : Roots, f (j k)) = _
  exact (j.prod_comp f).trans (hProd.trans (originalRosterCCZGraphComplement_mass columns).symm)

/-- The canonical CCZ normalization removes exactly the clear
mass of the unopened original CCZ columns. -/
alias originalRosterStartGraphWeight_eq_complement := cvqcPrivate3_startGraphWeight_eq_complement

/-- A literal Four history coefficient and its normalized CCZ entry
consume at most the original selected clear mass. -/
theorem originalRosterGraphFour_startWeight_le
    {ambient lam : ℕ} {C : TargetCircuit} (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient)
    (hJobs : R.jobs = cvqcPrivate3_Jobs lam C) (columns : cvqcPrivate3_Cols (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C))
    (η : Unit → ℂ) (weight : ℝ) :
    let v := cvqcPrivate3_V lam C
    let d := cvqcPrivate3_D lam C
    let jobs := cvqcPrivate3_Jobs lam C
    let width := originalRosterWidth jobs v
    let pattern (i : cvqcPrivate3_FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
    ∀ (css : ∀ i : cvqcPrivate3_FourJobs jobs, AddSubgroup (Fin (width i) → ZMod 2)) (s : cvqcPrivate3_FourJobs jobs → ℂ)
      (F : FourOriginalRosterClear d width pattern css s 0),
    (∀ i l, (F i).columns l = columns (originalRosterJobIndex jobs i) (fourLeafIndex d i l.val)) →
    weight ≤ F.weight →
    (‖η ()‖ ^ 2 * weight) * R.originalCCZForestStartGraphWeight hJobs columns ≤
      bornWeight (fun z : (Σ a : PreparationRosterLeaf d jobs, Fin (jobs[a.1].resourceRows v)) → Bool =>
        originalRosterGraphColumnVector columns η (z,())) := by
  intro v d jobs width pattern css s F hColumns hWeight
  have hComplement := cvqcPrivate3_startGraphWeight_eq_complement R hJobs columns
  have hGraph := originalRosterGraphFour_inputWeight css s columns F hColumns
  have hNonneg : 0 ≤ R.originalCCZForestStartGraphWeight hJobs columns := by
    rw [hComplement]
    unfold bornWeight
    positivity
  calc
    _ ≤ (‖η ()‖ ^ 2 * F.weight) * R.originalCCZForestStartGraphWeight hJobs columns :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeight (sq_nonneg _)) hNonneg
    _ = _ := by
      rw [mul_assoc,hComplement,hGraph]
      unfold bornWeight
      simp only [originalRosterGraphColumnVector,mbqcOriginalTerminalLeafProduct,mul_one,norm_mul,mul_pow,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- The actual post-Four forest reference carries the weight removed
from its unopened CCZ leaves by the canonical clear normalization. -/
def ProtocolNativeGraphFourStartReferenceSpec
    {ambient lam bits base sourceRounds gates reports : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^cvqcPrivate3_V lam C))} {tapes keys : List Str}
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate3_Jobs lam C)
    (F : FourRosterReplay (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) bits base ambient sourceRounds gates reports π (cvqcPrivate3_Jobs lam C) tapes keys)
    (columns : cvqcPrivate3_Cols (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C))
    (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O (cvqcPrivate3_FourRootWords (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) × (cvqcPrivate3_CCZWords (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) × S)) ℂ) : Prop :=
  let v := cvqcPrivate3_V lam C
  let d := cvqcPrivate3_D lam C
  let jobs := cvqcPrivate3_Jobs lam C
  let width := originalRosterWidth jobs v
  let pattern (i : cvqcPrivate3_FourJobs jobs) := jobs[originalRosterJobIndex jobs i].distillationOrientation v
  let Graph := OriginalRosterCCZRows v d jobs → ZMod 2 × ZMod 2
  let Roots := ∀ i : cvqcPrivate3_FourJobs jobs, (Fin (width i) → ZMod 2) × (Fin (width i) → ZMod 2)
  let L := F.originalRosterAfterFourCCZPlacement
  let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ
  ∀ (css : ∀ i : cvqcPrivate3_FourJobs jobs, AddSubgroup (Fin (width i) → ZMod 2)) (s : cvqcPrivate3_FourJobs jobs → ℂ),
  (∀ j, vectorWeight (mixedSingleWalsh (publicFrameSplit (pattern j)) (cssAmplitudes (css j) (s j))) = 1) →
  (Fintype.card Graph : ℝ)⁻¹ * (∑ c : Graph, (Fintype.card Roots : ℝ)⁻¹ * ∑ root : Roots,
    bornWeight (G *ᵥ (fourOriginalRosterIdealRoots d width pattern css s).padded (fun j _ => root j)
      (mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η))) =
  R.originalCCZForestStartGraphWeight hJobs columns * refMass Ω (F.originalRosterAfterFourCCZOuter (aux *ᵥ η) G)

/-- The simultaneous unopened graph and retained Four root pad mean
is the exact weighted charge of the original physical CCZ input. -/
theorem protocolNativeGraphFour_startReference
    {ambient lam bits base sourceRounds gates reports : ℕ} {C : TargetCircuit}
    {π : Equiv.Perm (Fin (3*7^cvqcPrivate3_V lam C))} {tapes keys : List Str}
    {S O : Type*} [Fintype S] [DecidableEq S] [Fintype O]
    (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate3_Jobs lam C)
    (F : FourRosterReplay (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) bits base ambient sourceRounds gates reports π (cvqcPrivate3_Jobs lam C) tapes keys)
    (columns : cvqcPrivate3_Cols (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C)) (η : S → ℂ) (aux : Matrix S S ℂ)
    (G : Matrix O (cvqcPrivate3_FourRootWords (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) × (cvqcPrivate3_CCZWords (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) × S)) ℂ) :
    ProtocolNativeGraphFourStartReferenceSpec R hJobs F columns η aux G := by
  delta ProtocolNativeGraphFourStartReferenceSpec
  intro v d jobs width pattern Graph Roots L Ω css s hUnit
  let Q := cvqcPrivate3_FourRootWords v d jobs
  let B := cvqcPrivate3_CCZWords v d jobs
  let u (z : B) := originalRosterCCZGraphComplement columns (fun _ : Unit => 1) (z,())
  let exterior := aux *ᵥ η
  let keep (c : Graph) := mbqcOriginalTerminalBankPauli c aux *ᵥ originalRosterCCZGraphComplement columns η
  let updated (c : Graph) := (mbqcTerminalRowPad c ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (fun z : B × S => u z.1 * exterior z.2)
  have hKeep (c : Graph) : keep c = updated c := by
    have hColumns (z : B × S) : originalRosterCCZGraphComplement columns η z = u z.1 * η z.2 := by
      simp only [u,originalRosterCCZGraphComplement,mul_one]
    unfold keep updated
    rw [funext hColumns]
    funext ⟨a,b⟩
    change ((mbqcTerminalRowPad c ⊗ₖ aux) *ᵥ (fun z : B × S => u z.1 * η z.2)) (a,b) = _
    rw [cvqcPrivate3_tensor_mulVec_apply,cvqcPrivate3_tensor_mulVec_apply,Matrix.one_mulVec]
  have hRoot (c : Graph) := fourOriginalRosterIdealRoots_meanMass (d := d) width pattern css s (keep c) hUnit G
  let E := Equiv.prodAssoc Q B S
  have hReindex : refMass (liveReference Q (liveReference B (amplitudeDensity exterior))) G =
      refMass (liveReference (Q × B) (amplitudeDensity exterior)) (G.submatrix id E) := by
    have hMap := mbqcLiveReference_regroup (Equiv.refl (Q × B)) (amplitudeDensity exterior)
    let U := liveReference Q (liveReference B (amplitudeDensity exterior))
    have hTransport : refMass (U.submatrix E E) (G.submatrix id E) = refMass U G := by
      rw [refMass_reindex_columns]
      congr 1
    exact hTransport.symm.trans (congrArg (fun M => refMass M (G.submatrix id E)) hMap)
  have hCCZ := originalCCZPad_spectatorReference_average (Q := Q) u exterior G
  have hOuter := F.originalRosterAfterFourCCZOuter_refMass exterior G
  have hWeight := cvqcPrivate3_startGraphWeight_eq_complement R hJobs columns
  calc
    _ = (Fintype.card Graph : ℝ)⁻¹ * ∑ c : Graph, refMass (liveReference Q (amplitudeDensity (keep c))) G := by
      exact congrArg ((Fintype.card Graph : ℝ)⁻¹ * ·) (Finset.sum_congr rfl (fun c _ => hRoot c))
    _ = bornWeight u * refMass (liveReference Q (liveReference B (amplitudeDensity exterior))) G := by
      simp_rw [hKeep]
      exact hCCZ
    _ = _ := (congrArg₂ (· * ·) hWeight.symm (hReindex.trans hOuter.symm))

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineCanonicalRawCoordinates


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 15000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

/-- Put the actual roster's original source reader on the shared raw
chart, keeping every raw field and the exact original clocks. -/
def nativeSourcePristineGraphChartOriginalBookEquiv {S : QFHEScheme} {Y : Type*}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    NativeSourcePristineGraphRawReader (S := S) (Y := Y) P q N' q.modes.length m' (hModes.trans hK) (hm ▸ hSize)
        (cipher N') reference marked.1 marked.2 ≃
      NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize (cipher N) reference T f := by
  intro q marked
  subst N'
  subst m'
  cases hModes
  exact Equiv.refl _

/-- Installing a roster's actual mode book on the common original
chart preserves the complete raw reader and its physical data. The
mode, source-clock and active-vertex counts are the only index changes. -/
theorem nativeSourcePristineGraphModeCellReader_originalBook {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth)
    (reference : Question 9) (anchor : ∀ n, Fin n → Fin 9) (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    ∀ (read : (n k : ℕ) → (Fin k → Qubits 4) → Qubits k → NativeSourceCanonicalBranchReader (S := S) P q n Y),
    (nativeSourcePristineGraphModeCellReader P p N K m hK hSize modes hModes (cipher N) reference (anchor N) T f (read N m)) =
      nativeSourcePristineGraphChartOriginalBookEquiv (S := S) (Y := Y) P p hN hm hK hSize modes hModes cipher reference T f
      (nativeSourcePristineGraphModeCellReader P q N' q.modes.length m' (hModes.trans hK) (hm ▸ hSize) q.modes rfl
        (cipher N') reference (anchor N') marked.1 marked.2 (read N' m')) := by
  intro q marked read
  subst N'
  subst m'
  cases hModes
  rfl

/-- The shared reader with the actual source mode book evaluates the
same uniform first-axis, pristine-reply, pad and mask cell that is used
by the authenticated recorded source theorem. -/
theorem nativeSourcePristineGraphModeCellReader_canonicalCell {S : QFHEScheme} {Y : Type*}
    [AddCommMonoid Y] [Module ℝ Y]
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N m : ℕ) (hK : p.modes.length = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (reference : Question 9)
    (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
    (T : Finset (Fin p.modes.length)) (f : ↥T → SourceDefectFamily)
    (read : (Fin m → Qubits 4) → Qubits m → NativeSourceCanonicalBranchReader (S := S) P p N Y) :
    let r := p.side
    let K := r*r
    ∀ (bg : NativeSourcePristineGraphBackground p.bits N),
    let pick := rspIndexedChoice p.calibration p.modes.length p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,fun _ => false)) (fun _ _ => Z)) cipher)
    let windows := rspSourceKeepWindows pick K N
    ∀ (hFull : windows.before.length = K),
    let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
    let family (i : Fin windows.before.length) :=
      if h : Fin.cast (hFull.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (hFull.trans hK.symm) i,h⟩) else none
    let order := nativeSourcePristineRetainedOrder pick hFull
    let hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks :=
      (nativeSourceLowCanonicalGraphFamily (d := T.card+1) pick hK hFull T (Nat.lt_succ_self _) f).2.1
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let hSlot : m ≤ windows.before.length := hSize.trans hFull.symm.le
    let hSource : m ≤ (rspSourceKeepWindows pick p.modes.length N).before.length := by rw [hK]; exact hSlot
    let clock := (finCongr (Nat.min_eq_left hSource).symm).toEmbedding.trans
      (nativeSourceOriginalGraphAxisClock pick p.modes.length N m)
    let e := nativeSourcePristineAttemptEmbedding marks pick N hFull
    ∀ (outside : {j : Fin N // j ∉ Set.range clock} → Qubits 2)
      (raw : ∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (first i.val) (next i.val) reference (windows.before.get i).1 (family i))
      (outsideTags : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (unchecked : NativeSourcePristineUncheckedPort r marks → Axis × Bool)
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
        windows.after)
      (copied : Fin K → Bool) (tags : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    let initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel := fun _ => ((Z,false),(Z,false))
    let axes (active : Fin m → Qubits 2) := (nativeSourceComputationTicketSplit clock).symm (active,outside)
    let setupForAxes (active : Fin m → Qubits 2) := nativeSourceSetupFromTagAxes p.bits N (fun i => (bg i,axes active i))
    let request (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :=
      rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (setupForAxes active tag) cipher)
    let hAxis (active : Fin m → Qubits 2) (tag : Fin N → Fin 8 → Axis) :
        sourceRequestPrepares (request active tag) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes
        (rspSourceSectionCoins (setupForAxes active tag) cipher)).trans
      ((nativeSourceOriginalComputationSetup_controls bg (axes active) (fun _ _ => false) tag cipher
        p.calibration p.defect p.modes).1.trans
        (nativeSourceOriginalTagSetup_controls (fun i => (bg i,fun _ => false)) tag (fun _ _ => Z) cipher
          p.calibration p.defect p.modes).1)
    let path (active : Fin m → Qubits 2) :=
      nativeSourcePristineComputationCell (S := S) (κ := p.security) (L := p.depth) (N := N) (r := r)
        P pick reference marks hFull (sourceFirstDecoder p.evalCode)
        (nativeSourceWindowKeptAnchor (N := N) windows (fun _ => 0)) (request active) family hMarked
          raw tail outsideTags unchecked initial
    let Comp := NativeSourcePristineSite r marks → Bool
    let AxisBook := Fin m → Qubits 2
    let Pad := Fin m → Qubits 4
    let Mask := Qubits m
    let pathKeep (axis : AxisBook) (comp : Comp) : K ≤ ((path axis comp).log K).retained.length := by
      let v := path axis comp
      have hPrep : sourceRequestPrepares v.request = pick := hAxis axis _
      have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares v.request) K N := by
        rw [hPrep]
        exact (rspSourceKeepWindows_spec pick K N).1
      exact ((v.retained_length K N (rspSourceKeepWindows_spec pick K N).2 hSchedule).trans hFull).ge
    nativeSourcePristineGraphModeCellReader P p N p.modes.length m hK hSize p.modes rfl cipher reference (fun _ => 0)
      T f read bg hFull outside raw outsideTags unchecked tail copied tags =
      (Fintype.card AxisBook : ℝ)⁻¹ • ∑ axis : AxisBook, ∑ comp : Comp,
        (Fintype.card Pad : ℝ)⁻¹ • ∑ pad : Pad, (Fintype.card Mask : ℝ)⁻¹ • ∑ mask : Mask,
          let v := path axis comp
          let keep := pathKeep axis comp
          let log := (v.log K).withCheckedTags r marks tags
          let density := NativeSourceLowFixedPath.canonicalOrientationDensity v hFull keep marks copied tags
          read pad mask pick marks hFull family hMarked v keep copied tags log density := by
  intro r K bg pick windows hFull marks family order hMarked first next hSlot hSource clock e
    outside raw outsideTags unchecked tail copied tags initial axes setupForAxes request hAxis path Comp AxisBook Pad Mask pathKeep
  rfl

/-- A single original raw source cell on the shared rank chart, with
the complete retained-step, trailing-response and copied-tag data. -/
abbrev NativeSourcePristineGraphRawCell {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] (N K m : ℕ) (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) : Type :=
  Σ bg : NativeSourcePristineGraphBackground p.bits N,
  let r := p.side
  let pick := nativeSourcePristineGraphPick p N K cipher bg
  let windows := rspSourceKeepWindows pick (r*r) N
  PSigma fun full : windows.before.length = r*r =>
  let clock := nativeSourcePristineGraphClock p N K m pick hK hSize full
  let marks := T.map ((rspTagVertexOrder r).trans (finCongr hK.symm)).symm.toEmbedding
  let family (i : Fin windows.before.length) :=
    if h : Fin.cast (full.trans hK.symm) i ∈ T then some (f ⟨Fin.cast (full.trans hK.symm) i,h⟩) else none
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let e := nativeSourcePristineAttemptEmbedding marks pick N full
  ({j : Fin N // j ∉ Set.range clock} → Qubits 2) ×
    (∀ i : Fin windows.before.length, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (first i.val) (next i.val) reference (windows.before.get i).1 (family i)) ×
    ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) ×
    (NativeSourcePristineUncheckedPort r marks → Axis × Bool) ×
    NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true))
      windows.after ×
    (Fin (r*r) → Bool) × (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)

def NativeSourcePristineGraphRawCell.eval {S : QFHEScheme} {Y : Type*}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P p N K m hK hSize cipher reference T f) : Y :=
  let data := cell.2.2
  read cell.1 cell.2.1 data.1 data.2.1 data.2.2.1 data.2.2.2.1 data.2.2.2.2.1 data.2.2.2.2.2.1 data.2.2.2.2.2.2

theorem NativeSourcePristineGraphRawCell.eval_apply {S : QFHEScheme} {O Y : Type*}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (read : NativeSourcePristineGraphRawReader (S := S) (Y := O → Y) P p N K m hK hSize cipher reference T f)
    (o : O) :
    cell.eval read o = cell.eval (fun bg full outside raw outTags unchecked tail s tags =>
      read bg full outside raw outTags unchecked tail s tags o) := by
  rcases cell with ⟨bg,full,outside,raw,outTags,unchecked,tail,s,tags⟩
  rfl

noncomputable def NativeSourcePristineGraphRawCell.minority {S : QFHEScheme}
    {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N K m : ℕ} {hK : K = p.side*p.side}
    {hSize : m ≤ p.side*p.side} {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f) : ℕ :=
  let marks := T.map ((rspTagVertexOrder p.side).trans (finCongr hK.symm)).symm.toEmbedding
  let data := cell.2.2
  let copied := data.2.2.2.2.2.1
  tagMinority marks (nativeSourceCopiedOrientation marks copied)

/-- Transport the same physical cell to a roster's actual original
mode book, using the original counts and unchanged source replies. -/
def nativeSourcePristineGraphRawCell_originalBook {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f ≃
      NativeSourcePristineGraphRawCell P q N' q.modes.length m' (hModes.trans hK) (hm ▸ hSize)
        (cipher N') reference marked.1 marked.2 := by
  intro q marked
  subst N'
  subst m'
  cases hModes
  exact Equiv.refl _

/-- Reading on the shared chart is exactly original evaluation at the
transported cell. The literal minority test is the same on both charts. -/
theorem nativeSourcePristineGraphRawCell_originalBook_eval {S : QFHEScheme} {Y : Type*}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f) :
    let q := {p with modes := modes}
    let marked := nativeSourceCastFamily hModes.symm T f
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let transport := nativeSourcePristineGraphChartOriginalBookEquiv (S := S) (Y := Y)
      P p hN hm hK hSize modes hModes cipher reference T f
    actual.minority = cell.minority ∧
      ∀ (read : NativeSourcePristineGraphRawReader (S := S) (Y := Y) P q N' q.modes.length m'
        (hModes.trans hK) (hm ▸ hSize) (cipher N') reference marked.1 marked.2),
        cell.eval (transport read) = actual.eval read := by
  intro q marked actual transport
  subst N'
  subst m'
  cases hModes
  exact ⟨rfl,fun _ => rfl⟩

end QSampVerif.HNTest.NativeMeasurement

end


