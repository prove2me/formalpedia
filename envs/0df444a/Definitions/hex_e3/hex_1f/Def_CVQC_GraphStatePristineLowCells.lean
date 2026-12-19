-- Prove2me | Definitions.hex_e3.hex_1f.Def_CVQC_GraphStatePristineLowCells
-- name    : CVQC_GraphStatePristineLowCells
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T05:25:29.705263+00:00
-- url     : https://prove2.me/theorems/e31fd935-640e-5fb7-821a-e7f2e6ee9908
-- title:
--   Pristine low cells and averages
-- statement:
--   Physical Bell-minority contributions on fixed cells and their average over the original private observations.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolNativePristineLowCell](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowCell.lean), [Lem_QSampVerif_ProtocolNativePristineLowAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePristineLowCell.lean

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

import Definitions.hex_66.hex_77.Def_CVQC_StatePreparation_a368411a46


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineLowCell


set_option autoImplicit false
set_option maxRecDepth 13000
set_option maxHeartbeats 4700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

private abbrev cvqcPrivate1_Density (n k : ℕ) := Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ

/-- On a fixed cell of the exact original private setup and raw
response average, the physical Bell-minority contribution has its
relative bound against the actual original source-only endpoints. -/
theorem protocolNativePristineLowCell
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
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (pick : ℕ → Bool), K = p.side*p.side →
    rspIndexedChoice p.calibration K p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins (fun _ _ => Z)) cipher) = pick →
    let windows := rspSourceKeepWindows pick (p.side*p.side) N
    ∀ (hLen : windows.before.length = p.side*p.side) (marks : Finset (RSPTagVertex p.side))
      (anchor : ℕ → Fin 9) (reference : Question 9) (t : ℝ),
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let chart := nativeSourcePristineLabelEquiv p.side marks
    let tag := nativeSourceExactTagTicketSplit e
    let order := nativeSourcePristineRetainedOrder pick hLen
    let count := windows.before.length
    let A := Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel
    ∀ (modes : Fin count → Option SourceDefectFamily)
      (hMarked : ∀ i, (modes i).isSome = true ↔ order.symm i ∈ marks)
      (raw : ∀ i : Fin count, NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
        (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
        reference (windows.before.get i).1 (modes i))
      (tail : NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
        (nativeOriginalSourceStep P count j false) (nativeOriginalSourceStep P count j true)) windows.after)
      (other : {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)
      (comp : NativeSourcePristineSite p.side marks → Bool)
      (unchecked : NativeSourcePristineUncheckedPort p.side marks → Axis × Bool) (initial : A)
      (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input),
    let privateLabels (a : A) := chart.symm ((a,unchecked),comp)
    let sampledSetup (a : A) := nativeSourceSetupFromTagAxes p.bits N setupCoins
      (tag.symm ((fun v => (privateLabels a v).1),other))
    let request (a : A) := rspIndexedRequest p.calibration p.defect p.modes (rspSourceSectionCoins (sampledSetup a) cipher)
    let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order modes hMarked
    let split := nativeSourceLowWindowLabelsSplit P S p.security p.depth windows reference modes
    let path (a : A) : NativeSourceLowFixedPath P S p.security p.depth windows modes :=
      ⟨request a,sourceFirstDecoder p.evalCode,anchor,reference,
        split.symm (raw,pristine.symm (fun v => (privateLabels a v).2)),tail⟩
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let total := ∑ a : A, (effect ((path a).log K) * (path a).signedCore input).trace.re
    let side (dir : Bool) := ∑ a : A, (nativeSourcePassEffect P.n K p.calibration p.defect (path a).request
      (path a).trailing.1 * (path a).positiveCore input dir).trace.re
    ∃ hKeep : p.side*p.side ≤ ((path initial).log (p.side*p.side)).retained.length,
    let payoffs := (path initial).checkedOrientationPayoffs hLen hKeep input hInput marks t effect
    total = payoffs.1+payoffs.2 ∧ (∀ dir, 0 ≤ side dir) ∧
      |payoffs.1| ≤ (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card) *
        Real.sqrt (side false) * Real.sqrt (side true) ∧
      ∀ dir, side dir = (path initial).scoredSourceReferenceMass hLen hKeep input hInput marks
        p.calibration p.defect K dir := by
  intro x K N cap later sideInstance advice packetSize data gates reports hPackets hReports hNine hStop hRounds
    setupCoins cipher pick hK hPick windows hLen marks anchor reference t e chart tag order count A modes hMarked
    raw tail other comp unchecked initial input hInput privateLabels sampledSetup request pristine split path effect total side
  obtain ⟨hKeep,hPath⟩ := @nativeSourcePristineLow_group S p.security p.depth p.bits N p.side sideInstance
    P p.calibration p.defect p.modes hK setupCoins cipher
    pick hLen marks (sourceFirstDecoder p.evalCode) anchor reference hPick modes hMarked raw tail other comp unchecked initial input hInput
  let baseline := path initial
  let I (i : Fin (p.side*p.side)) := NativeSourceMarkedSideKrausIndex S p.security p.depth
    (nativeOriginalRetainedStep P windows false i.val)
  let T := cast (congrArg (cvqcPrivate1_Density P.n) hLen) baseline.trailing.2
  let X := baseline.orientationHistory hLen hKeep input hInput false
  let right (i : Fin (p.side*p.side)) := (baseline.retained (Fin.cast hLen.symm i) true).marked
  let X₂ : NativeSourceOrientationHistory S p.security p.depth P.n p.side I := {X with defect := right}
  let Xs (s : Fin (p.side*p.side) → Bool) : NativeSourceOrientationHistory S p.security p.depth P.n p.side I := {X with copied := s}
  let W := nativeSourceFixedOrientationWeight (marks.map (rspTagVertexOrder p.side).toEmbedding)
  let E (a : A) := effect (X.log.withCheckedTags p.side marks a)
  let minority := X.groupedMinorityMass marks t right T E
  have hBaseline : sourceRequestPrepares baseline.request = pick := by
    have same := (nativeSourceOriginalTagSetup_controls setupCoins
      (tag.symm ((fun v => (privateLabels initial v).1),other)) (fun _ _ => Z) cipher
      p.calibration p.defect p.modes).1
    change sourceRequestPrepares (request initial) = _
    unfold request
    rw [nativeSourceIndexedRequest_prepares]
    exact same.trans hPick
  obtain ⟨rows,hClock,hRows,hValid⟩ := baseline.openedRows_atKeptWindows hBaseline
  have hLog : X.log = nativeSourceGroupedLog K (request initial) baseline.trailing.1 :=
    congrArg (fun k => nativeSourceGroupedLog k (request initial) baseline.trailing.1) hK.symm
  have hLogs (a : A) : (path a).log K = X.log.withCheckedTags p.side marks a :=
    (congrArg (fun k => (path a).log k) hK).trans (hPath a).1
  have hLeft (a : A) : (path a).positiveCore input false = X.coreDensity marks a T := (hPath a).2.1
  have hRight (a : A) : (path a).positiveCore input true = X₂.coreDensity marks a T := (hPath a).2.2.1
  have hSigned (a : A) : (path a).signedCore input = ∑ s : Fin (p.side*p.side) → Bool,
      W • (Xs s).signedCoreDensity marks a right T := (hPath a).2.2.2
  let pass (a : A) := if rspAttemptChecks p.calibration p.defect K (X.log.withCheckedTags p.side marks a)
    then (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) else 0
  have hBound : |minority| ≤ (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card) *
      Real.sqrt (∑ a : A, (pass a * X.coreDensity marks a T).trace.re) *
      Real.sqrt (∑ a : A, (pass a * X₂.coreDensity marks a T).trace.re) := by
    subst p
    exact protocolNativeClosedMinorityGroup hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight
      lam C base advice packetSize data gates reports hPackets hReports hNine (sampledSetup initial) cipher
      baseline.trailing.1 rows hClock hRows hValid hStop hRounds I X hLog marks t right T
  have hRead := X.groupedMinorityMass_readPaths marks t right T effect p.calibration p.defect K hBound
    (fun a => (path a).log K) (fun a => (path a).positiveCore input false) (fun a => (path a).positiveCore input true)
    (fun a => (path a).signedCore input) hLogs hLeft hRight hSigned
  refine ⟨hKeep,hRead.1,?_,hRead.2.2.2,?_⟩
  · intro dir
    cases dir
    · exact hRead.2.1
    · exact hRead.2.2.1
  · intro dir
    cases dir
    · exact nativeSourcePristineSideMass_eq_scoredCopiedReference X marks p.calibration p.defect K T path false hLogs hLeft
    · exact nativeSourcePristineSideMass_eq_scoredCopiedReference X₂ marks p.calibration p.defect K T path true hLogs hRight

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePristineLowAverage


set_option autoImplicit false
set_option maxRecDepth 13200
set_option maxHeartbeats 5100000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeLabel NativeFixedTranscript TriorthogonalCCZ
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

attribute [local irreducible] protocolPreparationFrontSetup protocolRosterPlansFromTape

/-- The exact private-tag average partitions one original low-source
family into its Bell minority term and its retained small-minority
physical payoff. Both comparisons use the averaged original positive
source windows with the source-only score condition. -/
theorem protocolNativePristineLowAverage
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
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) (lam : ℕ) (C : TargetCircuit) (base : Str) (p : RSPPublicSetup)
    (hP : p = protocolPreparationFrontSetup (family lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length base)) :
    let x := commonInput lam C
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let cap := V.msgBound x
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    ∀ [_side : NeZero p.side] (_advice : RSPPreparedSourceAdvice S p.security p.depth cap)
      (packetSize data gates reports : ℕ) (_hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports),
    reports ≤ cap → 9 ≤ cap → 2*N+1 ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    ∀ (setupCoins : Fin N → NativeSourceSetupWithoutTags p.bits) (cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth)
      (pick : ℕ → Bool), K = p.side*p.side →
    ∀ (hPick : rspIndexedChoice p.calibration K p.defect
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins (fun _ _ => Z)) cipher) = pick),
    let windows := rspSourceKeepWindows pick (p.side*p.side) N
    ∀ (hLen : windows.before.length = p.side*p.side) (marks : Finset (RSPTagVertex p.side))
      (anchor : ℕ → Fin 9) (reference : Question 9) (t : ℝ),
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    let chart := nativeSourcePristineLabelEquiv p.side marks
    let tag := nativeSourceExactTagTicketSplit e
    let order := nativeSourcePristineRetainedOrder pick hLen
    let count := windows.before.length
    let A := Fin (NativeSourceCheckedCount p.side marks) → RSPTagPairLabel
    ∀ (modes : Fin count → Option SourceDefectFamily)
      (hMarked : ∀ i, (modes i).isSome = true ↔ order.symm i ∈ marks) (initial : A) (ψ : QState P.n)
      (hψ : 0 ≤ Matrix.vecMulVec ψ (star ψ)),
    let Background (i : Fin count) := NativeSourceLowWindowBackgroundRaw P S p.security p.depth i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      reference (windows.before.get i).1 (modes i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S p.security p.depth
      (nativeOriginalSourceStep P count j false) (nativeOriginalSourceStep P count j true)) windows.after
    let Cell := (∀ i, Background i) × ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) ×
      (NativeSourcePristineSite p.side marks → Bool) × (NativeSourcePristineUncheckedPort p.side marks → Axis × Bool) × Tail
    let _cells : Finset Cell := (Finset.univ : Finset (∀ i, Background i)).product
      ((Finset.univ : Finset ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)).product
        ((Finset.univ : Finset (NativeSourcePristineSite p.side marks → Bool)).product
          ((Finset.univ : Finset (NativeSourcePristineUncheckedPort p.side marks → Axis × Bool)).product (Finset.univ : Finset Tail))))
    let request (axes : Fin N → Fin 8 → Axis) := rspIndexedRequest p.calibration p.defect p.modes
      (rspSourceSectionCoins (nativeSourceSetupFromTagAxes p.bits N setupCoins axes) cipher)
    let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order modes hMarked
    let split := nativeSourceLowWindowLabelsSplit P S p.security p.depth windows reference modes
    let _baseline (f : Cell) : NativeSourceLowFixedPath P S p.security p.depth windows modes :=
      let z := chart.symm ((initial,f.2.2.2.1),f.2.2.1)
      ⟨request (tag.symm ((fun v => (z v).1),f.2.1)),sourceFirstDecoder p.evalCode,anchor,reference,
        split.symm (f.1,pristine.symm (fun v => (z v).2)),f.2.2.2.2⟩
    let effect := protocolGroupedSourceEffect S p V x P decode weight later
    let mode (i : Fin count) := (modes i).elim (.inl true) Sum.inr
    let pairs (axes : Fin N → Fin 8 → Axis) :=
      nativeSourceMarkedPairWindows P S p.security p.depth windows anchor (sourceFirstDecoder p.evalCode)
        (fun j _ => request axes j)
        (nativeWindowChoice reference (sourceFirstDecoder p.evalCode) anchor (nativeSourceWindowKeptAxes windows (request axes)))
        ψ ψ mode
    let payoff (axes : Fin N → Fin 8 → Axis) := nativeSourceHistoryObservable P.n count
      (fun h => effect (nativeSourceGroupedLog K (request axes) h)) (nativeSourcePairedDensity P.n count (pairs axes))
    let side (right : Bool) (axes : Fin N → Fin 8 → Axis) :=
      nativeSourcePairedSideMass (nativeSourcePassEffect P.n K p.calibration p.defect (request axes)) (pairs axes) right
    let law (axes : Fin N → Fin 8 → Axis) := ∏ i, sourceDiagnosticExactLaw (axes i)
    let endpoint (right : Bool) := ∑ axes : Fin N → Fin 8 → Axis, law axes * side right axes
    let _cellWeight := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    let hRequests (a : Fin N → Fin 8 → Axis) : sourceRequestPrepares (request a) = pick :=
      (nativeSourceIndexedRequest_prepares p.calibration p.defect p.modes _).trans
        ((nativeSourceOriginalTagSetup_controls setupCoins a (fun _ _ => Z) cipher p.calibration p.defect p.modes).1.trans hPick)
    let parts := nativeSourcePristineLowParts P S p.security p.depth pick reference marks hLen
      (sourceFirstDecoder p.evalCode) anchor request hRequests (Matrix.vecMulVec ψ (star ψ)) hψ t effect modes hMarked initial
    let referenceMass (right : Bool) := nativeSourcePristineLowFold P S p.security p.depth pick reference marks hLen
      (sourceFirstDecoder p.evalCode) anchor request hRequests modes hMarked initial
      (fun path hKeep => path.scoredSourceReferenceMass hLen hKeep (Matrix.vecMulVec ψ (star ψ)) hψ marks
        p.calibration p.defect K right)
    (∑ axes : Fin N → Fin 8 → Axis, law axes * payoff axes) = parts.1+parts.2 ∧
      (∀ right, 0 ≤ endpoint right) ∧
      |parts.1| ≤ (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card) *
        Real.sqrt (endpoint false) * Real.sqrt (endpoint true) ∧
      ∀ right, endpoint right = referenceMass right := by
  intro x K N cap later sideInstance advice packetSize data gates reports hPackets hReports hNine hStop hRounds
    setupCoins cipher pick hK hPick windows hLen marks anchor reference t e chart tag order count A modes hMarked initial ψ hψ
    Background Tail Cell cells request pristine split baseline effect mode pairs payoff side law endpoint cellWeight hRequests parts referenceMass
  let R (i : Fin count) := NativeSourceLowActiveWindowRaw P S p.security p.depth i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    reference (windows.before.get i).1 (modes i)
  let rawPath (axes : Fin N → Fin 8 → Axis) (raw : ∀ i, R i) (tail : Tail) :
      NativeSourceLowFixedPath P S p.security p.depth windows modes :=
    ⟨request axes,sourceFirstDecoder p.evalCode,anchor,reference,raw,tail⟩
  let input := Matrix.vecMulVec ψ (star ψ)
  let signed (axes : Fin N → Fin 8 → Axis) (raw : ∀ i, R i) (tail : Tail) :=
    let q := rawPath axes raw tail
    (effect (q.log K) * q.signedCore input).trace.re
  let positive (right : Bool) (axes : Fin N → Fin 8 → Axis) (raw : ∀ i, R i) (tail : Tail) :=
    let q := rawPath axes raw tail
    (nativeSourcePassEffect P.n K p.calibration p.defect q.request q.trailing.1 * q.positiveCore input right).trace.re
  let read (F : (Fin N → Fin 8 → Axis) → (∀ i, R i) → Tail → ℝ) (f : Cell) (a : A) :=
    let z := chart.symm ((a,f.2.2.2.1),f.2.2.1)
    F (tag.symm ((fun v => (z v).1),f.2.1)) (split.symm (f.1,pristine.symm (fun v => (z v).2))) f.2.2.2.2
  let mass (F : (Fin N → Fin 8 → Axis) → (∀ i, R i) → Tail → ℝ) (f : Cell) := ∑ a : A, read F f a
  have hSplit (F : (Fin N → Fin 8 → Axis) → (∀ i, R i) → Tail → ℝ) :
      (∑ axes : Fin N → Fin 8 → Axis, law axes * ∑ raw : ∀ i, R i, ∑ tail : Tail, F axes raw tail) =
      ∑ f ∈ cells, cellWeight * mass F f :=
    (nativeSourcePristineLow_exactAverage_withTail P S p.security p.depth pick reference marks hLen modes hMarked F).trans
      (Finset.mul_sum ..)
  have hPayoff (axes : Fin N → Fin 8 → Axis) : payoff axes = ∑ raw : ∀ i, R i, ∑ tail : Tail, signed axes raw tail :=
    nativeSourceLowPath_signedPayoff P S p.security p.depth windows (sourceFirstDecoder p.evalCode) (request axes) anchor
      reference modes ψ ψ (fun h => effect (nativeSourceGroupedLog K (request axes) h))
  have hSide (right : Bool) (axes : Fin N → Fin 8 → Axis) :
      side right axes = ∑ raw : ∀ i, R i, ∑ tail : Tail, positive right axes raw tail :=
    nativeSourceLowPath_positivePayoff P S p.security p.depth windows (sourceFirstDecoder p.evalCode) (request axes) anchor
      reference modes ψ right (nativeSourcePassEffect P.n K p.calibration p.defect (request axes))
  have hCells (f : Cell) := protocolNativePristineLowCell hFront hProj hSuffix hPrior hCap hNext P decode weight hWeight lam C base p hP
    advice packetSize data gates reports hPackets hReports hNine hStop hRounds setupCoins cipher pick hK hPick
    hLen marks anchor reference t modes hMarked f.1 f.2.2.2.2 f.2.1 f.2.2.1 f.2.2.2.1 initial input hψ
  let hKeep (f : Cell) : p.side*p.side ≤ ((baseline f).log (p.side*p.side)).retained.length := Classical.choose (hCells f)
  let part (f : Cell) := (baseline f).checkedOrientationPayoffs hLen (hKeep f) input hψ marks t effect
  let loss := (24 / 25 : ℝ)^(((8-5*Real.sqrt 2)/2)*t - 8*marks.card)
  have hTerm (f : Cell) : mass signed f = (part f).1+(part f).2 ∧
      (∀ right, 0 ≤ mass (positive right) f) ∧
      |(part f).1| ≤ loss * Real.sqrt (mass (positive false) f) * Real.sqrt (mass (positive true) f) ∧
      ∀ right, mass (positive right) f = (baseline f).scoredSourceReferenceMass hLen (hKeep f) input hψ marks
        p.calibration p.defect K right :=
    Classical.choose_spec (hCells f)
  have hEnd (right : Bool) : endpoint right = ∑ f ∈ cells, cellWeight * mass (positive right) f := by
    unfold endpoint
    simp only [hSide]
    exact hSplit _
  have hParts : parts = (∑ f ∈ cells, cellWeight * (part f).1, ∑ f ∈ cells, cellWeight * (part f).2) := rfl
  have hReference (right : Bool) : endpoint right = referenceMass right := by
    rw [hEnd]
    change (∑ f ∈ cells, cellWeight * mass (positive right) f) =
      ∑ f ∈ cells, cellWeight * (baseline f).scoredSourceReferenceMass hLen (hKeep f) input hψ marks
        p.calibration p.defect K right
    exact Finset.sum_congr rfl fun f _ => congrArg (cellWeight * ·) ((hTerm f).2.2.2 right)
  rw [hParts]
  refine ⟨?_,?_,?_,hReference⟩
  · simp only [hPayoff]
    rw [hSplit signed,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => by rw [(hTerm f).1,mul_add]
  · intro right
    rw [hEnd]
    exact Finset.sum_nonneg fun f _ => mul_nonneg (by unfold cellWeight; positivity) ((hTerm f).2.1 right)
  · rw [hEnd,hEnd]
    exact nativeSourceWeightedSignedBound cells (fun _ => cellWeight) (mass (positive false)) (mass (positive true))
      (fun f => (part f).1) loss (by unfold loss; positivity) (fun _ => by unfold cellWeight; positivity)
      (fun f => (hTerm f).2.1 false) (fun f => (hTerm f).2.1 true) (fun f _ => (hTerm f).2.2.1)

end QSampVerif.HNTest.NativeMeasurement

end


