-- Prove2me | Definitions.hex_de.hex_d2.Def_CVQC_GraphState_e397f42afe
-- name    : CVQC_GraphState_e397f42afe
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:53:24.101477+00:00
-- url     : https://prove2.me/theorems/ded2eead-1dc3-5c9f-96e6-f64b9635b0d3
-- title:
--   Original Ranked Graph Common Observer
-- statement:
--   - **Original Ranked Graph Common Observer.** The shared source clock of an actual admitted roster still has the complete selected-pad continuation of that roster.
--   - **Original Ranked Graph Common Reference.** The positive reference at one original Bell and source Kraus row.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphCommonObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCommonObserver.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphCommonReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCommonReference.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphCommonObserver.lean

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

import Definitions.hex_a9.hex_13.Def_CVQC_GraphState_36487aa51b
import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
import Definitions.hex_7c.hex_4a.Def_CVQC_GraphState_aefdb15c54
import Definitions.hex_36.hex_1a.Def_CVQC_GraphState_f4c7adbe14


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCommonObserver


set_option autoImplicit false
set_option maxHeartbeats 5700000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval NativeLabel Distillation MBQCPadWord
open RealCompilerLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationRunTapes
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput compiledTargetCircuit NativeFixedTranscript.Path

/-- The shared source clock of an actual admitted roster still has the
complete selected-pad continuation of that roster. -/
theorem protocolNativeOriginalGraph_fourPadFamily_onCommonRecord
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank context : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCap : V.msgBound = beforeCCZ.msgBound) (hFrontCap : beforeCCZ.msgBound = front.msgBound)
    (hContext : ProtocolFourRosterContextSpec beforeCCZ offset bank context)
    (hNext : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < front.rounds x → V.next (V.view x tape tr) = front.next (front.view x tape tr))
    {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (reference : Str)
    (p : RSPPublicSetup) [NeZero p.side] (N : ℕ) (priorLog : RSPAttemptLog) :
    let x := commonInput lam C
    let first := (offset x).length
    let plans := protocolRosterPlansFromTape lam C first reference
    let hCols := protocolRosterPlansFromTape_columns_pos lam C first reference
    let A := OriginalRecordedSelectedRows lam C
    let O := Qubits (compiledTargetCircuit lam C).outW.length
    let selected := protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C reference
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let decode s : Option O := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    let Seed := (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)
    let stop := 2*N
    let edge := mbqcPlanEdgeRounds plans
    let terminal := (mbqcOriginalTerminalSizes plans).sum
    let Read := (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)
    p = protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans →
    N = rspAttemptCount p.calibration p.modes.length p.defect →
    ∀ (w : Seed → Str × Transcript) (log : Seed → RSPAttemptLog)
      (observe : Outcome P.steps[stop]? → Path P (stop+1) edge → Path P (stop+1+edge) terminal → Read),
    (∀ s, ProtocolSourceLogRealized S p (V.msgBound x) ((w s).1.drop bits) (log s) (w s) ∧
      (w s).1.drop first = reference.drop first ∧
      protocolRosterPlansFromTape lam C first (w s).1 = plans ∧
      originalRSPGraphSeed plans (log s) (w s).1 bits = s ∧ p.modes.length ≤ (log s).retained.length ∧
      rspAttemptChecks p.calibration p.defect p.modes.length (log s) = true ∧
      rspVerifierTagMessage p.side (log s) = rspVerifierTagMessage p.side priorLog ∧
      ∀ raw, rspTagReplyAccepted p.side (log s) raw = rspTagReplyAccepted p.side priorLog raw) →
    protocolNativeGraphOriginalRecordedObserverSupported (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog selected observe →
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V P lam C stop p.side decode
      plans hCols w priorLog selected observe →
    ∀ (a : Outcome P.steps[stop]?) (e : Path P (stop+1) edge) (t : Path P (stop+1+edge) terminal),
      (∀ table : A → ZMod 2 × ZMod 2, observe a e t table = 0) ∨
      ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P reference
        (observe a e t) := by
  intro x first plans hCols A O selected bits decode Seed stop edge terminal Read hp hN
  subst N
  subst p
  intro w log observe hSource hObserve hRepresents a e t
  let roster := protocolNativeOriginalGraph_geometryRoster hLayout family b suffix lam C reference
  refine protocolNativeOriginalGraph_fourPadFamily_onRecord hFront hAuth hLayout hCap hFrontCap hContext hNext
    (Ref := Ref) P lam C reference priorLog roster w log hCols a e t observe ?_ hObserve hRepresents
  intro s
  obtain ⟨hReal,hTail,_,hSeed,hKeep,hPass,_,hTag⟩ := hSource s
  exact ⟨hReal,hTail,hSeed,hKeep,hPass,hTag⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphCommonReference


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel Distillation MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate2_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate2_Workspace (P : Prover) (r : ℕ) := Qubits P.n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate2_Live (plans : List MBQCCopyPlan) := ∀ i : Fin plans.length, MBQCOriginalRosterCopyWords plans 0 i

/-- The positive reference at one original Bell and source Kraus row. -/
def nativeOriginalGraphIncomingMass {L : Type*}
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (ν : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt)
    (u : cell.OriginalGraphUnused) (a : Outcome (nativeRecordedGraphProver P majority).steps[2*N]?)
    (i : cell.OriginalRawArm) : ℝ :=
  let r := p.side
  let bell := (nativeRecordedGraphProver P majority).steps[2*N]?
  let log := cell.originalGraphPriorLog p.modes
  let η := cell.originalGraphSpectator p.modes hModes majority u
  let pauli := nativeSourcePauliReadoutWord cell.originalGraphMinority (cell.originalGraphMinority_card.trans_le hCut) q
  let H := responseKraus bell ((rspVerifierTagMessage r log).take cap) a
  let coeff ν := if book.allow (letter ν) then book.coefficient (letter ν) i else 0
  let arm := originalGraphSourceCommonSide plans hm hSize cell.originalMarkedPositions whereAt H majority pauli
    cell.minority t η coeff ν
  refMass (liveReference (cvqcPrivate2_Live plans) (amplitudeDensity η)) arm.cipher

/-- Positivity of the same original source reference before any
conditional graph or target read. -/
theorem nativeOriginalGraphIncomingMass_nonneg {L : Type*}
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (ν : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt)
    (u : cell.OriginalGraphUnused) (a : Outcome (nativeRecordedGraphProver P majority).steps[2*N]?)
    (i : cell.OriginalRawArm) :
    0 ≤ nativeOriginalGraphIncomingMass cell plans hm hModes whereAt majority cap q hCut book letter ν u a i := by
  unfold nativeOriginalGraphIncomingMass
  let η := cell.originalGraphSpectator p.modes hModes majority u
  have hΩ := liveReference_pos (L := cvqcPrivate2_Live plans) _ (Matrix.posSemidef_vecMulVec_self_star η)
  exact (RCLike.nonneg_iff.mp ((hΩ.mul_mul_conjTranspose_same _).trace_nonneg)).1

/-- Average the original incoming reference over the complete tape.
The public angles and final corrections retain their uniform weights. -/
def nativeOriginalGraphIncomingFrameMass {A Q L : Type*}
    [Fintype A] [Fintype Q] {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (ν : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt) : ℝ :=
  let bell := (nativeRecordedGraphProver P majority).steps[2*N]?
  let log := cell.originalGraphPriorLog p.modes
  let pass (a : Outcome bell) := rspTagReplyAccepted p.side log ((reply bell a).take cap) = true
  graphRecordedFrameMean cell.originalGraphRecordScale pass
    (fun u a i (_ : A) (_ : Q) => nativeOriginalGraphIncomingMass cell plans hm hModes whereAt majority cap
      q hCut book letter ν u a i)

/-- On the representative roster, the guarded original graph Fourier
arms are bounded by the positive first-axis reference of the same
packed source cell. This keeps the physical Bell guard, raw Kraus word and
unused copied source labels in the averaging measure. -/
theorem OriginalPackedGraphSourceBook.incomingCommonFrameReference {A Q L : Type*}
    [Fintype A] [Fintype Q] [Nonempty A] [Nonempty Q]
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side]
    {N K m : ℕ} {hK : K = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin K)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize cipher reference T f)
    (plans : List MBQCCopyPlan) (hm : m = mbqcPlanVertices plans)
    (hModes : p.modes.length = K) (whereAt : Fin (p.side*p.side) → Prop)
    (majority : Bool) (cap graphCap : ℕ) {t : ℕ} (q : Fin t → Fin 4) (hCut : cell.minority ≤ t)
    {side : Bool} {modes : List RSPComputationMode} (book : OriginalPackedGraphSourceBook cell modes side L)
    (hModeBook : modes = p.modes)
    (letter : OriginalGraphSourceLabels plans (hm ▸ hSize) cell.originalMarkedPositions whereAt → L)
    (hKey : ∀ key : Fin (mbqcPlanVertices plans) → Key,
      book.word (key ∘ finCongr hm) =
        letter (originalGraphSourceWord plans (hm ▸ hSize) cell.originalMarkedPositions whereAt key))
    (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (hScore : rspAttemptChecks p.calibration p.defect (p.side*p.side)
      ((cell.originalBase p.modes).log (p.side*p.side)) = true) :
    (∑ ν, nativeOriginalGraphIncomingFrameMass (A := A) (Q := Q)
      cell plans hm hModes whereAt majority cap q hCut book letter ν) ≤
      (2 : ℝ)^T.card * cell.eval (nativeSourcePristineGraphReferenceReader P p N K m hK hSize hModes
        cipher reference (fun _ => 0) T f side) := by
  subst modes
  subst m
  cases hModes
  let marks := cell.originalMarkedPositions
  let e := originalGraphSourceEquator plans hSize marks whereAt
  let z := originalGraphSourceComp plans hSize marks whereAt
  let eq := mbqcOriginalGraphMarkedEmbedding plans e
  let co := mbqcOriginalGraphMarkedEmbedding plans z
  let Labels := OriginalGraphSourceLabels plans hSize marks whereAt
  let words (key : Fin (mbqcPlanVertices plans) → Key) :=
    originalGraphSourceWord plans hSize marks whereAt key
  have hWord (key : Fin (mbqcPlanVertices plans) → Key) : book.word key = letter (words key) := hKey key
  let refBook : OriginalPackedGraphSourceBook cell p.modes side Labels :=
    ⟨words,book.coefficient ∘ letter,book.allow ∘ letter,book.axis,
      (fun key => by
        have h := book.keyed key
        rw [hWord key] at h
        exact h),book.ticketed⟩
  let r := p.side
  let prover := nativeRecordedGraphProver P majority
  let bell := prover.steps[2*N]?
  let log := cell.originalGraphPriorLog p.modes
  let pass (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap) = true
  let U := cell.OriginalGraphUnused
  let Ref := Qubits (r*r-mbqcPlanVertices plans) × cvqcPrivate2_Workspace P r
  let inst : DecidableEq (cvqcPrivate2_Workspace P r) := Classical.decEq _
  let _ : DecidableEq (cvqcPrivate2_Workspace P r) := inst
  let graph := mbqcOriginalRosterCuts plans Ref graphCap (fun i => plans[i].choice.mode)
    (fun j => nativePacketProverStep prover (2*N+1+j))
  let Angles := MBQCOriginalCopyChoices (fun j => (graph j).Angle) 0 (mbqcPlanEdgeRounds plans)
  let Phase := cvqcPrivate2_Rows plans → ZMod 4
  let _ : Nonempty Angles := ⟨MBQCOriginalCopyChoices.ofFunction
    (mbqcOriginalRosterCuts_defaultAngle plans Ref graphCap (fun i => plans[i].choice.mode)
      (fun j => nativePacketProverStep prover (2*N+1+j))) 0 (mbqcPlanEdgeRounds plans)⟩
  let η (u : U) := cell.originalGraphSpectator p.modes rfl majority u
  let pauli := nativeSourcePauliReadoutWord cell.originalGraphMinority (cell.originalGraphMinority_card.trans_le hCut) q
  let ψ (w : Qubits (mbqcPlanVertices plans)) := ∏ j : Fin (mbqcPlanVertices plans),
    (computationSiteLabel ((p.modes.getD j.val .computational).axis 0) false).unpadded (w j)
  let E := mbqcOriginalRosterInputEquiv plans Ref
  let left (a : Outcome bell) (i : cell.OriginalRawArm) (ν : Labels) :=
    if refBook.allow ν then responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
      protocolNativeGraphSourceEntryCipher plans hSize majority pauli cell.minority t (refBook.coefficient ν i) else 0
  let incoming (u : U) (a : Outcome bell) (i : cell.OriginalRawArm) (ν : Labels) :=
    refMass (liveReference (cvqcPrivate2_Live plans) (amplitudeDensity (η u)))
      (mbqcOriginalRosterSourceFourierSide eq co (left a i) (fun x => ψ (E x).1 * η u (E x).2) ν).cipher
  let cost := (2 : ℝ)^T.card * cell.eval (nativeSourcePristineGraphReferenceReader P p N p.modes.length
    (mbqcPlanVertices plans) hK hSize rfl cipher reference (fun _ => 0) T f side)
  have hRef : (∑ ν : Labels, graphRecordedFrameMean cell.originalGraphRecordScale pass
      (fun u a i (_ : Angles) (_ : Phase) => incoming u a i ν)) ≤ cost :=
    refBook.incomingFrameReference plans hSize cell side columns eq co (fun key => by
      change words (mbqcOriginalRosterInputKeysEquiv plans key) = _
      unfold words originalGraphSourceWord
      rw [Equiv.symm_apply_apply]) majority cap graphCap ψ pauli hCut hScore
  have hMatrix (a : Outcome bell) (i : cell.OriginalRawArm) (ν : Labels) :
      protocolNativeGraphSourceCommonCipher plans rfl hSize
        (responseKraus bell ((rspVerifierTagMessage r log).take cap) a) majority pauli cell.minority t
        (if book.allow (letter ν) then book.coefficient (letter ν) i else 0) = left a i ν := by
    change _ = if book.allow (letter ν) then _ else 0
    by_cases h : book.allow (letter ν)
    · simp only [if_pos h,protocolNativeGraphSourceCommonCipher_self]
      rfl
    · simp only [if_neg h,protocolNativeGraphSourceCommonCipher_self,protocolNativeGraphSourceEntryCipher_zero,Matrix.mul_zero]
  refine (Finset.sum_congr rfl fun ν _ => ?_).le.trans hRef
  refine (graphRecordedFrameMean_congr _ _ _ _ ?_).trans
    (graphRecordedFrameMean_incomingPublic cell.originalGraphRecordScale pass (fun u a i => incoming u a i ν))
  intro u a i θ τ _
  change refMass (liveReference (cvqcPrivate2_Live plans) (amplitudeDensity (η u))) _ = incoming u a i ν
  unfold incoming originalGraphSourceCommonSide
  change refMass _ (instrumentFourierCoeff _ (sourcePhaseCharacter ν)) =
    refMass _ (instrumentFourierCoeff (left a i) (sourcePhaseCharacter ν))
  congr 2
  exact funext (hMatrix a i)

end

end QSampVerif.HNTest.NativeMeasurement

end


