-- Prove2me | Definitions.hex_cc.hex_0e.Def_CVQC_Protocol_2800c19156
-- name    : CVQC_Protocol_2800c19156
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T03:26:57.618697+00:00
-- url     : https://prove2.me/theorems/cc0e212e-ed19-53c5-b00a-88fb1f09c3ff
-- title:
--   Selected Terminal Pad Coordinates
-- statement:
--   - **Selected Terminal Pad Coordinates.** The disclosed slice of the original wire log is fixed by equality of its binary key at every selected terminal row.
--   - **Original Graph Selected Pads.** The actual binary terminal pad of each physical graph row after its published downgrade. This is the pad carried by the original verifier.
--   - **Full Positive Readout.** Relabeling the finite output alphabet preserves the centered accepted mass.
--   - **Original Ranked Trap Layout.** The literal job word with a given exact order, rank permutation, and trap colors. These fields are encoded at their original coin offsets.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolSelectedTerminalPadCoordinates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedTerminalPadCoordinates.lean), [Lem_QSampVerif_ProtocolOriginalGraphSelectedPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphSelectedPads.lean), [Lem_QSampVerif_ProtocolNativeFullPositiveReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeFullPositiveReadout.lean), [Lem_QSampVerif_ProtocolOriginalRankedTrapLayout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedTrapLayout.lean), [Lem_QSampVerif_ProtocolOriginalRankedCoherentTrapBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedCoherentTrapBank.lean), [Lem_QSampVerif_ProtocolOriginalRankedJobFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedJobFiber.lean), [Lem_QSampVerif_ProtocolOriginalMarkedModeProfile](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalMarkedModeProfile.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedTerminalPadCoordinates.lean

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

import Definitions.hex_9c.hex_64.Def_CVQC_Protocol_7e414d61f9
import Definitions.hex_91.hex_3f.Def_CVQC_StatePreparation_0332ab8b40
import Definitions.hex_aa.hex_1b.Def_CVQC_StatePreparation_e7f53342f9
import Definitions.hex_d5.hex_b0.Def_CVQC_StatePreparation_31eefb99ad
import Definitions.hex_4f.hex_d5.Def_CVQC_QuantumCircuits_d8448479f7
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_ba.hex_0f.Def_CVQC_Protocol_e311dedc00
import Definitions.hex_6d.hex_10.Def_CVQC_StatePreparation_c1b6b1027c
import Definitions.hex_98.hex_7f.Def_CVQC_FourState_71e8c8eced
import Definitions.hex_4f.hex_fe.Def_CVQC_GraphState_2b66f8c565
import Definitions.hex_67.hex_80.Def_CVQC_Protocol_a13f9c49e3
import Definitions.hex_70.hex_91.Def_CVQC_TargetCircuit_ad354713d8
import Definitions.hex_4c.hex_ac.Def_CVQC_Protocol_b36030d4de
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06
import Definitions.hex_6e.hex_91.Def_CVQC_GraphState_5ef79d6287
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_b2.hex_62.Def_CVQC_Protocol_951c089fea
import Definitions.hex_ce.hex_ab.Def_CVQC_GraphState_078557653b
import Definitions.hex_f4.hex_7a.Def_CVQC_GraphState_3bc4625d3f
import Definitions.hex_ba.hex_83.Def_CVQC_GraphState_c74891f816
import Definitions.hex_ee.hex_67.Def_CVQC_StatePreparation_8de21c988a
import Definitions.hex_33.hex_e7.Def_CVQC_Protocol_813e6ead02
import Definitions.hex_b4.hex_8a.Def_CVQC_Protocol_2404059541

import Definitions.hex_88.hex_82.Def_CVQC_Protocol_f8f61c87dc

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedTerminalPadCoordinates


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval MBQCPadWord HNTest.NativeMeasurement
open HNTest.RSPMBQCSharedReplay

/-- The disclosed slice of the original wire log is fixed by equality
of its binary key at every selected terminal row. -/
theorem PreparationSelectedTerminalKeysEq.of_pad_coordinates
    {v start : ℕ} (jobs : List PreparationTreeKind) (reveals : List PreparationRevealRow) (plans : List MBQCCopyPlan)
    (left right : List Str)
    (pads pads' : (Σ j : Fin plans.length, Fin plans[j].shape.rows) → ZMod 2 × ZMod 2) :
    let copies := mbqcVerifierCopies 0 0 start plans
    let total := (copies.map MBQCVerifierCopy.terminalRounds).sum
    left.length = total → right.length = total →
    (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset reveals i.val+j
      ∃ h : pos < plans.length, (jobs.getD i.val .zero).resourceRows v ≤ plans[pos].shape.rows ∧
        0 < plans[pos].shape.columns) →
    (∀ (j : Fin plans.length) (r : Fin plans[j].shape.rows), 0 < plans[j].shape.columns →
      let slot := mbqcTerminalKeyIndex copies j.val r.val
      left.getD slot [] = [decide ((pads ⟨j,r⟩).1 = 1),decide ((pads ⟨j,r⟩).2 = 1)] ∧
      right.getD slot [] = [decide ((pads' ⟨j,r⟩).1 = 1),decide ((pads' ⟨j,r⟩).2 = 1)]) →
    (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      ∀ (a : Fin plans.length) (r : Fin plans[a].shape.rows), a.val = preparationRevealCopyOffset reveals i.val+j →
        r.val < (jobs.getD i.val .zero).resourceRows v → pads ⟨a,r⟩ = pads' ⟨a,r⟩) →
    PreparationSelectedTerminalKeysEq v jobs reveals copies left right := by
  intro copies total hLeft hRight hGeometry hSerialize hPads ordinal hOrdinal selection hSelection first count
  let i : Fin jobs.length := ⟨ordinal,hOrdinal⟩
  let pos := preparationRevealCopyOffset reveals i.val+selection
  obtain ⟨hPos,hRows,hCol⟩ := hGeometry i selection hSelection
  let j : Fin plans.length := ⟨pos,hPos⟩
  let d : Fin (dimensions plans).length := ⟨j.val,by simpa only [dimensions,List.length_map] using j.isLt⟩
  have hShape : (dimensions plans)[d] = (plans[j].shape.rows,plans[j].shape.columns) := by
    change (plans.map MBQCCopyPlan.dimensions)[j.val] = _
    rw [List.getElem_map]
    rfl
  have hWidth : 0 < (dimensions plans)[d].2 := by rw [hShape]; exact hCol
  have hSlot (a : ℕ) : mbqcTerminalKeyIndex copies j.val a = first+a := by
    simp only [first,mbqcTerminalKeyIndex,Nat.add_zero,j,pos,i]
  have hLast (a : ℕ) (ha : a < count) : first+a < total := by
    let r : Fin (dimensions plans)[d].1 := ⟨a,by rw [hShape]; exact ha.trans_le hRows⟩
    have he := terminalReplayKeyIndex_lt plans start d hWidth r
    change mbqcTerminalKeyIndex copies j.val a < total at he
    rwa [hSlot] at he
  apply List.ext_getElem
  · simp only [List.length_take,List.length_drop,hLeft,hRight]
  · intro a ha ha'
    have hRow : a < count := by
      exact (show a < min count (left.length-first) by simpa only [List.length_take,List.length_drop] using ha).trans_le (min_le_left ..)
    have hFitL : first+a < left.length := hLeft ▸ hLast a hRow
    have hFitR : first+a < right.length := hRight ▸ hLast a hRow
    let r : Fin plans[j].shape.rows := ⟨a,hRow.trans_le hRows⟩
    have hRecord := hSerialize j r hCol
    have hEqual := hPads i selection hSelection j r rfl hRow
    have hAt := hRecord.1.trans ((congrArg (fun key : ZMod 2 × ZMod 2 =>
      [decide (key.1 = 1),decide (key.2 = 1)]) hEqual).trans hRecord.2.symm)
    change left.getD (mbqcTerminalKeyIndex copies j.val a) [] = right.getD (mbqcTerminalKeyIndex copies j.val a) [] at hAt
    rw [hSlot,List.getD_eq_getElem _ _ hFitL,List.getD_eq_getElem _ _ hFitR] at hAt
    simpa only [List.getElem_take,List.getElem_drop] using hAt

private theorem cvqcPrivate12_selectedTerminalPadCoordinates_fit (v depth bits start : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) (keys : List Str)
    (hLen : jobs.length = tapes.length) :
    let plans := preparationRosterPlans v depth bits π jobs tapes
    let copies := mbqcVerifierCopies 0 0 start plans
    let reveals := preparationRosterRevealRows v depth bits π jobs tapes
    (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length →
    ∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset reveals i.val+j
      ∃ h : pos < plans.length, (jobs.getD i.val .zero).resourceRows v ≤ plans[pos].shape.rows ∧
        0 < plans[pos].shape.columns := by
  intro plans copies reveals hKeys i j hJ pos
  have hSpan : 0+mbqcPlanVertices plans ≤ mbqcPlanVertices plans := by rw [Nat.zero_add]
  obtain ⟨hPos,hShape,_,_⟩ := preparationRosterSelected_fits v depth bits 0 (mbqcPlanVertices plans) start
    π jobs tapes keys hLen hSpan hKeys i j hJ
  change pos < copies.length at hPos
  have hp : pos < plans.length := by simpa only [copies,mbqcVerifierCopies_length] using hPos
  let a : Fin plans.length := ⟨pos,hp⟩
  let copy : Fin copies.length := ⟨pos,hPos⟩
  have hCopy := mbqcVerifierCopies_at_zero start plans copy
  have hRows : (copies[pos]'hPos).layout.rows = plans[a].shape.rows :=
    congrArg (fun p : MBQCVerifierCopy => p.layout.rows) hCopy
  have hColumns : (copies[pos]'hPos).layout.columns = plans[a].shape.columns :=
    congrArg (fun p : MBQCVerifierCopy => p.layout.columns) hCopy
  have hShapeRows : (copies[pos]'hPos).layout.rows = (jobs[i].dimensions v).1 := congrArg Prod.fst hShape
  have hShapeColumns : (copies[pos]'hPos).layout.columns = (jobs[i].dimensions v).2 := congrArg Prod.snd hShape
  have hCols : 0 < plans[a].shape.columns := by
    rw [← hColumns,hShapeColumns]
    simp [PreparationTreeKind.dimensions]
  refine ⟨hp,?_,hCols⟩
  change (jobs.getD i.val .zero).resourceRows v ≤ plans[a].shape.rows
  rw [List.getD_eq_getElem _ _ i.isLt,← hRows,hShapeRows]
  exact (jobs[i]).resourceRows_le v

attribute [local irreducible] protocolScale

/-- Each genuinely selected original resource has the matching graph
copy and the exact number of last-column rows addressed by its job. -/
theorem protocolSelectedTerminalPadCoordinates_fit (lam : ℕ) (C : TargetCircuit)
    (boundary start : ℕ) (tape : Str) (keys : List Str) :
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let copies := mbqcVerifierCopies 0 0 start plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary tape
    (copies.map MBQCVerifierCopy.terminalRounds).sum ≤ keys.length →
    ∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      let pos := preparationRevealCopyOffset reveals i.val+j
      ∃ h : pos < plans.length, (jobs.getD i.val .zero).resourceRows v ≤ plans[pos].shape.rows ∧
        0 < plans[pos].shape.columns := by
  intro μ v plans copies jobs reveals
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let bits := protocolCoinPrecision μ
  let π := protocolPrivatePermutation lam C boundary tape
  let tapes := protocolPreparationRunTapes lam C boundary tape
  exact cvqcPrivate12_selectedTerminalPadCoordinates_fit v depth bits start π jobs tapes keys
    (protocolPreparationRunTapes_length lam C boundary tape).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphSelectedPads


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open RSPMBQCSharedReplay MBQCPadWord

noncomputable section

attribute [local irreducible] protocolScale protocolRosterPlansFromTape

private abbrev cvqcPrivate13_Rows (plans : List MBQCCopyPlan) := Σ j : Fin plans.length, Fin plans[j].shape.rows

/-- The actual binary terminal pad of each physical graph row after its
published downgrade. This is the pad carried by the original verifier. -/
def originalGraphBinaryPads (plans : List MBQCCopyPlan) (keys : List Key) (mask : Str)
    (front : ClassicalVerifier) (x : Str) (tail : Transcript) (row : cvqcPrivate13_Rows plans) : ZMod 2 × ZMod 2 :=
  let key := mbqcOriginalTerminalReplayKey plans keys mask front x tail row
  (key.1,downgradePhase key.1 key.2)

/-- Two realizations of the original graph may vary on all graph coins,
source attempts, and nonselected terminal pads. Their selected literal
records agree if their binary pad coordinates agree on selected rows. -/
theorem protocolOriginalGraph_selectedTerminalKeys_of_binaryPads (S : QFHEScheme) (front V : ClassicalVerifier)
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (leftTape rightTape : Str) (p : RSPPublicSetup)
    (beforeL beforeR tailL tailR : Transcript) (logL logR : RSPAttemptLog) (hCap : V.msgBound = front.msgBound) :
    let x := commonInput lam C
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let start := 2*N+1
    let bits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let m := mbqcPlanVertices plans
    let keys (tape : Str) (log : RSPAttemptLog) := rspMBQCKeyList log m (mbqcKeyTape tape bits m)
    let padsL := originalGraphBinaryPads plans (keys leftTape logL) (mbqcMaskTape leftTape bits m) front x tailL
    let padsR := originalGraphBinaryPads plans (keys rightTape logR) (mbqcMaskTape rightTape bits m) front x tailR
    let recordedL := protocolCCZRecordedKeys S V lam C boundary leftTape (beforeL++tailL) p
    let recordedR := protocolCCZRecordedKeys S V lam C boundary rightTape (beforeR++tailR) p
    leftTape.drop boundary = rightTape.drop boundary →
    beforeL.length = start → beforeR.length = start →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) leftTape (beforeL.map fun row => row.2.take (V.msgBound x)) = logL →
    rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) rightTape (beforeR.map fun row => row.2.take (V.msgBound x)) = logR →
    (∀ (i : Fin jobs.length) j, j ∈ (reveals.getD i.val ([],[])).2 →
      ∀ (a : Fin plans.length) (r : Fin plans[a].shape.rows), a.val = preparationRevealCopyOffset reveals i.val+j →
        r.val < (jobs.getD i.val .zero).resourceRows v → padsL ⟨a,r⟩ = padsR ⟨a,r⟩) →
    PreparationSelectedTerminalKeysEq v jobs reveals (mbqcVerifierCopies 0 0 start plans) recordedL recordedR := by
  intro x plans v jobs reveals N start bits m keys padsL padsR recordedL recordedR hTape
    hStartL hStartR hLogL hLogR hPads
  have hPlanR : protocolRosterPlansFromTape lam C boundary rightTape = plans :=
    (protocolRosterPlansFromTape_eq_of_drop lam C boundary boundary leftTape rightTape le_rfl hTape).symm
  let copies := mbqcVerifierCopies 0 0 start plans
  have hL : recordedL.length = (copies.map MBQCVerifierCopy.terminalRounds).sum :=
    protocolCCZRecordedKeys_length S V lam C boundary leftTape (beforeL++tailL) p
  have hR := protocolCCZRecordedKeys_length S V lam C boundary rightTape (beforeR++tailR) p
  change recordedR.length = ((mbqcVerifierCopies 0 0 start
    (protocolRosterPlansFromTape lam C boundary rightTape)).map MBQCVerifierCopy.terminalRounds).sum at hR
  rw [hPlanR] at hR
  have hSerializeL (j : Fin plans.length) (r : Fin plans[j].shape.rows) (hCol : 0 < plans[j].shape.columns) :
      recordedL.getD (mbqcTerminalKeyIndex copies j.val r.val) [] =
        [decide ((padsL ⟨j,r⟩).1 = 1),decide ((padsL ⟨j,r⟩).2 = 1)] :=
    protocolCCZRecordedKeys_originalGraphRow S front V lam C boundary leftTape p beforeL tailL logL hCap hStartL hLogL j r hCol
  have hSerializeR :
      ∀ (j : Fin plans.length) (r : Fin plans[j].shape.rows), 0 < plans[j].shape.columns →
        recordedR.getD (mbqcTerminalKeyIndex copies j.val r.val) [] =
          [decide ((padsR ⟨j,r⟩).1 = 1),decide ((padsR ⟨j,r⟩).2 = 1)] := by
    let property (q : List MBQCCopyPlan) :=
      ∀ (j : Fin q.length) (r : Fin q[j].shape.rows), 0 < q[j].shape.columns →
        let m := mbqcPlanVertices q
        let pads := originalGraphBinaryPads q (rspMBQCKeyList logR m (mbqcKeyTape rightTape bits m))
          (mbqcMaskTape rightTape bits m) front x tailR
        recordedR.getD (mbqcTerminalKeyIndex (mbqcVerifierCopies 0 0 start q) j.val r.val) [] =
          [decide ((pads ⟨j,r⟩).1 = 1),decide ((pads ⟨j,r⟩).2 = 1)]
    have hOriginal : property (protocolRosterPlansFromTape lam C boundary rightTape) :=
      protocolCCZRecordedKeys_originalGraphRow S front V lam C boundary rightTape p beforeR tailR logR hCap hStartR hLogR
    exact Eq.mp (congrArg property hPlanR) hOriginal
  exact PreparationSelectedTerminalKeysEq.of_pad_coordinates (start := start) jobs reveals plans recordedL recordedR padsL padsR
    hL hR (protocolSelectedTerminalPadCoordinates_fit lam C boundary start leftTape recordedL hL.ge)
    (fun j r h => ⟨hSerializeL j r h,hSerializeR j r h⟩) hPads

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeFullPositiveReadout


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode CCZInjection Distillation NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Relabeling the finite output alphabet preserves the centered accepted mass. -/
theorem centerAccepted_comp_equiv {O W : Type*} [Fintype O] [Fintype W]
    (e : O ≃ W) (target output : W → ℂ) :
    acceptedL1 (centerAccepted (target ∘ e) (output ∘ e)) = acceptedL1 (centerAccepted target output) := by
  have hSum : (∑ i : O, (output ∘ e) i) = ∑ i : W, output i := e.sum_comp output
  unfold acceptedL1 centerAccepted
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  rw [hSum]
  exact e.sum_comp fun i => ‖output i-(∑ j, output j)*target i‖

/-- The original accepted positive output retains both exceptional
contributions before the target readout. The actual checked-bit budget
includes the preparation prefix and the checked target suffix. -/
theorem targetNativeFullPositiveReadout_centered {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (P : Prover) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (next : I → TargetPhysicalSecrets v lam C → Transcript → Str)
    (output : I → TargetPhysicalSecrets v lam C → Transcript → Option Str)
    (start count : ℕ) (past : I → TargetPhysicalSecrets v lam C → Transcript)
    (resource prep early : I → TargetPhysicalSecrets v lam C → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hResource : ∀ i k, (resource i k).PosSemidef)
    (hPrepPositive : ∀ i k, (prep i k).PosSemidef) (hEarlyPositive : ∀ i k, (early i k).PosSemidef)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass) :
    let secret := (Fintype.card (TargetPhysicalSecrets v lam C) : ℝ)⁻¹
    let decay := (2/3 : ℝ)^(3^v)
    let prepBudget := (2*J*Real.exp (-h/16))*mass
    let earlyBudget := (checks : ℝ)*decay*mass
    (∑ i, weight i * ∑ k, secret*(prep i k).trace.re) ≤ prepBudget →
    (∑ i, weight i * ∑ k, secret*(early i k).trace.re) ≤ earlyBudget →
    let target (z : Qubits C.outW.length) := compiledTargetLaw lam C (some (List.ofFn z))
    let clean (i : I) (z : Qubits C.outW.length) := ∑ k, secret *
      (nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k) (List.ofFn z)).re
    (∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ clean i z = q*target z + high z) ∧ (∑ z, high z) ≤ decay*budget i) →
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := ∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) *
      nativeAcceptedOutput P (next i k) (output i k) start count (past i k)
        (resource i k + prep i k + early i k) (List.ofFn (route z))
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro secret decay prepBudget earlyBudget hPrepare hEarly target clean hClean compiled route Y
  let bad (i : I) (k : TargetPhysicalSecrets v lam C) := prep i k + early i k
  have hBad (i : I) (k : TargetPhysicalSecrets v lam C) : (bad i k).PosSemidef :=
    (hPrepPositive i k).add (hEarlyPositive i k)
  have hBadTrace : (∑ i, weight i * ∑ k, secret * (bad i k).trace.re) ≤ prepBudget+earlyBudget := by
    simpa only [bad,Matrix.trace_add,Complex.add_re,mul_add,Finset.sum_add_distrib] using add_le_add hPrepare hEarly
  have hCentered := (targetNativeGroupedPositiveOutput_decompose P weight hWeight next output start count past
    resource bad hResource hBad budget (prepBudget+earlyBudget) mass hBudget hBadTrace (by
      intro i
      obtain ⟨q,hq,high,hHigh,hBound⟩ := hClean i
      refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hBound⟩
      exact (targetPhysicalSecrets_uniform_sum (fun k =>
        (nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k) (List.ofFn z)).re)).symm.trans
        (hHigh z).2)).2
  let out (z : Qubits C.outW.length) := ∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) *
    nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k + bad i k) (List.ofFn z)
  have hY : Y = out ∘ route := by
    funext z
    simp only [Y,out,Function.comp_apply,bad,add_assoc]
  have hLaw (z : Qubits compiled.outW.length) : compiled.outputDist z = target (route z) := by
    let e : Qubits C.outW.length ≃ Qubits compiled.outW.length :=
      Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    exact (congrArg compiled.outputDist (e.apply_symm_apply z).symm).trans
      (compiledTarget_outputDist_atWord lam C (e.symm z))
  have hTarget : (fun z => (compiled.outputDist z : ℂ)) = (fun z => (target z : ℂ)) ∘ route :=
    funext fun z => congrArg Complex.ofReal (hLaw z)
  rw [hY,hTarget,centerAccepted_comp_equiv]
  have hRest : earlyBudget+decay*mass ≤ (M : ℝ)*decay*mass := by
    have hNat : (checks : ℝ)+1 ≤ M := by exact_mod_cast hChecks
    have hDecay : 0 ≤ decay := by unfold decay; positivity
    simpa only [earlyBudget,add_mul,one_mul] using
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNat hDecay) hMass
  calc
    _ ≤ 2*(prepBudget+earlyBudget+decay*mass) := hCentered
    _ ≤ 2*(prepBudget+(M : ℝ)*decay*mass) := by
      rw [add_assoc]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hRest) (by norm_num)
    _ = _ := by unfold prepBudget nativeFactorizableError decay; ring

/-- The exceptional preparation and earlier authentication outputs can
be bounded on their own original histories. Only the surviving clean
resources need the target's full independent secret average. -/
theorem targetNativePositiveReadout_withExceptions {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (P : Prover) (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (next : I → TargetPhysicalSecrets v lam C → Transcript → Str)
    (output : I → TargetPhysicalSecrets v lam C → Transcript → Option Str)
    (start count : ℕ) (past : I → TargetPhysicalSecrets v lam C → Transcript)
    (resource : I → TargetPhysicalSecrets v lam C → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hResource : ∀ i k, (resource i k).PosSemidef)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z) :
    let secret := (Fintype.card (TargetPhysicalSecrets v lam C) : ℝ)⁻¹
    let decay := (2/3 : ℝ)^(3^v)
    let target (z : Qubits C.outW.length) := compiledTargetLaw lam C (some (List.ofFn z))
    let accepted (i : I) (k : TargetPhysicalSecrets v lam C) (z : Qubits C.outW.length) :=
      nativeAcceptedOutput P (next i k) (output i k) start count (past i k) (resource i k) (List.ofFn z)
    (∑ z, prep z) ≤ (2*J*Real.exp (-h/16))*mass →
    (∑ z, early z) ≤ (checks : ℝ)*decay*mass →
    (∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ (∑ k, secret*(accepted i k z).re) = q*target z + high z) ∧
      (∑ z, high z) ≤ decay*budget i) →
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) *
      accepted i k (route z)) + (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro secret decay target accepted hPrep hEarly hClean compiled route Y
  let clean (z : Qubits C.outW.length) := ∑ i, (weight i : ℂ) * ∑ k, (secret : ℂ) * accepted i k z
  let bad (_ : I) (_ : TargetPhysicalSecrets v lam C) : Matrix (Qubits P.n) (Qubits P.n) ℂ := 0
  obtain ⟨⟨q,hq,zeroPart,high,hPart,hZero,hHigh⟩,_⟩ :=
    targetNativeGroupedPositiveOutput_decompose P weight hWeight next output start count past resource bad
      hResource (fun _ _ => Matrix.PosSemidef.zero) budget 0 mass hBudget
      (by simp [bad]) (by
        intro i
        obtain ⟨g,hg,tail,hLaw,hMassTail⟩ := hClean i
        refine ⟨g,hg,tail,fun z => ⟨(hLaw z).1,?_⟩,hMassTail⟩
        exact (targetPhysicalSecrets_uniform_sum (fun k => (accepted i k z).re)).symm.trans (hLaw z).2)
  have hCleanLaw (z : Qubits C.outW.length) :
      clean z = ((q*target z + zeroPart z + high z : ℝ) : ℂ) := by
    simpa only [clean,accepted,bad,add_zero] using (hPart z).2.2
  let auth (z : Qubits C.outW.length) := zeroPart z + high z + early z
  have hAuthPos (z : Qubits C.outW.length) : 0 ≤ auth z :=
    add_nonneg (add_nonneg (hPart z).1 (hPart z).2.1) (hEarlyPos z)
  have hAuth : (∑ z, auth z) ≤ ((M : ℝ)*decay)*mass := by
    have hChecksR : (checks : ℝ)+1 ≤ M := by exact_mod_cast hChecks
    have hDecay : 0 ≤ decay := by unfold decay; positivity
    calc
      _ = (∑ z, zeroPart z)+(∑ z, high z)+(∑ z, early z) := by simp only [auth,Finset.sum_add_distrib]
      _ ≤ 0+decay*mass+(checks : ℝ)*decay*mass := add_le_add (add_le_add hZero hHigh) hEarly
      _ = ((checks : ℝ)+1)*decay*mass := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChecksR hDecay) hMass
  have hLaw (z : Qubits compiled.outW.length) : compiled.outputDist z = target (route z) := by
    let e : Qubits C.outW.length ≃ Qubits compiled.outW.length :=
      Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    exact (congrArg compiled.outputDist (e.apply_symm_apply z).symm).trans
      (compiledTarget_outputDist_atWord lam C (e.symm z))
  have hY : Y = (fun z => ((q*target z + prep z + auth z : ℝ) : ℂ)) ∘ route := by
    funext z
    change clean (route z)+(prep (route z) : ℂ)+(early (route z) : ℂ) = _
    rw [hCleanLaw]
    simp only [Function.comp_apply,auth,Complex.ofReal_add]
    ring
  rw [hY,show (fun z => (compiled.outputDist z : ℂ)) = (fun z => (target z : ℂ)) ∘ route from
    funext (fun z => congrArg Complex.ofReal (hLaw z)),centerAccepted_comp_equiv]
  exact factorizableNative_positive_bound J M (3^v) h mass q target (fun z => q*target z) prep auth
    (fun z => compiledTargetLaw_nonneg lam C (some (List.ofFn z))) (targetNativeCompiledReadout_sum lam C)
    (fun _ => rfl) hPrepPos hAuthPos hPrep hAuth

/-- A nonempty accepted output reserves at least one checked target bit
beyond all original preparation clock slots. -/
theorem protocolNativeCheckedBitCap_coversPreparation (lam : ℕ) (C : TargetCircuit)
    (hOut : 0 < C.outW.length) :
    protocolThroughCCZRounds lam C * protocolFourReportSlots lam C+1 ≤ protocolNativeCheckedBitCap lam C := by
  have hRead : 1 ≤ (targetReadRounds lam C).length := by
    rw [targetReadRounds_length_eq,targetTerminalWires_length]
    omega
  have hWidth : 1 ≤ protocolFourReportSlots lam C := by
    have hPos : 0 < protocolFourReportSlots lam C := by unfold protocolFourReportSlots; positivity
    omega
  rw [protocolNativeCheckedBitCap,protocolThroughTargetRounds,Nat.add_mul]
  exact Nat.add_le_add_left (Nat.mul_le_mul hRead hWidth) _

/-- With no output wires the compiled law consists of a single word,
so centering annihilates every signed accepted output. -/
theorem nativeCompiledCentered_zeroWidth (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.length = 0)
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) = 0 := by
  let compiled := compiledTargetCircuit lam C
  have hWidth : compiled.outW.length = 0 := (List.length_map ..).trans hOut
  have hEmpty (i : Fin compiled.outW.length) : False := by have := i.isLt; omega
  let z : Qubits compiled.outW.length := fun i => (hEmpty i).elim
  have hEqual (s : Qubits compiled.outW.length) : s = z := funext fun i => (hEmpty i).elim
  have hSum {R : Type} [AddCommMonoid R] (f : Qubits compiled.outW.length → R) : (∑ s, f s) = f z :=
    Finset.sum_eq_single z (fun s _ hs => (hs (hEqual s)).elim) (fun hz => (hz (Finset.mem_univ z)).elim)
  have hLaw : compiled.outputDist z = 1 := (hSum compiled.outputDist).symm.trans compiled.sum_outputDist
  unfold acceptedL1 centerAccepted
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  change (∑ s : Qubits compiled.outW.length, ‖Y s-(∑ y, Y y)*(compiled.outputDist s : ℂ)‖) = 0
  rw [hSum (fun s => ‖Y s-(∑ y, Y y)*(compiled.outputDist s : ℂ)‖),hSum Y,hLaw]
  simp

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedTrapLayout


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

/-- The literal job word with a given exact order, rank permutation, and
trap colors. These fields are encoded at their original coin offsets. -/
def originalRankedPreparationRun (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) : PreparationRunTape k ell bits :=
  let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
  preparationRunTapeFromWord k ell bits (List.ofFn (slot.encode bits ((fun _ => order),colors) rank))

/-- The original rank/color job inside its unchanged physical roster. -/
def originalRankedPreparationPlans (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool) (rank : Equiv.Perm (Fin (k.copies ell)))
    (colors : Fin (k.copies ell) → Bool) : List MBQCCopyPlan :=
  before ++ preparationRunPlans v π (originalRankedPreparationRun k ell bits order rank colors) ++ after

/-- One original tape slot occupies exactly its literal block in the
full decoded preparation roster. -/
theorem preparationRosterPlans_oneRun (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (jobsBefore jobsAfter : List PreparationTreeKind) (tapesBefore tapesAfter : List Str)
    (hBefore : jobsBefore.length = tapesBefore.length) (order : Bool) (rank : Equiv.Perm (Fin (k.copies ell)))
    (colors : Fin (k.copies ell) → Bool) :
    let slot : PreparationCoinSlot := ⟨1,k.copies ell,k.copies ell⟩
    preparationRosterPlans v ell bits π (jobsBefore++k::jobsAfter)
      (tapesBefore++List.ofFn (slot.encode bits ((fun _ => order),colors) rank)::tapesAfter) =
    originalRankedPreparationPlans k v ell bits π
      (preparationRosterPlans v ell bits π jobsBefore tapesBefore) (preparationRosterPlans v ell bits π jobsAfter tapesAfter)
      order rank colors := by
  intro slot
  unfold preparationRosterPlans originalRankedPreparationPlans originalRankedPreparationRun
  rw [List.zip_append hBefore,List.flatMap_append,List.zip_cons_cons,List.flatMap_cons,List.append_assoc]

private theorem cvqcPrivate15_originalRankedPreparationPlans_length (k : PreparationTreeKind) (v ell bits : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) :
    (originalRankedPreparationPlans k v ell bits π before after order rank colors).length = before.length+k.copies ell+after.length := by
  unfold originalRankedPreparationPlans preparationRunPlans mbqcPrivateCopyPlans
  simp only [List.length_append,List.length_ofFn]

/-- The exact physical index of one copy within a ranked original job. -/
def originalRankedPreparationCopy (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool) (rank : Equiv.Perm (Fin (k.copies ell)))
    (colors : Fin (k.copies ell) → Bool) :
    Fin (k.copies ell) ↪ Fin (originalRankedPreparationPlans k v ell bits π before after order rank colors).length where
  toFun i := ⟨before.length+i.val,by
    rw [cvqcPrivate15_originalRankedPreparationPlans_length]
    have := i.isLt
    omega⟩
  inj' := fun i j h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

/-- The public geometry and physical copy indices are fixed across the
original ranked and colored alternatives at the same job slot. -/
theorem originalRankedPreparationPlans_geometry (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool) (r s : Equiv.Perm (Fin (k.copies ell)))
    (a b : Fin (k.copies ell) → Bool) :
    (originalRankedPreparationPlans k v ell bits π before after order r a).map MBQCCopyPlan.dimensions =
      (originalRankedPreparationPlans k v ell bits π before after order s b).map MBQCCopyPlan.dimensions := by
  simp only [originalRankedPreparationPlans,List.map_append,preparationRunPlans_geometry]

private theorem cvqcPrivate15_originalRankedPreparationPlans_at (k : PreparationTreeKind) (v ell bits : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) (i : Fin (k.copies ell)) :
    let run := originalRankedPreparationRun k ell bits order rank colors
    let real := fixedGateSlotCopyPlan (k.preparationSlots v π run.order) none
    let plans := originalRankedPreparationPlans k v ell bits π before after order rank colors
    let address := originalRankedPreparationCopy k v ell bits π before after order rank colors
    plans[address i] = mbqcPrivateCopyPlan real.shape.rows real.shape.columns real.angles (run.trapMask.val i) (run.colors i) := by
  intro run real plans address
  have hLen : (preparationRunPlans v π run).length = k.copies ell := List.length_ofFn
  have hI : before.length+i.val < (before++preparationRunPlans v π run++after).length := (address i).isLt
  change (before++preparationRunPlans v π run++after)[before.length+i.val]'hI = _
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem hI,List.append_assoc,List.getElem?_append_right (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getElem?_append_left (hLen.symm ▸ i.isLt),List.getElem?_eq_getElem (hLen.symm ▸ i.isLt)]
  unfold preparationRunPlans mbqcPrivateCopyPlans
  rw [List.getElem_ofFn]

/-- The trap color of a literal ranked job is read at its original
exact private bit. -/
theorem originalRankedPreparationRun_colors (k : PreparationTreeKind) (ell bits : ℕ) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) :
    (originalRankedPreparationRun k ell bits order rank colors).colors = colors := by
  have h := preparationRunTapeFromWord_decoded k ell bits
    ((⟨1,k.copies ell,k.copies ell⟩ : PreparationCoinSlot).encode bits ((fun _ => order),colors) rank)
  dsimp only at h
  rw [PreparationCoinSlot.decode_encode] at h
  exact h.2.1

/-- A sampled trap has exactly its original private color and graph
choice at the fixed physical copy location. -/
theorem originalRankedPreparationPlans_trap (k : PreparationTreeKind) (v ell bits : ℕ)
    (π : Equiv.Perm (Fin (3*7^v))) (before after : List MBQCCopyPlan) (order : Bool)
    (rank : Equiv.Perm (Fin (k.copies ell))) (colors : Fin (k.copies ell) → Bool) (i : Fin (k.copies ell)) :
    let run := originalRankedPreparationRun k ell bits order rank colors
    let plans := originalRankedPreparationPlans k v ell bits π before after order rank colors
    let address := originalRankedPreparationCopy k v ell bits π before after order rank colors
    i ∈ originalRunSelectionFinset run.trapMask →
    plans[address i].shape.trapColor = some (colors i) ∧ plans[address i].choice = .trap (colors i) := by
  intro run plans address hTrap
  have hColor : run.colors = colors := originalRankedPreparationRun_colors k ell bits order rank colors
  have hBit : run.trapMask.val i = true := (Finset.mem_filter.mp hTrap).2
  have hAt := cvqcPrivate15_originalRankedPreparationPlans_at k v ell bits π before after order rank colors i
  change _ = _ at hAt
  rw [hAt,hBit,hColor]
  exact ⟨rfl,rfl⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedCoherentTrapBank


set_option autoImplicit false
set_option maxHeartbeats 5100000
set_option maxRecDepth 14000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate16_Tape (width : ℕ → ℕ) := ∀ j, NativeMeasuredWord (width j) × NativeMeasuredWord (width j)
private abbrev cvqcPrivate16_Site (plans : List MBQCCopyPlan) (i : Fin plans.length) :=
  Fin plans[i].shape.rows × Fin (plans[i].shape.columns-1)

/-- The detectable original Pauli support in a physical job, excluding
copies touched by actual marked source slots. -/
def originalRankedPreparationDetectedSupport {K m : ℕ} (plans : List MBQCCopyPlan)
    (address : Fin m ↪ Fin plans.length) (marks : Finset (Fin K)) (q : cvqcPrivate16_Tape (mbqcOriginalRosterGraphWidth plans)) : Finset (Fin m) :=
  Finset.univ.filter fun i => address i ∉ mbqcTouchedCopies plans marks ∧
    ∃ a : cvqcPrivate16_Site plans (address i), mbqcOriginalRosterSiteFlip plans q (address i) a = true

/-- The local job support counts the same detectable copies as the
original selected-leaf threshold on the full physical roster. -/
theorem originalRankedPreparationDetectedSupport_card {K m : ℕ} (plans : List MBQCCopyPlan)
    (address : Fin m ↪ Fin plans.length) (marks : Finset (Fin K)) (q : cvqcPrivate16_Tape (mbqcOriginalRosterGraphWidth plans)) :
    (originalRankedPreparationDetectedSupport plans address marks q).card =
      (mbqcOriginalRosterDetectableSupport plans (Finset.univ.map address) (mbqcTouchedCopies plans marks) q).card := by
  rw [← Finset.card_map address]
  apply congrArg Finset.card
  ext j
  simp only [originalRankedPreparationDetectedSupport,mbqcOriginalRosterDetectableSupport,Finset.mem_filter,
    Finset.mem_map,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨⟨i,rfl⟩,hi⟩
  · rintro ⟨⟨i,rfl⟩,hi⟩
    exact ⟨i,hi,rfl⟩

/-- For a literal encoded job in the original roster, the coherent
accepted mass contracts under its own independent ranks and trap colors.
The public chronological Pauli word, raw prover replies, source marks,
and nonnegative reference multiplier are held fixed through that average. -/
theorem originalRankedPreparationCoherentTrapBank_le {n K : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (k : PreparationTreeKind) (v ell bits : ℕ) (π : Equiv.Perm (Fin (3*7^v)))
    (before after : List MBQCCopyPlan) (order : Bool)
    (referenceRank : Equiv.Perm (Fin (k.copies ell))) (referenceColors : Fin (k.copies ell) → Bool)
    (marks : Finset (Fin K)) (cap : ℕ) (step : ℕ → RoundStep n) (raw : ∀ j, Qubits (step j).outW.length)
    (η : S → ℂ) (hη : bornWeight η = 1) (reference : ℝ) (hReference : 0 ≤ reference) :
    let m := k.copies ell
    let plans := originalRankedPreparationPlans k v ell bits π before after order
    let address := originalRankedPreparationCopy k v ell bits π before after order
    let base := plans referenceRank referenceColors
    let index := address referenceRank referenceColors
    let geom (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      originalRankedPreparationPlans_geometry k v ell bits π before after order referenceRank r referenceColors c
    ∀ (q : cvqcPrivate16_Tape (mbqcOriginalRosterGraphWidth base)),
    let word r c : cvqcPrivate16_Tape (mbqcOriginalRosterGraphWidth (plans r c)) :=
      mbqcOriginalRosterGeometryPauli (geom r c) q
    let mode r c (i : Fin (plans r c).length) := (plans r c)[i].choice.mode
    let D r c := mbqcOriginalRosterCuts (plans r c) S cap (mode r c) step
    let support := originalRankedPreparationDetectedSupport base index marks q
    ∀ (w : ∀ r c, MBQCOriginalRosterCoherentSide n (plans r c) S 0)
      (angle : ∀ r c j, (D r c j).Angle)
      (chain : ∀ r c, MBQCOriginalCopyChoices (fun _ => Bool) 0 (mbqcPlanEdgeRounds (plans r c))),
    (∀ r c, (w r c).clear = mbqcOriginalRosterClearProduct (mbqcOriginalGraphModeInput (plans r c)) η) →
    (∀ r c i, i ∉ mbqcTouchedCopies (plans r c) marks → (w r c).charge i = 0) →
    let mass (r : Equiv.Perm (Fin m)) (c : Fin m → Bool) :=
      let p := plans r c
      let width j := (D r c j).width
      let accept j := (D r c j).accept
      let e := mbqcPlanEdgeRounds p
      let labels := mbqcOriginalRosterPublicPauliLift (S := S) p cap (mode r c) step (word r c)
      let tape := MBQCOriginalCopyChoices.padTape labels 0 e
      let advance := mbqcOriginalRosterCoherentAdvance p cap (mode r c) step raw (angle r c)
      reference * ∑ d : NativeFramedOutcomes width accept 0 e,
        bornWeight (nativeOriginalCoherentSidePath width accept advance 0 e tape d (chain r c) (w r c)).clear
    (m.factorial : ℝ)⁻¹ * (∑ r : Equiv.Perm (Fin m), ((2 : ℝ)^m)⁻¹ * ∑ c : Fin m → Bool, mass r c) ≤
      reference * (3/4 : ℝ)^support.card := by
  intro m plans address base index geom q word mode D support w angle chain hClear hCharge mass
  let passes (i : Fin m) := nativePreparationPauliPass (mbqcTouchedCopies base marks)
    (fun j => base[j].shape.rows) (fun j => base[j].shape.columns) (mbqcOriginalRosterSiteFlip base q) (index i)
  have hReject (i : Fin m) (hi : i ∈ support) : ∃ color, passes i color = false := by
    obtain ⟨hs,v,hFlip⟩ := (Finset.mem_filter.mp hi).2
    let color := TrapCopy.brickColor v
    have hNo : ¬ TrapCopy.acceptsTrapColor Finset.univ TrapCopy.brickColor (mbqcOriginalRosterSiteFlip base q (index i)) color := by
      intro h
      exact Bool.noConfusion (hFlip.symm.trans (h v (Finset.mem_univ v) rfl))
    exact ⟨color,by simp [passes,nativePreparationPauliPass,hs,hNo]⟩
  apply originalPreparationRun_rankColorTrapBound k ell bits order support passes hReject reference hReference mass
  intro rank colors
  let p := plans rank colors
  let E := address rank colors
  let bank := (Finset.univ : Finset (Fin m)).map E
  let run := originalRankedPreparationRun k ell bits order rank colors
  let traps := originalRunSelectionFinset run.trapMask
  let real := (Finset.univ \ traps).map E
  let color (j : Fin p.length) := Function.extend E colors (fun _ => false) j
  have hColors : run.colors = colors := originalRankedPreparationRun_colors k ell bits order rank colors
  have hColor (i : Fin m) : color (E i) = colors i := E.injective.extend_apply colors _ i
  have hTrapIndex (j : Fin p.length) (hj : j ∈ bank \ real) : ∃ i ∈ traps, E i = j := by
    obtain ⟨hBank,hReal⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hBank
    refine ⟨i,?_,rfl⟩
    by_contra hi
    exact hReal (Finset.mem_map.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,hi⟩,rfl⟩)
  have hTrapMode (j : Fin p.length) (hj : j ∈ bank \ real) (_ : j ∉ mbqcTouchedCopies p marks) :
      mode rank colors j = (MBQCCopyChoice.trap (color j)).mode := by
    obtain ⟨i,hi,rfl⟩ := hTrapIndex j hj
    have hTrap := (originalRankedPreparationPlans_trap k v ell bits π before after order rank colors i hi).2
    change p[E i].choice = _ at hTrap
    change p[E i].choice.mode = _
    rw [hTrap,hColor]
  have hTrapInput (j : Fin p.length) (hj : j ∈ bank \ real) (_ : j ∉ mbqcTouchedCopies p marks) :
      mbqcOriginalGraphModeInput p j = fun u => mbqcOriginalTrapLiveProduct p[j].shape.rows p[j].shape.columns
        (mbqcOriginalCopyProgress p 0 j) (color j) 1 (u,()) := by
    obtain ⟨i,hi,rfl⟩ := hTrapIndex j hj
    have hTrap := (originalRankedPreparationPlans_trap k v ell bits π before after order rank colors i hi).1
    rw [hColor]
    exact funext (mbqcOriginalGraphModeInput_trap p (E i) (colors i) hTrap)
  let labels := mbqcOriginalRosterPublicPauliLift (S := S) p cap (mode rank colors) step (word rank colors)
  let actualPass := nativePreparationPauliPass (mbqcTouchedCopies p marks) (fun j => p[j].shape.rows)
    (fun j => p[j].shape.columns) (mbqcOriginalRosterSiteFlip p (word rank colors))
  have hPass (i : Fin m) : actualPass (E i) (color (E i)) = passes i (run.colors i) := by
    have hIndex : mbqcOriginalRosterGeometryCopies (geom rank colors) (index i) = E i := Fin.ext rfl
    rw [hColor,hColors,← hIndex]
    exact mbqcOriginalRosterTrapPass_geometry (geom rank colors) marks q (index i) (colors i)
  have hClearNorm : bornWeight (w rank colors).clear = 1 := by
    rw [hClear,mbqcOriginalGraphModeInput_rosterWeight,hη]
  have hPhysical := mbqcOriginalRosterCoherentSidePath_trapMass_le p cap (mode rank colors) step raw (angle rank colors)
    bank real (mbqcTouchedCopies p marks) color (w rank colors) (mbqcOriginalGraphModeInput p) η (hClear rank colors)
    (fun j _ h => hCharge rank colors j h) hTrapMode hTrapInput labels (chain rank colors)
  have hFlip := mbqcOriginalRosterPublicPauliLift_flip (S := S) p cap (mode rank colors) step (word rank colors)
  dsimp only at hPhysical hFlip
  rw [hClearNorm,one_mul,hFlip] at hPhysical
  have hBound : mass rank colors ≤ reference * (if ∀ j ∈ bank \ real, actualPass j (color j) = true then 1 else 0) :=
    mul_le_mul_of_nonneg_left hPhysical hReference
  refine hBound.trans ?_
  change reference * (if ∀ j ∈ bank \ real, actualPass j (color j) = true then 1 else 0) ≤
    reference * (if ∀ i ∈ traps, passes i (run.colors i) = true then 1 else 0)
  by_cases h : ∀ i ∈ traps, passes i (run.colors i) = true
  · rw [if_pos h]
    split <;> simp [hReference]
  · have hFalse : ¬ ∀ j ∈ bank \ real, actualPass j (color j) = true := by
      intro ht
      apply h
      intro i hi
      have hBank : E i ∈ bank := Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩
      have hReal : E i ∉ real := by
        intro hm
        obtain ⟨j,hj,hij⟩ := Finset.mem_map.mp hm
        obtain rfl := E.injective hij
        exact (Finset.mem_sdiff.mp hj).2 hi
      exact (hPass i).symm ▸ ht (E i) (Finset.mem_sdiff.mpr ⟨hBank,hReal⟩)
    rw [if_neg hFalse,if_neg h]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedJobFiber


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

noncomputable section

private abbrev cvqcPrivate17_Jobs (lam : ℕ) (C : TargetCircuit) := Fin (protocolPreparationJobs lam C).length
private abbrev cvqcPrivate17_depth (lam : ℕ) (C : TargetCircuit) :=
  Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
private abbrev cvqcPrivate17_height (lam : ℕ) (C : TargetCircuit) := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
private abbrev cvqcPrivate17_copies (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate17_Jobs lam C) := (protocolPreparationJobs lam C)[j].copies (cvqcPrivate17_depth lam C)
private abbrev cvqcPrivate17_Slots (lam : ℕ) (C : TargetCircuit) := protocolPreparationCoinSlots lam C
private abbrev cvqcPrivate17_Private (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (cvqcPrivate17_Slots lam C) × PreparationPermutations (cvqcPrivate17_Slots lam C)

private abbrev cvqcPrivate17_Fiber (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate17_Jobs lam C) :=
  Equiv.Perm (Fin (cvqcPrivate17_copies lam C j)) × Qubits (cvqcPrivate17_copies lam C j)

/-- Everything held fixed while changing one original preparation
job's rank and color table, including all physical order bits and
the shared code permutation. -/
abbrev OriginalRankedJobBackground (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate17_Jobs lam C) :=
  (Qubits 0 × Qubits 0) × ((cvqcPrivate17_Jobs lam C → Bool) ×
    (Equiv.Perm (Fin (3*7^cvqcPrivate17_height lam C)) ×
      ((i : {i : cvqcPrivate17_Jobs lam C // i ≠ j}) → Equiv.Perm (Fin (cvqcPrivate17_copies lam C i.val))) ×
      ((i : {i : cvqcPrivate17_Jobs lam C // i ≠ j}) → Qubits (cvqcPrivate17_copies lam C i.val))))

/-- Separate exactly one physical job's fresh ranks and colors from
the original decoded private roster. The order bit remains fixed. -/
def originalRankedJobFiber (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate17_Jobs lam C) :
    cvqcPrivate17_Private lam C ≃ (OriginalRankedJobBackground lam C j × cvqcPrivate17_Fiber lam C j) := by
  let E := protocolPreparationExactCoinFields lam C
  let R := protocolPreparationPermutationFields lam C
  let color := Equiv.piSplitAt j (fun i => Qubits (cvqcPrivate17_copies lam C i))
  let rank := Equiv.piSplitAt j (fun i => Equiv.Perm (Fin (cvqcPrivate17_copies lam C i)))
  let split := (E.trans ((Equiv.refl _).prodCongr ((Equiv.refl _).prodCongr color))).prodCongr
    (R.trans ((Equiv.refl _).prodCongr rank))
  exact split.trans
    { toFun := fun ⟨⟨extra,order,c,cs⟩,π,k,ks⟩ => ( (extra,order,π,ks,cs),(k,c))
      invFun := fun ⟨⟨extra,order,π,ks,cs⟩,k,c⟩ => ((extra,order,c,cs),π,k,ks)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- The complete decoded roster average is the literal common
background average followed by this job's independent rank and
color average. -/
theorem originalRankedJobFiber_average (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate17_Jobs lam C)
    {Y : Type*} [AddCommMonoid Y] [Module ℂ Y] (read : cvqcPrivate17_Private lam C → Y) :
    let E := originalRankedJobFiber lam C j
    (Fintype.card (cvqcPrivate17_Private lam C) : ℂ)⁻¹ • (∑ x : cvqcPrivate17_Private lam C, read x) =
      (Fintype.card (OriginalRankedJobBackground lam C j) : ℂ)⁻¹ •
        ∑ y : OriginalRankedJobBackground lam C j,
          ((cvqcPrivate17_copies lam C j).factorial : ℂ)⁻¹ • ∑ k : Equiv.Perm (Fin (cvqcPrivate17_copies lam C j)),
            ((2 : ℂ)^(cvqcPrivate17_copies lam C j))⁻¹ • ∑ c : Qubits (cvqcPrivate17_copies lam C j), read (E.symm (y,k,c)) := by
  intro E
  have h := nativeMBQCUniform_reindex_split E read (fun x b => read (E.symm (x,b))) (fun _ _ => rfl)
  refine h.trans ?_
  apply congrArg (_ • ·)
  apply Finset.sum_congr rfl
  intro y _
  let J := Equiv.Perm (Fin (cvqcPrivate17_copies lam C j))
  let K := Qubits (cvqcPrivate17_copies lam C j)
  change (Fintype.card (J × K) : ℂ)⁻¹ • ∑ w : J × K, read (E.symm (y,w)) = _
  have hLocal := nativeMBQCUniform_reindex_split (Equiv.refl (J × K)) (fun w => read (E.symm (y,w)))
    (fun k c => read (E.symm (y,k,c))) (fun _ _ => rfl)
  have hJ : Fintype.card J = (cvqcPrivate17_copies lam C j).factorial := by
    change Fintype.card (Equiv.Perm (Fin (cvqcPrivate17_copies lam C j))) = _
    rw [Fintype.card_perm,Fintype.card_fin]
  have hK : Fintype.card K = 2^(cvqcPrivate17_copies lam C j) := by
    change Fintype.card (Fin (cvqcPrivate17_copies lam C j) → Bool) = _
    rw [Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  simpa only [hJ,hK,Nat.cast_pow,Nat.cast_ofNat] using hLocal

private theorem cvqcPrivate17_encodeSlot_cast {s t : PreparationCoinSlot} (h : s = t) (bits : ℕ) (e : s.Exact) (k : s.Order) :
    (congrArg (fun u => u.width bits) h ▸ s.encode bits e k : Qubits (t.width bits)) =
      t.encode bits (Equiv.cast (congrArg PreparationCoinSlot.Exact h) e) (Equiv.cast (congrArg PreparationCoinSlot.Order h) k) := by
  subst t
  rfl

/-- The original controller reads each job's encoded order, color and
rank fields at its literal roster slot. -/
theorem protocolPreparationRunTapes_encodedField (lam : ℕ) (C : TargetCircuit) (earlier : Str)
    (x : cvqcPrivate17_Private lam C) (j : cvqcPrivate17_Jobs lam C) :
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let seed := encodePreparationCoins (cvqcPrivate17_Slots lam C) bits x.1 x.2
    let e := protocolPreparationExactCoinFields lam C x.1
    let a := protocolPreparationPermutationFields lam C x.2
    let slot : PreparationCoinSlot := ⟨1,cvqcPrivate17_copies lam C j,cvqcPrivate17_copies lam C j⟩
    (protocolPreparationRunTapes lam C earlier.length (earlier++List.ofFn seed))[j.val]? =
      some (List.ofFn (slot.encode bits ((fun _ => e.2.1 j),e.2.2 j) (a.2 j))) := by
  intro bits seed e a slot
  let s := cvqcPrivate17_Slots lam C
  let i : Fin s.length := ⟨j.val+1,by
    simp only [s,protocolPreparationCoinSlots,List.length_cons,List.length_map]
    exact Nat.succ_lt_succ j.isLt⟩
  have hSlot : s[i] = slot := by
    change (⟨0,3*7^cvqcPrivate17_height lam C,0⟩ :: (protocolPreparationJobs lam C).map
      (fun k => (⟨1,k.copies (cvqcPrivate17_depth lam C),k.copies (cvqcPrivate17_depth lam C)⟩ : PreparationCoinSlot)))[j.val+1] = slot
    rw [List.getElem_cons_succ,List.getElem_map]
    rfl
  let w : Qubits (slot.width bits) := congrArg (fun u => u.width bits) hSlot ▸ preparationSlotWords s bits seed i
  have hw : (protocolPreparationRunTapes lam C earlier.length (earlier++List.ofFn seed))[j.val]? =
      some (List.ofFn w) := (protocolPreparationCoinSlots_runWord lam C earlier seed j).1
  have hEnc : preparationSlotWords s bits seed i = s[i].encode bits (x.1 i) (x.2 i) := by
    unfold seed encodePreparationCoins
    change (preparationSlotWords s bits) ((preparationSlotWords s bits).symm
      (fun i => s[i].encode bits (x.1 i) (x.2 i))) i = _
    rw [Equiv.apply_symm_apply]
  have hE : Equiv.cast (congrArg PreparationCoinSlot.Exact hSlot) (x.1 i) = ((fun _ => e.2.1 j),e.2.2 j) := by
    apply Prod.ext
    · funext t
      have ht : t = 0 := Subsingleton.elim _ _
      subst t
      rfl
    · rfl
  have hA : Equiv.cast (congrArg PreparationCoinSlot.Order hSlot) (x.2 i) = a.2 j := rfl
  have hW : w = slot.encode bits ((fun _ => e.2.1 j),e.2.2 j) (a.2 j) := by
    unfold w
    rw [hEnc,cvqcPrivate17_encodeSlot_cast hSlot bits,hE,hA]
  exact hw.trans (congrArg (some ∘ List.ofFn) hW)

private theorem cvqcPrivate17_originalRankedJobFiber_apply (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate17_Jobs lam C)
    (x : cvqcPrivate17_Private lam C) :
    let e := protocolPreparationExactCoinFields lam C x.1
    let a := protocolPreparationPermutationFields lam C x.2
    originalRankedJobFiber lam C j x =
      ((e.1,e.2.1,a.1,(fun i : {i : cvqcPrivate17_Jobs lam C // i ≠ j} => a.2 i.val),(fun i : {i : cvqcPrivate17_Jobs lam C // i ≠ j} => e.2.2 i.val)),
        a.2 j,e.2.2 j) := rfl

/-- Installing the isolated job fiber leaves every other decoded rank
and color, the order table and the shared code permutation unchanged. -/
theorem originalRankedJobFiber_fields (lam : ℕ) (C : TargetCircuit) (j : cvqcPrivate17_Jobs lam C)
    (background : OriginalRankedJobBackground lam C j)
    (k : Equiv.Perm (Fin (cvqcPrivate17_copies lam C j))) (c : Qubits (cvqcPrivate17_copies lam C j)) :
    let x := (originalRankedJobFiber lam C j).symm (background,k,c)
    let e := protocolPreparationExactCoinFields lam C x.1
    let a := protocolPreparationPermutationFields lam C x.2
    e.2.1 = background.2.1 ∧ a.1 = background.2.2.1 ∧ e.2.2 j = c ∧ a.2 j = k ∧
      (∀ i : {i : cvqcPrivate17_Jobs lam C // i ≠ j}, e.2.2 i.val = background.2.2.2.2 i ∧ a.2 i.val = background.2.2.2.1 i) := by
  intro x e a
  have h := (cvqcPrivate17_originalRankedJobFiber_apply lam C j x).symm.trans
    ((originalRankedJobFiber lam C j).apply_symm_apply (background,k,c))
  refine ⟨congrArg (fun u => u.1.2.1) h,congrArg (fun u => u.1.2.2.1) h,
    congrArg (fun u => u.2.2) h,congrArg (fun u => u.2.1) h,?_⟩
  intro i
  exact ⟨congrArg (fun u => u.1.2.2.2.2 i) h,congrArg (fun u => u.1.2.2.2.1 i) h⟩

/-- While the chosen original job's rank and colors vary, its compiled
physical copy block is the exact ranked run between the same earlier
and later original copy plans. -/
theorem originalRankedJobFiber_plans (lam : ℕ) (C : TargetCircuit) (earlier : Str) (j : cvqcPrivate17_Jobs lam C)
    (background : OriginalRankedJobBackground lam C j)
    (baseRank : Equiv.Perm (Fin (cvqcPrivate17_copies lam C j))) (baseColor : Qubits (cvqcPrivate17_copies lam C j)) :
    let jobs := protocolPreparationJobs lam C
    let bits := protocolCoinPrecision (protocolScale lam C.encode.length)
    let v := cvqcPrivate17_height lam C
    let d := cvqcPrivate17_depth lam C
    let π := background.2.2.1
    let tape (k : Equiv.Perm (Fin (cvqcPrivate17_copies lam C j))) (c : Qubits (cvqcPrivate17_copies lam C j)) :=
      let x := (originalRankedJobFiber lam C j).symm (background,k,c)
      earlier++List.ofFn (encodePreparationCoins (cvqcPrivate17_Slots lam C) bits x.1 x.2)
    let t := protocolPreparationRunTapes lam C earlier.length (tape baseRank baseColor)
    let before := preparationRosterPlans v d bits π (jobs.take j.val) (t.take j.val)
    let after := preparationRosterPlans v d bits π (jobs.drop (j.val+1)) (t.drop (j.val+1))
    ∀ (k : Equiv.Perm (Fin (cvqcPrivate17_copies lam C j))) (c : Qubits (cvqcPrivate17_copies lam C j)),
    protocolRosterPlansFromTape lam C earlier.length (tape k c) =
      originalRankedPreparationPlans jobs[j] v d bits π before after (background.2.1 j) k c := by
  intro jobs bits v d π tape t before after k c
  let E := originalRankedJobFiber lam C j
  let x := E.symm (background,k,c)
  let base := E.symm (background,baseRank,baseColor)
  let this := protocolPreparationRunTapes lam C earlier.length (tape k c)
  let s : PreparationCoinSlot := ⟨1,cvqcPrivate17_copies lam C j,cvqcPrivate17_copies lam C j⟩
  let word := List.ofFn (s.encode bits ((fun _ => background.2.1 j),c) k)
  obtain ⟨hOrder,hPerm,hColor,hRank,hAway⟩ := originalRankedJobFiber_fields lam C j background k c
  obtain ⟨hOldOrder,_,_,_,hOldAway⟩ := originalRankedJobFiber_fields lam C j background baseRank baseColor
  have hT : t.length = jobs.length := protocolPreparationRunTapes_length lam C earlier.length (tape baseRank baseColor)
  have hThis : this.length = jobs.length := protocolPreparationRunTapes_length lam C earlier.length (tape k c)
  have hAt : this[j.val]? = some word := by
    have h := protocolPreparationRunTapes_encodedField lam C earlier x j
    dsimp only at h
    rw [hOrder,hColor,hRank] at h
    exact h
  have hOutside (i : cvqcPrivate17_Jobs lam C) (hi : i ≠ j) : this[i.val]? = t[i.val]? := by
    have hNew := protocolPreparationRunTapes_encodedField lam C earlier x i
    have hOld := protocolPreparationRunTapes_encodedField lam C earlier base i
    dsimp only at hNew hOld
    rw [hOrder,(hAway ⟨i,hi⟩).1,(hAway ⟨i,hi⟩).2] at hNew
    rw [hOldOrder,(hOldAway ⟨i,hi⟩).1,(hOldAway ⟨i,hi⟩).2] at hOld
    exact hNew.trans hOld.symm
  have hSet : this = t.set j.val word := by
    apply List.ext_getElem?
    intro i
    by_cases hj : i = j.val
    · subst i
      rw [hAt,List.getElem?_set_self (hT.symm ▸ j.isLt)]
    · rw [List.getElem?_set_ne (Ne.symm hj)]
      by_cases hi : i < jobs.length
      · exact hOutside ⟨i,hi⟩ (fun h => hj (congrArg Fin.val h))
      · rw [List.getElem?_eq_none (by omega),List.getElem?_eq_none (by omega)]
  have hJobs : jobs = jobs.take j.val ++ jobs[j] :: jobs.drop (j.val+1) := by
    have hDrop : jobs.drop j.val = jobs[j] :: jobs.drop (j.val+1) :=
      List.drop_eq_getElem_cons j.isLt
    exact (List.take_append_drop j.val jobs).symm.trans (congrArg (jobs.take j.val ++ ·) hDrop)
  have hTapes : this = t.take j.val ++ word :: t.drop (j.val+1) := by
    rw [hSet,List.set_eq_take_append_cons_drop,if_pos (hT.symm ▸ j.isLt)]
  have hCode : protocolPrivatePermutation lam C earlier.length (tape k c) = π :=
    (protocolPreparationPermutationFields_encoded lam C earlier x.1 x.2).trans hPerm
  have hBefore : (jobs.take j.val).length = (t.take j.val).length := by
    simp only [List.length_take,hT]
  have hRoster : protocolRosterPlansFromTape lam C earlier.length (tape k c) =
      preparationRosterPlans v d bits π jobs this := by
    change preparationRosterPlans v d bits (protocolPrivatePermutation lam C earlier.length (tape k c)) jobs this = _
    rw [hCode]
  refine hRoster.trans ?_
  have hOne := preparationRosterPlans_oneRun jobs[j] v d bits π (jobs.take j.val) (jobs.drop (j.val+1))
    (t.take j.val) (t.drop (j.val+1)) hBefore (background.2.1 j) k c
  exact (congrArg₂ (preparationRosterPlans v d bits π) hJobs hTapes).trans hOne

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalMarkedModeProfile


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 11500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms
open scoped Classical

noncomputable section

private def cvqcPrivate18_profileSlot {K : ℕ} (marks : Finset (Fin K)) : Fin marks.card ↪ Fin K :=
  (marks.orderIsoOfFin rfl).toEquiv.toEmbedding.trans (Function.Embedding.subtype _)

/-- The active coordinates in the marked source profile are exactly
the marked square sites in the original graph's contiguous prefix. -/
def originalGraphActiveModeProfile {K : ℕ} (m : ℕ) (marks : Finset (Fin K)) : Finset (Fin marks.card) :=
  Finset.univ.filter fun i => (cvqcPrivate18_profileSlot marks i).val < m

/-- Record the source mode at each marked square slot, in the original
source order. An unused slot still has its original source mode. -/
def originalGraphMarkedModeProfile {K : ℕ} (marks : Finset (Fin K)) (modes : List RSPComputationMode) :
    Fin marks.card → Bool :=
  fun i => decide (modes.getD (cvqcPrivate18_profileSlot marks i).val .computational = .equatorial)

private theorem cvqcPrivate18_profile_filter_card {K : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K)
    (marks : Finset (Fin K)) (keep : Fin K → Prop) [DecidablePred keep] :
    ((originalGraphActiveModeProfile (mbqcPlanVertices plans) marks).filter (fun i => keep (cvqcPrivate18_profileSlot marks i))).card =
      ((mbqcOriginalActiveMarkedSlots plans fit marks).filter (fun j => keep (j.castLE fit))).card := by
  let e := cvqcPrivate18_profileSlot marks
  let L := (originalGraphActiveModeProfile (mbqcPlanVertices plans) marks).filter (fun i => keep (e i))
  let R := (mbqcOriginalActiveMarkedSlots plans fit marks).filter (fun j => keep (j.castLE fit))
  have hMap : L.map e = R.map (Fin.castLEEmb fit) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h
      have hMark : e i ∈ marks := (marks.orderIsoOfFin rfl i).property
      have hLt : (e i).val < mbqcPlanVertices plans := (Finset.mem_filter.mp (Finset.mem_filter.mp hi).1).2
      have hKeep : keep (e i) := (Finset.mem_filter.mp hi).2
      let j : Fin (mbqcPlanVertices plans) := ⟨(e i).val,hLt⟩
      have hj : j.castLE fit = e i := Fin.ext rfl
      refine Finset.mem_map.mpr ⟨j,?_,hj⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj.symm ▸ hMark⟩,hj.symm ▸ hKeep⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
      have hMark := (Finset.mem_filter.mp (Finset.mem_filter.mp hj).1).2
      let i := (marks.orderIsoOfFin rfl).symm ⟨j.castLE fit,hMark⟩
      have hi : e i = j.castLE fit :=
        congrArg Subtype.val ((marks.orderIsoOfFin rfl).apply_symm_apply ⟨j.castLE fit,hMark⟩)
      refine Finset.mem_map.mpr ⟨i,?_,hi⟩
      have hLt : (e i).val < mbqcPlanVertices plans := congrArg Fin.val hi ▸ j.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hLt⟩,hi.symm ▸ (Finset.mem_filter.mp hj).2⟩
  exact (Finset.card_map (s := L) (f := e)).symm.trans
    ((congrArg Finset.card hMap).trans (Finset.card_map (s := R) (f := Fin.castLEEmb fit)))

/-- Reindex a filter of the marked graph prefix onto its coordinates
in the original complete marked mode word. -/
theorem originalGraphActiveModeProfile_filter_card {K : ℕ} (plans : List MBQCCopyPlan)
    (fit : mbqcPlanVertices plans ≤ K) (marks : Finset (Fin K)) (keep : Fin K → Prop) [DecidablePred keep] :
    ((originalGraphActiveModeProfile (mbqcPlanVertices plans) marks).filter
      (fun i => keep ((marks.orderIsoOfFin rfl) i).val)).card =
      ((mbqcOriginalActiveMarkedSlots plans fit marks).filter (fun j => keep (j.castLE fit))).card :=
  cvqcPrivate18_profile_filter_card plans fit marks keep

/-- The actual equatorial and computational Fourier arities are the
two counts in the profile used by the global centered-output budget. -/
theorem originalGraphMarkedModeProfile_card {K : ℕ} (plans : List MBQCCopyPlan) (fit : mbqcPlanVertices plans ≤ K)
    (marks : Finset (Fin K)) (modes : List RSPComputationMode) :
    let active := originalGraphActiveModeProfile (mbqcPlanVertices plans) marks
    let profile := originalGraphMarkedModeProfile marks modes
    let sites := mbqcOriginalActiveMarkedSlots plans fit marks
    let mode (j : Fin (mbqcPlanVertices plans)) := decide (modes.getD j.val .computational = .computational)
    (sites.filter (fun j => mode j = false)).card = nativePhysicalProfileEquatorialCount active profile ∧
      (sites.filter (fun j => mode j = true)).card = nativePhysicalProfileComputationalCount active profile := by
  intro active profile sites mode
  have hE (j : ℕ) : (decide (modes.getD j .computational = .computational) = false) ↔
      modes.getD j .computational = .equatorial := by
    cases modes.getD j .computational <;> simp
  have hC (j : ℕ) : (decide (modes.getD j .computational = .equatorial) = false) ↔
      modes.getD j .computational = .computational := by
    cases modes.getD j .computational <;> simp
  constructor
  · unfold nativePhysicalProfileEquatorialCount
    simpa only [active,profile,originalGraphMarkedModeProfile,decide_eq_true_eq,sites,mode,hE,Fin.val_castLE] using
      (cvqcPrivate18_profile_filter_card plans fit marks (fun j => modes.getD j.val .computational = .equatorial)).symm
  · unfold nativePhysicalProfileComputationalCount
    simpa only [active,profile,originalGraphMarkedModeProfile,hC,sites,mode,decide_eq_true_eq,Fin.val_castLE] using
      (cvqcPrivate18_profile_filter_card plans fit marks (fun j => modes.getD j.val .computational = .computational)).symm

/-- Equality of two actual marked mode profiles gives the same source
mode at every marked physical vertex, for both graph and unused sites. -/
theorem originalGraphMarkedModeProfile_mode_eq {K : ℕ} (marks : Finset (Fin K)) (left right : List RSPComputationMode)
    (h : originalGraphMarkedModeProfile marks left = originalGraphMarkedModeProfile marks right)
    (site : Fin K) (hSite : site ∈ marks) : left.getD site.val .computational = right.getD site.val .computational := by
  let j := (marks.orderIsoOfFin rfl).symm ⟨site,hSite⟩
  have hJ : cvqcPrivate18_profileSlot marks j = site :=
    congrArg Subtype.val ((marks.orderIsoOfFin rfl).apply_symm_apply ⟨site,hSite⟩)
  have hWord := congrFun h j
  simp only [originalGraphMarkedModeProfile,hJ] at hWord
  have hInj : Function.Injective (fun a : RSPComputationMode => decide (a = .equatorial)) := by
    intro a b hAB
    cases a <;> cases b <;> simp_all
  exact hInj hWord

end

end QSampVerif.HNTest.NativeMeasurement

end


