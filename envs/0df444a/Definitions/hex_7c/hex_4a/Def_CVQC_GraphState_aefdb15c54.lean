-- Prove2me | Definitions.hex_7c.hex_4a.Def_CVQC_GraphState_aefdb15c54
-- name    : CVQC_GraphState_aefdb15c54
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:47:47.888939+00:00
-- url     : https://prove2.me/theorems/7c4ae74f-a8b4-51a1-a8a0-ae87b0f0d2cb
-- title:
--   Original Ranked Graph Packed Reference
-- statement:
--   - **Original Ranked Graph Packed Reference.** The checked canonical axis callback evaluates exactly the original positive reference of its authenticated packed source cell. The same source score and both original operator arms enter the reference of the signed frame mean.
--   - **Graph Recorded Represents Transport.** The original observer still evaluates its genuine physical transcript after transport of the attempt clock and recorded majority.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReference.lean), [Lem_QSampVerif_ProtocolNativeGraphRecordedRepresentsTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphRecordedRepresentsTransport.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReference.lean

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

import Definitions.hex_36.hex_1a.Def_CVQC_GraphState_f4c7adbe14


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReference


set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel Distillation MBQCPadWord
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

/-- The checked canonical axis callback evaluates exactly the
original positive reference of its authenticated packed source
cell. The same source score and both original operator arms enter
the reference of the signed frame mean. -/
theorem OriginalPackedGraphSourceBook.canonicalAxisReference
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N m : ℕ}
    {hK : p.modes.length = p.side*p.side} {hSize : m ≤ p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin p.modes.length)} {f : ↥T → SourceDefectFamily}
    (cell : NativeSourcePristineGraphRawCell P p N p.modes.length m hK hSize cipher reference T f)
    (side : Bool) {L : Type*} (book : OriginalPackedGraphSourceBook cell p.modes side L) :
    let r := p.side
    let tags := cell.2.2.2.2.2.2.2.2
    let history := cell.originalGraphHistory p.modes rfl
    let Ω := liveReference (RSPTagVertex r → Bool) (history.computationReferenceAux cell.marked tags)
    let score := rspAttemptChecks p.calibration p.defect (r*r) (((cell.originalBase p.modes).log (r*r)).withCheckedTags r cell.marked tags)
    let Comp := NativeSourcePristineSite r cell.marked → Bool
    let AxisBook := Fin m → Qubits 2
    cell.eval (nativeSourcePristineGraphReferenceReader P p N p.modes.length m hK hSize rfl cipher reference
      (fun _ => 0) T f side) =
      (Fintype.card Comp : ℝ) * ((Fintype.card AxisBook : ℝ)⁻¹ * ∑ axis : AxisBook,
        if score then ∑ z : cell.OriginalRawArm, refMass Ω
          (book.axis (fun j => (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (axis j))) z) else 0) := by
  intro r tags history Ω score Comp AxisBook
  let data := cell.2.2
  have hAxisReference := nativeSourcePristineCanonicalRawAxisReference_recorded (S := S) P p N m hK hSize reference
    (fun _ => 0) cell.1 cipher T f
  unfold NativeSourcePristineCanonicalRawAxisReference at hAxisReference
  exact hAxisReference cell.2.1 data.1 data.2.1 data.2.2.1 data.2.2.2.1 data.2.2.2.2.1 data.2.2.2.2.2.1 tags side
    book.axis book.ticketed

private abbrev cvqcPrivate1_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate1_Inputs (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, MBQCOriginalRosterVertex plans 0 i
private abbrev cvqcPrivate1_Labels (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate1_Workspace (P : Prover) (r : ℕ) := Qubits P.n × (RSPTagVertex r × Fin 8 → Bool)
private abbrev cvqcPrivate1_Live (plans : List MBQCCopyPlan) := ∀ i : Fin plans.length, MBQCOriginalRosterCopyWords plans 0 i

private theorem cvqcPrivate1_graphRecordedFrameMean_unusedEquiv {U U' B I A Q Y : Type*}
    [Fintype U] [Fintype U'] [Fintype B] [Fintype I] [Fintype A] [Fintype Q]
    [AddCommMonoid Y] [Module ℝ Y] (scale : ℝ) (pass : B → Prop) (E : U ≃ U') (f : U' → B → I → A → Q → Y) :
    graphRecordedFrameMean scale pass f = graphRecordedFrameMean scale pass (fun u b i θ τ => f (E u) b i θ τ) := by
  unfold graphRecordedFrameMean
  rw [Fintype.card_congr E,← E.sum_comp]

private theorem cvqcPrivate1_uniformConstantMass {J : Type*} [Fintype J] [Nonempty J] (c : ℝ) :
    (Fintype.card J : ℝ)⁻¹ * (∑ _ : J, c) = c := by
  have hCard : (Fintype.card J : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc,
    inv_mul_cancel₀ hCard,one_mul]

private theorem cvqcPrivate1_frameMean_constantPublic {U B I A Q : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q] [Nonempty A] [Nonempty Q]
    (scale : ℝ) (pass : B → Prop) (mass : U → B → I → ℝ) :
    graphRecordedFrameMean scale pass (fun u a i (_ : A) (_ : Q) => mass u a i) =
      scale * ((Fintype.card U : ℝ)⁻¹ * ∑ u : U, ∑ a : B, if pass a then ∑ i : I, mass u a i else 0) := by
  simp only [graphRecordedFrameMean,smul_eq_mul,cvqcPrivate1_uniformConstantMass (J := Q),cvqcPrivate1_uniformConstantMass (J := A)]

/-- The incoming positive reference is fixed before the public
angle and terminal correction choices. Its mean can therefore use
either original public coordinate chart. -/
theorem graphRecordedFrameMean_incomingPublic {U B I A Q A' Q' : Type*}
    [Fintype U] [Fintype B] [Fintype I] [Fintype A] [Fintype Q] [Fintype A'] [Fintype Q']
    [Nonempty A] [Nonempty Q] [Nonempty A'] [Nonempty Q']
    (scale : ℝ) (pass : B → Prop) (mass : U → B → I → ℝ) :
    graphRecordedFrameMean scale pass (fun u a i (_ : A) (_ : Q) => mass u a i) =
      graphRecordedFrameMean scale pass (fun u a i (_ : A') (_ : Q') => mass u a i) :=
  (cvqcPrivate1_frameMean_constantPublic (A := A) (Q := Q) scale pass mass).trans
    (cvqcPrivate1_frameMean_constantPublic (A := A') (Q := Q') scale pass mass).symm

/-- On the original passing source record, the common incoming
frame references use the exact positive mass of the packed cell.
The spectral coefficient, original unused replies and Bell guard
are shared with the literal canonical recorded output. -/
theorem OriginalPackedGraphSourceBook.incomingFrameReference
    {S : QFHEScheme} {P : Prover} {p : RSPPublicSetup} [NeZero p.side] {N e z : ℕ}
    {hK : p.modes.length = p.side*p.side}
    {cipher : Fin N → RSPAttemptCipherCoins S p.security p.depth} {reference : Question 9}
    {T : Finset (Fin p.modes.length)} {f : ↥T → SourceDefectFamily}
    (plans : List MBQCCopyPlan) (hSize : mbqcPlanVertices plans ≤ p.side*p.side)
    (cell : NativeSourcePristineGraphRawCell P p N p.modes.length (mbqcPlanVertices plans) hK hSize cipher reference T f)
    (side : Bool) (book : OriginalPackedGraphSourceBook cell p.modes side (cvqcPrivate1_Labels e z))
    (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns) (equator : Fin e ↪ cvqcPrivate1_Inputs plans) (comp : Fin z ↪ cvqcPrivate1_Inputs plans)
    (hDescribe : ∀ key : MBQCOriginalRosterKeys plans 0,
      book.word (mbqcOriginalRosterInputKeysEquiv plans key) = mbqcOriginalRosterSourceDescriptions equator comp key)
    (majority : Bool) (cap graphCap : ℕ) (ψ : Qubits (mbqcPlanVertices plans) → ℂ)
    (pauli : RSPTagVertex p.side → Fin 4) {count bound : ℕ} (hCount : count ≤ bound)
    (hScore : rspAttemptChecks p.calibration p.defect (p.side*p.side) ((cell.originalBase p.modes).log (p.side*p.side)) = true) :
    let r := p.side
    let m := mbqcPlanVertices plans
    let P' : Prover := ⟨P.n,if majority then P.conjugated.steps else P.steps⟩
    let stop := 2*N
    let bell := P'.steps[stop]?
    let log := NativeSourcePristineGraphRawCell.originalGraphPriorLog cell p.modes
    let pass (a : Outcome bell) := rspTagReplyAccepted r log ((reply bell a).take cap) = true
    let U := cell.OriginalGraphUnused
    let Ref := Qubits (r*r-m) × cvqcPrivate1_Workspace P r
    let _ : DecidableEq (cvqcPrivate1_Workspace P r) := Classical.decEq _
    let graph := mbqcOriginalRosterCuts plans Ref graphCap (fun i => plans[i].choice.mode)
      (fun j => nativePacketProverStep P' (stop+1+j))
    let Angles := MBQCOriginalCopyChoices (fun j => (graph j).Angle) 0 (mbqcPlanEdgeRounds plans)
    let Phase := cvqcPrivate1_Rows plans → ZMod 4
    let E := mbqcOriginalRosterInputEquiv plans Ref
    let η (u : U) := cell.originalGraphSpectator p.modes rfl majority u
    let scale := (Fintype.card (NativeSourcePristineSite r cell.marked → Bool) : ℝ)*(2 : ℝ)^cell.originalActiveSlots.card
    let left (a : Outcome bell) (i : cell.OriginalRawArm) (ν : cvqcPrivate1_Labels e z) :=
      if book.allow ν then responseKraus bell ((rspVerifierTagMessage r log).take cap) a *
        protocolNativeGraphSourceEntryCipher plans hSize majority pauli count bound (book.coefficient ν i) else 0
    let arm (u : U) (a : Outcome bell) (i : cell.OriginalRawArm) (ν : cvqcPrivate1_Labels e z) :=
      mbqcOriginalRosterSourceFourierSide equator comp (left a i) (fun x => ψ (E x).1 * η u (E x).2) ν
    (∑ ν : cvqcPrivate1_Labels e z, graphRecordedFrameMean scale pass (fun u a i (_ : Angles) (_ : Phase) =>
      refMass (liveReference (cvqcPrivate1_Live plans) (amplitudeDensity (η u))) (arm u a i ν).cipher)) ≤
      (2 : ℝ)^T.card * cell.eval (nativeSourcePristineGraphReferenceReader P p N p.modes.length m hK hSize rfl cipher
        reference (fun _ => 0) T f side) := by
  intro r m P' stop bell log pass U Ref inst graph Angles Phase E η scale left arm
  let _ : DecidableEq (cvqcPrivate1_Workspace P r) := inst
  let address := nativeSourceGraphPrefixAddresses hSize
  let missing := Finset.univ.filter (fun j : Fin (r*r-m) => address (.inr j) ∈ cell.marked)
  let U' := {j : Fin (r*r-m) // j ∉ missing} → Bool
  let choices : U ≃ U' :=
    (Equiv.subtypeEquivRight (fun j => by simp only [missing,address,Finset.mem_filter,Finset.mem_univ,true_and])).arrowCongr
      (Equiv.refl Bool)
  let answer (j : ↥missing) :=
    let i := (nativeSourcePristineRetainedOrder cell.pick cell.2.1) (address (.inr j.val))
    nativeSourceLowActiveKeptLabel (cell.defects i) ((cell.originalBase p.modes).raw i).2 0
  let tags := cell.2.2.2.2.2.2.2.2
  let X := cell.originalGraphHistory p.modes rfl
  let orientation := if majority then X.graphBankOrientation cell.marked true else X.orientation cell.marked
  let η' (u : U') : Ref → ℂ :=
    let labels := nativeSourceGraphSpectatorLabelCompletion hSize (X.graphLabels cell.marked tags)
      (nativeSourceComputationMarkedAnswers missing answer u)
    let ψ₀ := nativeSourceGraphSpectatorKet hSize cell.marked orientation labels (zeroState P.n)
    if majority then star ψ₀ else ψ₀
  let axis (k : MBQCOriginalRosterKeys plans 0) (j : Fin m) :=
    nativeSourceComputationKeyAxisReply (decide (p.modes.getD j.val .computational = .computational))
      (mbqcOriginalRosterInputKeysEquiv plans k j)
  let guard (k : MBQCOriginalRosterKeys plans 0) := (fun j : ↥cell.originalActiveSlots => (axis k j.val).2) = cell.originalActiveReply
  have hAllow (k : MBQCOriginalRosterKeys plans 0) : book.allow (mbqcOriginalRosterSourceDescriptions equator comp k) ↔ guard k :=
    (Iff.of_eq (congrArg book.allow (hDescribe k))).symm.trans (book.keyed (mbqcOriginalRosterInputKeysEquiv plans k)).1
  have hCoefficient (k : MBQCOriginalRosterKeys plans 0) (i : cell.OriginalRawArm) :
      book.coefficient (mbqcOriginalRosterSourceDescriptions equator comp k) i =
        if guard k then book.axis (fun j => (axis k j).1) i else 0 :=
    (congrArg (fun ν => book.coefficient ν i) (hDescribe k)).symm.trans
      ((book.keyed (mbqcOriginalRosterInputKeysEquiv plans k)).2 i)
  let mult := (Fintype.card (NativeSourcePristineSite r cell.marked → Bool) : ℝ)
  have hRef := protocolNativeGraphRecordedFrame_incomingReference P' plans hSize stop cap graphCap log majority pauli
    hCount X cell.marked tags (zeroState P.n) (bornWeight_zeroState _) rfl
    book.coefficient book.allow columns equator comp p.modes book.axis guard hAllow hCoefficient answer ψ mult (by positivity)
  have hSame (u : U) : η' (choices u) = η u :=
    cell.originalGraphSpectator_eq_provider p.modes rfl majority u
  let mass (u : U') (a : Outcome bell) (i : cell.OriginalRawArm) (ν : cvqcPrivate1_Labels e z) :=
    refMass (liveReference (cvqcPrivate1_Live plans) (amplitudeDensity (η' u)))
      (mbqcOriginalRosterSourceFourierSide equator comp (left a i) (fun x => ψ (E x).1 * η' u (E x).2) ν).cipher
  have hMean (ν : cvqcPrivate1_Labels e z) : graphRecordedFrameMean scale pass (fun u a i (_ : Angles) (_ : Phase) => mass u a i ν) =
      graphRecordedFrameMean scale pass (fun u a i (_ : Angles) (_ : Phase) =>
        refMass (liveReference (cvqcPrivate1_Live plans) (amplitudeDensity (η u))) (arm u a i ν).cipher) := by
    refine (cvqcPrivate1_graphRecordedFrameMean_unusedEquiv scale pass choices (fun u a i (_ : Angles) (_ : Phase) => mass u a i ν)).trans ?_
    apply graphRecordedFrameMean_congr
    intro u a i θ τ ha
    unfold mass arm
    rw [hSame u]
  have hAxis := OriginalPackedGraphSourceBook.canonicalAxisReference cell side book
  have hPassing : rspAttemptChecks p.calibration p.defect (r*r) (((cell.originalBase p.modes).log (r*r)).withCheckedTags r cell.marked tags) = true := by
    rw [RSPAttemptLog.withCheckedTags_score]
    exact hScore
  let score := rspAttemptChecks p.calibration p.defect (r*r) (((cell.originalBase p.modes).log (r*r)).withCheckedTags r cell.marked tags)
  let AxisBook := Fin m → Qubits 2
  let Ω := liveReference (RSPTagVertex r → Bool) (X.computationReferenceAux cell.marked tags)
  let massAt (a : AxisBook) := ∑ z : cell.OriginalRawArm,
    refMass Ω (book.axis (fun j => (p.modes.getD j.val .computational).axis (bitsEquivFin 2 (a j))) z)
  let positive := cell.eval (nativeSourcePristineGraphReferenceReader P p N p.modes.length m hK hSize rfl cipher reference
    (fun _ => 0) T f side)
  let axisBudget := mult * ((Fintype.card AxisBook : ℝ)⁻¹ * ∑ a : AxisBook, massAt a)
  have hAxisEq : positive = mult * ((Fintype.card AxisBook : ℝ)⁻¹ * ∑ a : AxisBook, if score then massAt a else 0) := hAxis
  have hAxisClean : positive = axisBudget := by simpa only [axisBudget,if_pos (show score = true from hPassing)] using hAxisEq
  have hCard : cell.marked.card = T.card := Finset.card_map _
  have hFrom : (∑ ν : cvqcPrivate1_Labels e z, graphRecordedFrameMean scale pass (fun u a i (_ : Angles) (_ : Phase) => mass u a i ν)) ≤
      (2 : ℝ)^cell.marked.card * axisBudget := hRef
  exact (Finset.sum_congr rfl fun ν _ => (hMean ν).symm).le.trans (hFrom.trans_eq
    (congrArg₂ (· * ·) (congrArg (fun n : ℕ => (2 : ℝ)^n) hCard) hAxisClean.symm))

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedRepresentsTransport


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeLabel MBQCPadWord
open scoped Matrix

private abbrev cvqcPrivate2_Rows (plans : List MBQCCopyPlan) := Σ i : Fin plans.length, Fin plans[i].shape.rows
private abbrev cvqcPrivate2_Seed (plans : List MBQCCopyPlan) := (Fin (mbqcPlanVertices plans) → Key) × Qubits (mbqcPlanVertices plans)

/-- The original observer still evaluates its genuine physical transcript
after transport of the attempt clock and recorded majority. -/
theorem protocolNativeGraphOriginalRecordedObserverRepresents_transport {A O Ref : Type*}
    [Fintype O] [DecidableEq O] [Fintype Ref] [DecidableEq Ref]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    {N N' : ℕ} {majority majority' : Bool} (hN : N = N') (hMajority : majority = majority')
    (r : ℕ) [NeZero r] (decode : Str → Option O) (plans : List MBQCCopyPlan)
    (columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns)
    (witness : cvqcPrivate2_Seed plans → Str × Transcript) (log : RSPAttemptLog) (selected : A ↪ cvqcPrivate2_Rows plans)
    (observe : NativeRecordedGraphObserver P N majority plans A O) :
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V (nativeRecordedGraphProver P majority)
      lam C (2*N) r decode plans columns witness log selected observe ↔
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Ref) front prior V (nativeRecordedGraphProver P majority')
      lam C (2*N') r decode plans columns witness log selected
        (nativeRecordedGraphObserverEquiv P plans A O hN hMajority observe) := by
  cases hN
  cases hMajority
  rfl

/-- Changing the common input width along the actual original
placement equality preserves the represented terminal table. -/
theorem protocolNativeGraphOriginalRecordedObserverRepresents_commonWidth {A O S : Type*}
    [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
    {r m stop : ℕ} [NeZero r] {P : Prover} {front prior V : ClassicalVerifier}
    {lam : ℕ} {C : TargetCircuit} {decode : Str → Option O}
    {plans : List MBQCCopyPlan} (hm : m = mbqcPlanVertices plans)
    {columns : ∀ i : Fin plans.length, 0 < plans[i].shape.columns} {witness : cvqcPrivate2_Seed plans → Str × Transcript}
    {log : RSPAttemptLog} {selected : A ↪ cvqcPrivate2_Rows plans}
    {observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds plans) →
      Path P (stop+1+mbqcPlanEdgeRounds plans) (mbqcOriginalTerminalSizes plans).sum →
        (A → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)} :
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Qubits (r*r-mbqcPlanVertices plans) × S)
      front prior V P lam C stop r decode plans columns witness log selected observe ↔
    protocolNativeGraphOriginalRecordedObserverRepresents (Ref := Qubits (r*r-m) × S)
      front prior V P lam C stop r decode plans columns witness log selected observe := by
  subst m
  rfl

end QSampVerif.HNTest.NativeMeasurement

end


