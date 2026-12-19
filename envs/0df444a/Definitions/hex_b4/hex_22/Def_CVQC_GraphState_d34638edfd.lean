-- Prove2me | Definitions.hex_b4.hex_22.Def_CVQC_GraphState_d34638edfd
-- name    : CVQC_GraphState_d34638edfd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T10:39:13.54786+00:00
-- url     : https://prove2.me/theorems/b4228f81-5e9b-547b-bd2f-c6cdebeddce5
-- title:
--   Original Ranked Graph Low Tail
-- statement:
--   - **Original Ranked Graph Low Tail.** The conditional low graph estimate on the actual pristine roster law. Each Fourier arm has a common source charge and every nonzero observer is the verifier's actual selected-pad continuation.
--   - **Original Ranked Graph Packed Readout Rows.** The literal original graph readout equals the frame mean of the same certified paired physical cells used to bound the original rank law. Each cell keeps its actual observation on the full raw path.
--   - **Original Ranked Graph Private Provider.** The literal private provider's coherent spectator agrees with the common raw source column on its exact physical placement.
--   - **Original Ranked Graph Recorded Source.** A rejected packed source sector vanishes in the actual roster's authenticated reader. The test uses the original source score and the common marked replies, orientation and minority sign.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolOriginalRankedGraphLowTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphLowTail.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReadoutRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReadoutRows.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphPrivateProvider](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphPrivateProvider.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedSource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedSource.lean), [Lem_QSampVerif_ProtocolOriginalRankedGraphRosterChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphRosterChart.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalRankedGraphLowTail.lean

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
import Definitions.hex_62.hex_0e.Def_CVQC_GraphState_776d939768
import Definitions.hex_64.hex_c0.Def_CVQC_GraphState_3602eadd87
import Definitions.hex_a9.hex_13.Def_CVQC_GraphState_36487aa51b
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_91.hex_a9.Def_CVQC_GraphState_7cacd7add2
import Definitions.hex_7f.hex_cc.Def_CVQC_GraphState_d29a2d99a0
import Definitions.hex_b1.hex_1c.Def_CVQC_GraphState_d9ad512927


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphLowTail


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 14300
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript Distillation CCZInjection RealCompilerLayout
open FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs protocolPreparationFrontSetup preparationRosterPlans mbqcOriginalRosterCuts

private abbrev cvqcPrivate1_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate1_Src (P : Prover) (r : ℕ) [NeZero r] (S : Type*) := Matrix (Qubits P.n) ((RSPTagVertex r → Bool) × S) ℂ

/-- The conditional low graph estimate on the actual pristine roster law.
Each Fourier arm has a common source charge and every nonzero observer is
the verifier's actual selected-pad continuation. -/
def ProtocolNativeOriginalGraphLowTailSpec
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix offset geometry physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase) (lam : ℕ) (C : TargetCircuit) : Prop :=
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let boundary := (offset x).length
  let tape := protocolNativePristineRankedRosterTape lam C boundary
  let plans (r : OriginalRankedGraphCoins lam C) := protocolRosterPlansFromTape lam C boundary (tape r)
  let A := OriginalRecordedSelectedRows lam C
  let O := Qubits (compiledTargetCircuit lam C).outW.length
  let target (o : O) := ((compiledTargetCircuit lam C).outputDist o : ℂ)
  let err := nativeFactorizableError 0 (protocolNativeCheckedBitCap lam C) (3^TargetOriginalCodeLevel lam C) (μ^3 : ℕ)
  ∀ {P : Prover} {Z : Type} [Fintype Z] [DecidableEq Z] {p : List MBQCCopyPlan}
    {cap start r m : ℕ} [NeZero r]
    (master : MBQCOriginalRankedGraphRecord P p (cvqcPrivate1_Ref r m Z) cap start) (raw : master.LiteralPhysicalPath)
    (cells : ∀ k : OriginalRankedGraphCoins lam C, OriginalRankedGraphPairCell master A O (plans k))
    (pos : ∀ k, m = mbqcPlanVertices (plans k)) (fit : m ≤ r*r)
    (square : Finset (Fin (r*r))) (_hSquare : square.card ≤ 2*(8*μ)) (equatorial : Fin (r*r) → Prop)
    (H : Matrix (Qubits P.n) (Qubits P.n) ℂ) (conjugate : Bool) (pauli : RSPTagVertex r → Fin 4) (count bound : ℕ)
    (η : cvqcPrivate1_Ref r m Z → ℂ) (leftFrame rightFrame : ℕ → Bool)
    (L R : ∀ k, OriginalGraphSourceLabels (plans k) (pos k ▸ fit) square equatorial → cvqcPrivate1_Src P r Z)
    (ν ω : ∀ k, OriginalGraphSourceLabels (plans k) (pos k ▸ fit) square equatorial)
    (left right : MBQCOriginalRosterCoherentSide P.n p (cvqcPrivate1_Ref r m Z) 0),
  (∀ k, (cells k).selected = protocolNativeOriginalGraph_selectedRows hLayout family b suffix lam C (tape k)) →
  (∀ k, (cells k).left = originalGraphSourceCommonSide (plans k) (pos k) fit square equatorial H conjugate pauli count bound η (L k) (ν k)) →
  (∀ k, (cells k).right = originalGraphSourceCommonSide (plans k) (pos k) fit square equatorial H conjugate pauli count bound η (R k) (ω k)) →
  (∀ k, mbqcOriginalRosterGeometryCharacters (cells k).geometry 0 left.charge = (cells k).left.charge) →
  (∀ k, mbqcOriginalRosterGeometryCharacters (cells k).geometry 0 right.charge = (cells k).right.charge) →
  (∀ k, (∀ pads, (cells k).guardedObserver raw pads = 0) ∨
    ProtocolNativeOriginalGraphPadFamily S b front prior V Pprep suffix offset physicalBase family lam C P (tape k)
      ((cells k).guardedObserver raw)) →
  (∀ j : Fin (protocolPreparationJobs lam C).length, originalRankedGraphMasterHigh master lam C j square (μ^3) raw = false) →
  originalRankedGraphPositiveForestBound master raw plans cells leftFrame rightFrame η target err (mbqcTouchedCopies p square)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPackedReadoutRows


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14000
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel MBQCPadWord Distillation
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_Rows (p : List MBQCCopyPlan) := Σ i : Fin p.length, Fin p[i].shape.rows
private abbrev cvqcPrivate2_Inputs (p : List MBQCCopyPlan) := Σ i : Fin p.length, MBQCOriginalRosterVertex p 0 i
private abbrev cvqcPrivate2_Words (e z : ℕ) := (Fin e → ZMod 8) × (Fin z → ZMod 2)
private abbrev cvqcPrivate2_Den (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ
private abbrev cvqcPrivate2_Ref (r m : ℕ) (S : Type*) := Qubits (r*r-m) × S
private abbrev cvqcPrivate2_Frames {p : List MBQCCopyPlan} {e : ℕ} (charged : Fin e ↪ cvqcPrivate2_Inputs p) :=
  MBQCOriginalFourierChoice (fun j : Fin (mbqcPlanEdgeRounds p) => decide (j.val ∈ mbqcOriginalMarkedFrameClocks charged))
private abbrev cvqcPrivate2_Angles (P : Prover) (p : List MBQCCopyPlan) (R : Type*) [Fintype R] [DecidableEq R] (cap start : ℕ) :=
  MBQCOriginalCopyChoices (fun j => (mbqcOriginalRosterCuts p R cap (fun i => p[i].choice.mode)
    (fun k => nativePacketProverStep P (start+k)) j).Angle) 0 (mbqcPlanEdgeRounds p)

/-- The literal original graph readout equals the frame mean of the
same certified paired physical cells used to bound the original rank
law. Each cell keeps its actual observation on the full raw path. -/
theorem protocolNativeGraphOriginalRecordedOutput_selectedCells {U A O S I F L : Type*}
    [Fintype U] [Fintype A] [Fintype S] [DecidableEq S] [Fintype I] [Fintype F] [Fintype L] {e z m : ℕ}
    (front : ClassicalVerifier) (P : Prover) (x : Str) (stop cap r : ℕ) [NeZero r]
    {p q : List MBQCCopyPlan} (geometry : p.map MBQCCopyPlan.dimensions = q.map MBQCCopyPlan.dimensions)
    (hq : m = mbqcPlanVertices q) (hCols : ∀ i : Fin q.length, 0 < q[i].shape.columns)
    (priorLog : RSPAttemptLog) (ψ : Qubits (mbqcPlanVertices q) → ℂ) (spectator : U → cvqcPrivate2_Ref r (mbqcPlanVertices q) S → ℂ)
    (equator : Fin e ↪ cvqcPrivate2_Inputs q) (comp : Fin z ↪ cvqcPrivate2_Inputs q)
    (K H : cvqcPrivate2_Words e z → I → Matrix (Qubits P.n) (MBQCOriginalRosterBasis q (cvqcPrivate2_Ref r (mbqcPlanVertices q) S) 0) ℂ)
    (selected : A ↪ cvqcPrivate2_Rows q) (allowL allowR : cvqcPrivate2_Words e z → Prop)
    (observe : Outcome P.steps[stop]? → Path P (stop+1) (mbqcPlanEdgeRounds q) →
      Path P (stop+1+mbqcPlanEdgeRounds q) (mbqcOriginalTerminalSizes q).sum →
        (A → ZMod 2 × ZMod 2) → cvqcPrivate2_Den P →ₗ[ℂ] (O → ℂ)) (scale : ℝ)
    (frame : F ≃ cvqcPrivate2_Frames equator) (letterL letterR : L ≃ cvqcPrivate2_Words e z) (table : F → ℕ → Bool)
    (hTable : ∀ f, MBQCOriginalCopyChoices.table (fun _ => false) 0 (mbqcPlanEdgeRounds q)
      (MBQCOriginalCopyChoices.ofArray (fun _ => Bool) 0 (mbqcPlanEdgeRounds q) (frame f).val) = table f)
    (pass : Outcome P.steps[stop]? → Prop)
    (hPass : ∀ a, rspTagReplyAccepted r priorLog ((reply P.steps[stop]? a).take cap) = true ↔ pass a) :
    let bell := P.steps[stop]?
    let msg := (rspVerifierTagMessage r priorLog).take cap
    let start := stop+1
    let sense := front.msgBound x
    let R := cvqcPrivate2_Ref r m S
    let Rq := cvqcPrivate2_Ref r (mbqcPlanVertices q) S
    let E := mbqcOriginalRosterInputEquiv q Rq
    let clear (u : U) (v : MBQCOriginalRosterBasis q Rq 0) := ψ (E v).1 * spectator u (E v).2
    let sideL (u : U) (a : Outcome bell) (i : I) (l : L) :=
      mbqcOriginalRosterSourceFourierSide equator comp
        (fun ν => if allowL ν then responseKraus bell msg a * K ν i else 0) (clear u) (letterL l)
    let sideR (u : U) (a : Outcome bell) (i : I) (l : L) :=
      mbqcOriginalRosterSourceFourierSide equator comp
        (fun ν => if allowR ν then responseKraus bell msg a * H ν i else 0) (clear u) (letterR l)
    let master (angles : cvqcPrivate2_Angles P p R sense start) (τ : cvqcPrivate2_Rows p → ZMod 4) :=
      MBQCOriginalRankedGraphRecord.forPublicTapes (P := P) (p := p) (S := R) (cap := sense) (start := start) angles τ
    ∀ (base : MBQCOriginalRankedGraphRecord P p R sense start)
      (cell : U → Outcome bell → I → ∀ (angles : cvqcPrivate2_Angles P p R sense start) (τ : cvqcPrivate2_Rows p → ZMod 4),
        F × L → F × L → OriginalRankedGraphPairCell (master angles τ) A O q),
    let place := Equiv.cast (congrArg (fun k => MBQCOriginalRosterCoherentSide P.n q (cvqcPrivate2_Ref r k S) 0) hq)
    (∀ u a i θ τ f g, pass a →
      let pair := cell u a i θ τ f g
      pair.active = true ∧ pair.selected = selected ∧
        place pair.left = sideL u a i f.2 ∧ place pair.right = sideR u a i g.2 ∧
        ∀ raw : (master θ τ).LiteralPhysicalPath,
          let moved := (master θ τ).literalPhysicalPathEquiv geometry raw
          pair.observe raw = observe a moved.1 moved.2.2) →
    (scale • ((Fintype.card U : ℝ)⁻¹ • ∑ u : U,
      protocolNativeGraphOriginalRecordedOutput front P x stop cap r q hCols priorLog E ψ ψ
        (Matrix.replicateCol Unit (spectator u)) (1 : Matrix Rq Rq ℂ)
        equator comp equator comp K H selected allowL allowR observe)) =
      ∑ f : F × L, ∑ g : F × L, graphRecordedFrameMean scale pass fun u a i θ τ =>
        ∑ path : base.LiteralPhysicalPath, (cell u a i θ τ f g).output (table f.1) (table g.1) (1 : Matrix R R ℂ) path := by
  intro bell msg start sense R Rq E clear sideL sideR master base cell place hCell
  let left (u : U) (a : Outcome bell) (i : I) (l : L) := place.symm (sideL u a i l)
  let right (u : U) (a : Outcome bell) (i : I) (l : L) := place.symm (sideR u a i l)
  have result := protocolNativeGraphOriginalRecordedOutput_commonPairMeans front P x stop cap r geometry hq hCols priorLog
    ψ spectator equator comp K H selected allowL allowR observe scale frame letterL letterR table hTable pass hPass
    base left right (fun u a i l _ => place.apply_symm_apply (sideL u a i l))
    (fun u a i l _ => place.apply_symm_apply (sideR u a i l))
  refine result.trans ?_
  refine Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => ?_
  apply graphRecordedFrameMean_congr
  intro u a i θ τ ha
  let reader (raw : (master θ τ).LiteralPhysicalPath) :=
    let moved := (master θ τ).literalPhysicalPathEquiv geometry raw
    observe a moved.1 moved.2.2
  let original : OriginalRankedGraphPairCell (master θ τ) A O q :=
    ⟨geometry,left u a i f.2,right u a i g.2,selected,hCols,true,reader⟩
  let chosen := cell u a i θ τ f g
  obtain ⟨hActive,hSelected,hLeft,hRight,hObserver⟩ := hCell u a i θ τ f g ha
  have hL : chosen.left = original.left := place.injective (hLeft.trans (place.apply_symm_apply _).symm)
  have hR : chosen.right = original.right := place.injective (hRight.trans (place.apply_symm_apply _).symm)
  have hObs : chosen.observe = original.observe := funext hObserver
  have ext (C D : OriginalRankedGraphPairCell (master θ τ) A O q)
      (hl : C.left = D.left) (hr : C.right = D.right) (hs : C.selected = D.selected)
      (ha : C.active = D.active) (ho : C.observe = D.observe) : C = D := by
    cases C
    cases D
    congr
  have hExact : chosen = original := ext chosen original hL hR hSelected hActive hObs
  exact Finset.sum_congr rfl fun path _ =>
    congrArg (fun c : OriginalRankedGraphPairCell (master θ τ) A O q =>
      c.output (table f.1) (table g.1) (1 : Matrix R R ℂ) path) hExact.symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphPrivateProvider


set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical

private abbrev cvqcPrivate3_Ref (P : Prover) (r m : ℕ) := Qubits (r*r-m) × (Qubits P.n × (RSPTagVertex r × Fin 8 → Bool))

/-- The literal private provider's coherent spectator agrees with the
common raw source column on its exact physical placement. -/
theorem nativeSourcePristineGraphRawCell_originalBook_canonicalProvider {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f)
    (majority actualMajority : Bool) (hMajority : actualMajority = majority) (u : cell.OriginalGraphUnused) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let index := nativeSourcePristineGraphRawCell_originalBook_unusedEquiv P p hN hm hK hSize modes hModes cipher reference T f cell
    let place := Equiv.cast (congrArg (cvqcPrivate3_Ref P p.side) hm)
    let history := actual.originalGraphHistory modes rfl
    let tags := actual.2.2.2.2.2.2.2.2
    let orientation := if actualMajority then history.graphBankOrientation actual.marked true else history.orientation actual.marked
    let labels := nativeSourceGraphSpectatorLabelCompletion (hm ▸ hSize) (history.graphLabels actual.marked tags)
      (actual.originalGraphUnusedWord modes (index u))
    let ψ := nativeSourceGraphSpectatorKet (hm ▸ hSize) actual.marked orientation labels (zeroState P.n)
    (if actualMajority then star ψ else ψ) = cell.originalGraphSpectator modes hModes majority u ∘ place.symm := by
  subst actualMajority
  intro actual index place history tags orientation labels ψ
  have hActual := actual.originalGraphSpectator_eq_provider modes rfl majority (index u)
  refine hActual.trans (funext fun v => ?_)
  have hShared := nativeSourcePristineGraphRawCell_originalBook_spectator_apply P p hN hm hK hSize modes hModes
    cipher reference T f cell majority u (place.symm v)
  change actual.originalGraphSpectator modes rfl majority (index u) (place (place.symm v)) =
      cell.originalGraphSpectator modes hModes majority u (place.symm v) at hShared
  exact (congrArg (actual.originalGraphSpectator modes rfl majority (index u)) (place.apply_symm_apply v)).symm.trans hShared

/-- The exact orientation correction on the private source book uses
the same original minority sites as its common mode chart. -/
theorem nativeSourcePristineGraphRawCell_originalBook_canonicalMinority {S : QFHEScheme}
    (P : Prover) (p : RSPPublicSetup) [NeZero p.side] {N N' K m m' : ℕ}
    (hN : N = N') (hm : m = m') (hK : K = p.side*p.side)
    (hSize : m ≤ p.side*p.side) (modes : List RSPComputationMode) (hModes : modes.length = K)
    (cipher : ∀ n, Fin n → RSPAttemptCipherCoins S p.security p.depth) (reference : Question 9)
    (T : Finset (Fin K)) (f : ↥T → SourceDefectFamily)
    (cell : NativeSourcePristineGraphRawCell P p N K m hK hSize (cipher N) reference T f)
    (majority actualMajority : Bool) (hMajority : actualMajority = majority) :
    let actual := nativeSourcePristineGraphRawCell_originalBook P p hN hm hK hSize modes hModes cipher reference T f cell
    let privateHistory := actual.originalGraphHistory modes rfl
    let commonHistory := cell.originalGraphHistory modes hModes
    let privateOrientation := if actualMajority then privateHistory.graphBankOrientation actual.marked true
      else privateHistory.orientation actual.marked
    let commonOrientation := if majority then commonHistory.graphBankOrientation cell.marked true
      else commonHistory.orientation cell.marked
    nativeSourceMinoritySites p.side actual.marked privateOrientation =
      nativeSourceMinoritySites p.side cell.marked commonOrientation := by
  subst actualMajority
  subst N'
  subst m'
  cases hModes
  rfl

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphRecordedSource


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 14600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript NativeLabel
open NativeLabel.MarkedSourcePrepass
open scoped Classical Matrix

attribute [local irreducible] protocolPreparationPublicSetup protocolPreparationGeometry protocolCoinPrecision protocolScale
  protocolPreparationFrontSetup protocolRosterPlansFromTape commonInput TargetCircuit.encode

private abbrev cvqcPrivate4_Roster (lam : ℕ) (C : TargetCircuit) :=
  PreparationExactCoins (protocolPreparationCoinSlots lam C) × PreparationPermutations (protocolPreparationCoinSlots lam C)
private abbrev cvqcPrivate4_K (lam : ℕ) (C : TargetCircuit) :=
  (protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side
private abbrev cvqcPrivate4_M (lam : ℕ) (C : TargetCircuit) := mbqcVertexCount (protocolPreparationGeometry lam C)
private abbrev cvqcPrivate4_cutoff (lam : ℕ) (C : TargetCircuit) := 256*(8*protocolScale lam C.encode.length)

/-- A rejected packed source sector vanishes in the actual roster's
authenticated reader. The test uses the original source score and the
common marked replies, orientation and minority sign. -/
theorem protocolNativePristineRankedRosterRawReader_rejected
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate4_K lam C = p.side*p.side) (hSize : cvqcPrivate4_M lam C ≤ p.side*p.side)
    (hp : p = protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length referenceTape))
    (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate4_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate4_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : cvqcPrivate4_Roster lam C) (Result : Prop)
    {retainWitness : Bool}
    (hRecorded : ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true retainWitness)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (cvqcPrivate4_K lam C) p.defect)
      (cvqcPrivate4_K lam C) (cvqcPrivate4_M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cvqcPrivate4_cutoff lam C) :
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup (pubFamily lam C) b lam C suffixCap plans
  let book : RSPPublicSetup := {p with modes := actual.modes}
  let rankRead := protocolNativePristineRankedRosterRawReader (S := S) front prior V (pubFamily lam C) b lam C P
    suffixCap boundary p hK hSize reference width T f majority q word neg roster
  ¬ cell.originalSectorPass book.modes majority word neg q →
    ∀ o : Qubits width, (cell.eval rankRead) o = 0 := by
  intro x boundary suffixCap tape plans actual book rankRead hReject
  let valid := protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C suffixCap plans
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hSide := (protocolPreparationPublicSetup_sameSizes (pubFamily lam C) b lam C suffixCap plans hGeo).1
  let hModes : book.modes.length = cvqcPrivate4_K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
  let hN : rspAttemptCount p.calibration (cvqcPrivate4_K lam C) p.defect =
      rspAttemptCount book.calibration book.modes.length book.defect :=
    congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
  let hm : cvqcPrivate4_M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
  let observed := protocolNativePristineRankedRosterRawReader_recorded (V := V) hLayout P lam C referenceTape
    p hK hSize hp reference width T f majority q word neg roster Result hRecorded advice hCode hPackets hReport hNine cell hSmall
  have hObservation := observed.2
  let moved := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell
  have hTransfer := nativeSourcePristineGraphRawCell_originalBook_sector (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell majority word neg q
  have hMoved : ¬ moved.originalSectorPass book.modes majority (nativeSourceCastFamilyReply hModes.symm T f word) neg q :=
    fun h => hReject (hTransfer.mp h)
  have hZero := hObservation.1
  apply hZero
  intro h
  apply hMoved
  constructor
  · exact h.1
  · exact h.2

/-- Obtain the admitted original roster's actual source log, Bell
observer, axis books and readout equality on the common packed cell. -/
noncomputable def protocolNativePristineRankedRosterRawReader_admitted
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate4_K lam C = p.side*p.side) (hSize : cvqcPrivate4_M lam C ≤ p.side*p.side)
    (hp : p = protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length referenceTape))
    (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate4_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate4_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (roster : cvqcPrivate4_Roster lam C) (Result : Prop)
    (hRecorded : ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true true)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (cvqcPrivate4_K lam C) p.defect)
      (cvqcPrivate4_K lam C) (cvqcPrivate4_M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cvqcPrivate4_cutoff lam C) :
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let tape := protocolNativePristineRankedRosterTape lam C boundary roster
  let plans := protocolRosterPlansFromTape lam C boundary tape
  let actual := protocolPreparationFrontSetup (pubFamily lam C) b lam C suffixCap plans
  let book : RSPPublicSetup := {p with modes := actual.modes}
  cell.originalSectorPass book.modes majority word neg q → {claim : Prop // claim} := by
  intro x boundary suffixCap tape plans actual book hPass
  let valid := protocolPreparationFrontSetup_valid (pubFamily lam C) b lam C suffixCap plans
  let hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
  let hSide := (protocolPreparationPublicSetup_sameSizes (pubFamily lam C) b lam C suffixCap plans hGeo).1
  let hModes : book.modes.length = cvqcPrivate4_K lam C := valid.2.2.2.2.trans (congrArg (fun n : ℕ => n*n) hSide).symm
  let hN : rspAttemptCount p.calibration (cvqcPrivate4_K lam C) p.defect =
      rspAttemptCount book.calibration book.modes.length book.defect :=
    congrArg (fun n => rspAttemptCount p.calibration n p.defect) hModes.symm
  let hm : cvqcPrivate4_M lam C = mbqcPlanVertices plans := (congrArg mbqcVertexCount hGeo).symm
  let observed := protocolNativePristineRankedRosterRawReader_recorded (V := V) hLayout P lam C referenceTape
    p hK hSize hp reference width T f majority q word neg roster Result hRecorded advice hCode hPackets hReport hNine cell hSmall
  have hObservation := observed.2
  let moved := nativeSourcePristineGraphRawCell_originalBook (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell
  have hTransfer := nativeSourcePristineGraphRawCell_originalBook_sector (S := S) P p hN hm hK hSize book.modes hModes
    (fun _ _ => default) reference T f cell majority word neg q
  have hMoved := hTransfer.mpr hPass
  have admitted := hObservation.2 (by
    constructor
    · exact hMoved.1
    · exact hMoved.2)
  exact ⟨_,admitted⟩

/-- If the literal common packed sector rejects, its readout vanishes
over the whole original exact ranked law. -/
theorem protocolNativePristineRankedProfileRawReader_rejected
    {S : QFHEScheme} {b : ℕ} {front prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover} {suffix offset geometry physicalBase : Str → Str}
    {pubFamily : ℕ → TargetCircuit → PublicSource}
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (referenceTape : Str)
    (p : RSPPublicSetup) [NeZero p.side] (hK : cvqcPrivate4_K lam C = p.side*p.side) (hSize : cvqcPrivate4_M lam C ≤ p.side*p.side)
    (hp : p = protocolPreparationFrontSetup (pubFamily lam C) b lam C (suffix (commonInput lam C)).length
      (protocolRosterPlansFromTape lam C (offset (commonInput lam C)).length referenceTape))
    (reference : Question 9) (width : ℕ)
    (T : Finset (Fin (cvqcPrivate4_K lam C))) (f : ↥T → SourceDefectFamily) (majority : Bool)
    (q : Fin (cvqcPrivate4_cutoff lam C) → Fin 4) (word : ↥T → Qubits 9) (neg : Bool) (profile : Fin T.card → Bool) (Result : Prop)
    {retainWitness : Bool}
    (hRecorded : ∀ (roster : cvqcPrivate4_Roster lam C), ProtocolNativePristineCanonicalRawCellRecorded (S := S) (b := b) (front := front) (prior := prior) (V := V)
      (suffix := suffix) (pubFamily := pubFamily) hLayout P lam C (fun s => nativeOutputWord width (some s))
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster) reference q Result true retainWitness)
    (advice : RSPPreparedSourceAdvice S p.security p.depth (V.msgBound (commonInput lam C)))
    (hCode : p.evalCode = sourceCircuit.code) {packetSize data gates reports : ℕ}
    (hPackets : SourcePacketsFit S p.security p.depth packetSize data gates reports)
    (hReport : reports ≤ V.msgBound (commonInput lam C)) (hNine : 9 ≤ V.msgBound (commonInput lam C))
    (cell : NativeSourcePristineGraphRawCell (S := S) P p (rspAttemptCount p.calibration (cvqcPrivate4_K lam C) p.defect)
      (cvqcPrivate4_K lam C) (cvqcPrivate4_M lam C) hK hSize (fun _ => default) reference T f)
    (hSmall : cell.minority ≤ cvqcPrivate4_cutoff lam C)
    (hReject : ¬ cell.originalSectorPass p.modes majority word neg q) :
    cell.eval (protocolNativePristineRankedProfileRawReader (S := S) front prior V (pubFamily lam C) b lam C P
      (suffix (commonInput lam C)).length (offset (commonInput lam C)).length p hK hSize reference width T f
      majority q word neg profile) = 0 := by
  let x := commonInput lam C
  let boundary := (offset x).length
  let suffixCap := (suffix x).length
  let source := pubFamily lam C
  let rankRead (r : cvqcPrivate4_Roster lam C) :=
    protocolNativePristineRankedRosterRawReader (S := S) front prior V source b lam C P
      suffixCap boundary p hK hSize reference width T f majority q word neg r
  let value (r : cvqcPrivate4_Roster lam C) (o : Qubits width) :=
    if protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile then
      (cell.eval (rankRead r)) o else 0
  have hModeLen : p.modes.length = cvqcPrivate4_K lam C := by
    have valid : p.Valid := hp.symm ▸ protocolPreparationFrontSetup_valid source b lam C suffixCap
      (protocolRosterPlansFromTape lam C boundary referenceTape)
    exact valid.2.2.2.2.trans hK.symm
  have hZero (r : cvqcPrivate4_Roster lam C) (o : Qubits width) : value r o = 0 := by
    let tape := protocolNativePristineRankedRosterTape lam C boundary r
    let plans := protocolRosterPlansFromTape lam C boundary tape
    let book := protocolPreparationFrontSetup source b lam C suffixCap plans
    have hGeo := protocolRosterPlansFromTape_geometry lam C boundary tape
    have hSide := (protocolPreparationPublicSetup_sameSizes source b lam C suffixCap plans hGeo).1
    have hBook : book.modes.length = cvqcPrivate4_K lam C :=
      (protocolPreparationFrontSetup_valid source b lam C suffixCap plans).2.2.2.2.trans
        (congrArg (fun k : ℕ => k*k) hSide).symm
    have hOff : ¬ cell.originalSectorPass book.modes majority word neg q :=
      fun h => hReject ((cell.originalSectorPass_modeBook p.modes book.modes hModeLen hBook majority word neg q).mpr h)
    have noOutput : (cell.eval (rankRead r)) o = 0 :=
      protocolNativePristineRankedRosterRawReader_rejected (S := S) (V := V) hLayout P lam C referenceTape
        p hK hSize hp reference width T f majority q word neg r Result (hRecorded r)
        advice hCode hPackets hReport hNine cell hSmall hOff o
    simp only [value,noOutput,ite_self]
  funext o
  simp only [NativeSourcePristineGraphRawCell.eval,protocolNativePristineRankedProfileRawReader,
    Pi.smul_apply,Finset.sum_apply,ite_apply,Pi.zero_apply]
  change ((Fintype.card (cvqcPrivate4_Roster lam C) : ℂ)⁻¹ • ∑ r : cvqcPrivate4_Roster lam C, value r o) = 0
  simp only [hZero,Finset.sum_const_zero,smul_zero]

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalRankedGraphRosterChart


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval

/-- The full graph law and the canonical source reader decode the
same original roster on the original physical boundary. -/
theorem originalRankedGraphPlansFromExactCoins_pristineRosterTape
    (lam : ℕ) (C : TargetCircuit) (boundary : ℕ) (r : OriginalRankedGraphCoins lam C) :
    originalRankedGraphPlansFromExactCoins lam C (List.replicate boundary false) r =
      protocolRosterPlansFromTape lam C boundary (protocolNativePristineRankedRosterTape lam C boundary r) := by
  simp only [originalRankedGraphPlansFromExactCoins,protocolNativePristineRankedRosterTape,List.length_replicate]

/-- On an attained source profile the chart representative is the
original decoded graph of its selected real roster. -/
theorem protocolNativePristineRankedProfileTape_attained
    (source : PublicSource) (b lam : ℕ) (C : TargetCircuit) (suffixCap boundary : ℕ)
    (T : Finset (Fin ((protocolPreparationPublicSetup lam C).side*(protocolPreparationPublicSetup lam C).side)))
    (profile : Fin T.card → Bool)
    (h : ∃ r : OriginalRankedGraphCoins lam C,
      protocolNativePristineRankedRosterProfile source b lam C suffixCap boundary T r = profile) :
    protocolNativePristineRankedProfileTape source b lam C suffixCap boundary T profile =
      protocolNativePristineRankedRosterTape lam C boundary h.choose := by
  simp only [protocolNativePristineRankedProfileTape,dif_pos h]

end QSampVerif.HNTest.NativeMeasurement

end


