-- Prove2me | Definitions.hex_fe.hex_1c.Def_CVQC_TargetCircuit_0bce1dc5c7
-- name    : CVQC_TargetCircuit_0bce1dc5c7
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T12:26:54.069187+00:00
-- url     : https://prove2.me/theorems/fe1c2373-2a61-5e3e-a8e0-efc6aaf2f6b5
-- title:
--   Original Forest Actual Start Adapter
-- statement:
--   - **Original Forest Actual Start Adapter.** The genuine physical pad family at a passing original Four row already has the read interface required at the empty CCZ prefix.
--   - **Original Forest Actual Start Rebase.** The original physical packet name composes along the public job ledger even when the authenticated private rows change.
--   - **Original Forest Coupled Starts.** A live selected original Four start, with its actual private tape and normalized clear input attached to the common visible geometry.
--   - **Original Forest Physical Centered.** The original verified forest bound on a common visible table of optional physical Four starts with a subprobability of startup labels.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeOriginalForestActualStartAdapter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestActualStartAdapter.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestActualStartRebase](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestActualStartRebase.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStarts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStarts.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCentered.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCoupling](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCoupling.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCoupledClear](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCoupledClear.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestOptionalCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestOptionalCentered.lean), [Lem_QSampVerif_ProtocolOriginalGraphFourVisibleRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphFourVisibleRows.lean), [Lem_QSampVerif_ProtocolOriginalGraphFourRankedStart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphFourRankedStart.lean), [Lem_QSampVerif_ProtocolOriginalGraphFourCommonVisible](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphFourCommonVisible.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestActualStartAdapter.lean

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

import Definitions.hex_98.hex_4c.Def_CVQC_GraphState_308205cd9b
import Definitions.hex_33.hex_ae.Def_CVQC_TargetCircuit_a1a51e7b1a
import Definitions.hex_f0.hex_90.Def_CVQC_Protocol_23bd4ba4ba
import Definitions.hex_44.hex_0f.Def_CVQC_GraphState_e96e83f9b5


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualStartAdapter


set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 13500
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit
  protocolPrivatePermutation protocolPreparationRunTapes

private abbrev cvqcPrivate1_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate1_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate1_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate1_Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate1_V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (cvqcPrivate1_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate1_Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate1_Jobs lam C).length, Fin ((cvqcPrivate1_Jobs lam C)[j].realCopies (cvqcPrivate1_D lam C)) →
    (Fin ((cvqcPrivate1_Jobs lam C)[j].resourceRows (cvqcPrivate1_V lam C)) → ZMod 2) → ℂ
private abbrev cvqcPrivate1_Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (cvqcPrivate1_Jobs lam C)).length → Fin (14^cvqcPrivate1_D lam C) → Bool
private abbrev cvqcPrivate1_AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (cvqcPrivate1_D lam C) (originalRosterWidth (cvqcPrivate1_Jobs lam C) (cvqcPrivate1_V lam C))
    ((fourPreparationJobIndices (cvqcPrivate1_Jobs lam C)).length*(fourTreeNodeOrder (cvqcPrivate1_D lam C)).length) ×
      ((OriginalRosterCCZRows (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) (cvqcPrivate1_Jobs lam C) → Bool) × Unit)

variable {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset context seed : Str → Str}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate1_Slots lam C}

variable (F : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots)

private abbrev cvqcPrivate1_StartFamily :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    F.boundary.run F.boundary.layout.place orders slots F.boundary.member 0
private abbrev cvqcPrivate1_StartPads :=
  F.boundary.run.originalCCZForestSlots lam C 0 F.boundary.member → Pad (Positions (cvqcPrivate1_V lam C))

/-- The genuine physical pad family at a passing original Four row
already has the read interface required at the empty CCZ prefix. -/
def OriginalGraphFourStartFactor.actualFamily (reference : Str) (bits base sourceRounds : ℕ)
    (columns : cvqcPrivate1_Cols lam C) (fault : cvqcPrivate1_Fault lam C) (weight : ℝ)
    (G : Matrix (Qubits P.n) (cvqcPrivate1_AfterFour lam C) ℂ)
    (q : Path P (front.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C))
    (h : F.matches (front := front) reference bits base sourceRounds columns fault weight G q) :
    cvqcPrivate1_StartFamily F := by
  have provenance := h.choose_spec.choose_spec
  have hOrder := provenance.2.2.2.2.1
  have hPad (p : cvqcPrivate1_StartPads F) := provenance.2.2.2.2.2.2.1 p
  have hTapes (p : cvqcPrivate1_StartPads F) :
      (F.pads.witness p).layout.tapes = protocolPreparationRunTapes lam C (offset (commonInput lam C)).length reference :=
    (hPad p).2.2.choose_spec.2.2.2.2.1
  exact
    { family := F.pads
      geometry := fun p => (F.geometry p).on _
      data := F.histories
      tape := fun p => (hPad p).2.1.trans (congrArg FourRosterReplay.secrets (hTapes p).symm)
      fixedTape := fun p q => congrArg FourRosterReplay.secrets ((hTapes p).trans (hTapes q).symm)
      order := fun p => (hPad p).2.1.trans hOrder.symm }

def OriginalGraphFourStartFactor.splitState : F.boundary.run.OriginalCCZForestVisibleState P where
  prior := F.boundary.prior
  member := F.boundary.member
  retired := fun _ _ => 1
  operator := F.outer

def OriginalGraphFourStartFactor.startFresh (hDepth : 0 < cvqcPrivate1_D lam C) :=
  targetOriginalFreshPacketPlacement F.boundary.layout F.boundary.run F.boundary.jobs F.boundary.roster hDepth F.boundary.seed

def OriginalGraphFourStartFactor.startBlank (hDepth : 0 < cvqcPrivate1_D lam C) : QState (Pprep lam C).n :=
  let A := F.boundary
  let placed := A.run.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := A.run.originalCCZForestPlaceOn placed (A.run.originalCCZForestSlots lam C 0 A.member)
  fun z => if (ambientPacketBasis chart z).2 = (fun _ => false) then 1 else 0

theorem OriginalGraphFourStartFactor.splitState_length :
    F.splitState.prior.length = beforeCCZ.rounds (commonInput lam C) := by
  simpa only [OriginalGraphFourStartFactor.splitState,zero_mul,Nat.add_zero] using F.boundary.length

private theorem cvqcPrivate1_originalGraphFourStart_rootPlace (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    (F.boundary.run.originalCCZReplayBlock F.boundary.layout F.boundary.jobs j).place =
      (F.boundary.run.rootAt j).layout.place :=
  (F.boundary.run.originalCCZReplayBlock F.boundary.layout F.boundary.jobs j).place_eq_of_roster
    (F.boundary.run.rootAt j).layout ((F.boundary.layout.originalCCZBlock_roster
      (F.boundary.jobs.symm.trans (F.boundary.run.rootAt j).jobsEq)).trans
        (F.boundary.roster.trans (F.boundary.run.rootAt j).rosterEq.symm))

theorem OriginalGraphFourStartFactor.startFresh_disjoint (hDepth : 0 < cvqcPrivate1_D lam C)
    (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    Disjoint (Set.range (F.startFresh hDepth)) (Set.range (F.boundary.run.rootAt j).layout.place) := by
  rw [← cvqcPrivate1_originalGraphFourStart_rootPlace F j]
  exact targetOriginalFreshPacketPlacement_disjoint F.boundary.layout F.boundary.run F.boundary.jobs F.boundary.roster
    hDepth F.boundary.seed j

theorem OriginalGraphFourStartFactor.startBlank_supported (hDepth : 0 < cvqcPrivate1_D lam C)
    (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    SupportedAwayFrom (Set.range (F.boundary.run.rootAt j).layout.place) (F.startBlank hDepth) := by
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := R.originalCCZForestPlaceOn placed (R.originalCCZForestSlots lam C 0 A.member)
  have hSubset : Set.range (R.rootAt j).layout.place ⊆ Set.range chart := by
    rw [← cvqcPrivate1_originalGraphFourStart_rootPlace F j, R.originalCCZForestPlaceOn_range]
    rintro _ ⟨⟨packet,wire⟩,rfl⟩
    refine ⟨.inl (j,packet),?_,wire,rfl⟩
    rw [R.originalCCZForestSlots_zero]
    trivial
  intro x y h
  have hOutside : (ambientPacketBasis chart x).2 = (ambientPacketBasis chart y).2 := by
    funext w
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h w.val (fun hw => w.2 (hSubset hw))
  change (if (ambientPacketBasis chart x).2 = _ then (1 : ℂ) else 0) =
    (if (ambientPacketBasis chart y).2 = _ then (1 : ℂ) else 0)
  rw [hOutside]

theorem OriginalGraphFourStartFactor.startRetired_supported
    (j : Fin (cczRootJobIndices F.boundary.run.jobs).length) :
    (F.boundary.run.rootAt j).layout.TreeResidueSupported (F.splitState.member j)
      (F.boundary.run.originalCCZTreePrefix 0 j) (F.splitState.retired j) :=
  fun _ _ _ => rfl

theorem OriginalGraphFourStartFactor.startClock :
    beforeCCZ.rounds (commonInput lam C)+F.boundary.run.horizon = prior.rounds (commonInput lam C) := by
  let p : cvqcPrivate1_StartPads F := fun _ => ⟨0,0⟩
  have hHorizon : F.boundary.run.horizon = (F.pads.witness p).run.horizon := by
    unfold NativeCCZRun.horizon NativeCCZRun.nodes
    rw [(F.geometry p).jobs]
  rw [hHorizon]
  exact (F.histories p).clock

private theorem cvqcPrivate1_retainedFourRead_eq_actual (A : cvqcPrivate1_StartFamily F) (p : cvqcPrivate1_StartPads F)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    let W := A.family.witness p
    let st := beforeCCZ.rounds (commonInput lam C)
    ∀ ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      protocolNativeRetainedFourOutput Vfy lam C P st W.tape W.prior ρ =
        nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) st
          (prior.rounds (commonInput lam C)-st+(targetReadRounds lam C).length) W.prior ρ := by
  intro W st ρ
  let x := commonInput lam C
  have hBefore : st ≤ prior.rounds x := by
    rw [← (A.data p).clock]
    exact Nat.le_add_right _ _
  have hClock : Vfy.rounds x-st = prior.rounds x-st+(targetReadRounds lam C).length := by
    change Vfy.rounds x = prior.rounds x+(targetReadRounds lam C).length at hFinal
    rw [hFinal,Nat.add_comm (prior.rounds x),Nat.add_sub_assoc hBefore,Nat.add_comm]
  have hOutput (tr : Transcript) :
      (Vfy.output (Vfy.view x W.tape tr)).bind (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)) =
        protocolOriginalForestTargetOutput W tr := by
    unfold protocolOriginalForestTargetOutput
    cases Vfy.output (Vfy.view x W.tape tr) <;> rfl
  change nativeAcceptedOutput P W.next
    (fun tr => (Vfy.output (Vfy.view x W.tape tr)).bind (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)))
    st (Vfy.rounds x-st) W.prior ρ = _
  rw [hClock,funext hOutput]
  rfl

/-- The normalized Four start read is exactly the actual native CCZ
read on the same physical pad family at the empty prefix. -/
theorem OriginalGraphFourStartFactor.read_eq_actualOn
    (hDepth : 0 < cvqcPrivate1_D lam C) (A : cvqcPrivate1_StartFamily F) (hFamily : A.family = F.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    F.read hDepth = originalForestActualReadOn (place := F.boundary.layout.place) (orders := orders) (slots := slots)
      0 F.boundary.member (some A) F.outer F.clear (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) := by
  let R := F.boundary.run
  let K := cvqcPrivate1_StartPads F
  let ψ (p : K) := R.originalCCZForestPureKet (A.family.witness p).layout A.family.originalJobs 0 F.boundary.member
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots F.clear (occupiedPadValue p) orders
    (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  let read (p : K) := protocolNativeRetainedFourOutput Vfy lam C P (beforeCCZ.rounds (commonInput lam C))
    (A.family.witness p).tape (A.family.witness p).prior (amplitudeDensity (F.outer *ᵥ ψ p))
  let read' (p : K) := nativeAcceptedOutputLinear P (A.family.witness p).next
    (protocolOriginalForestTargetOutput (A.family.witness p)) (beforeCCZ.rounds (commonInput lam C))
    (prior.rounds (commonInput lam C)-beforeCCZ.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (A.family.witness p).prior (amplitudeDensity (F.outer *ᵥ ψ p))
  have hRead (p : K) : read p = read' p := cvqcPrivate1_retainedFourRead_eq_actual F A p hFinal _
  have hLeft : F.read hDepth = (Fintype.card K : ℂ)⁻¹ • ∑ p : K, read p := by
    unfold OriginalGraphFourStartFactor.read read ψ OriginalGraphFourStartFactor.startFresh OriginalGraphFourStartFactor.startBlank
    rw [hFamily]
    dsimp only
    simp only [← Nat.card_eq_fintype_card]
    apply congrArg (fun v : Qubits (compiledTargetCircuit lam C).outW.length → ℂ => (Nat.card K : ℂ)⁻¹ • v)
    exact Finset.sum_congr (by ext; simp) (fun p _ => rfl)
  calc
    _ = (Fintype.card K : ℂ)⁻¹ • ∑ p : K, read p := hLeft
    _ = _ := by
      change (Fintype.card K : ℂ)⁻¹ • (∑ p : K, read p) =
        ((@Fintype.card K (Fintype.ofFinite K) : ℕ) : ℂ)⁻¹ •
          ∑ p ∈ @Finset.univ K (Fintype.ofFinite K), read' p
      simp only [← Nat.card_eq_fintype_card]
      refine congrArg (fun v : Qubits (compiledTargetCircuit lam C).outW.length → ℂ =>
        (Nat.card K : ℂ)⁻¹ • v) (Finset.sum_congr (by ext; simp) (fun p _ => hRead p))

/-- At ledger zero, the named visible and hidden forest reader consumes
the normalized physical start read for that original row. -/
theorem OriginalGraphFourStartFactor.read_eq_actualRead
    (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
    (hDepth : 0 < cvqcPrivate1_D lam C) (A : cvqcPrivate1_StartFamily F) (hFamily : A.family = F.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (H : Type) (base : H → (Fin (cczRootJobIndices F.boundary.run.jobs).length → MagicSource (cvqcPrivate1_D lam C) →
      RegisterBasis (cvqcPrivate1_V lam C) 3 → ℂ))
    (fallback : RegisterBasis (cvqcPrivate1_V lam C) 3 → ℂ) (h : H) (hBase : base h = F.clear) :
    F.read hDepth = originalForestActualRead (place := F.boundary.layout.place) (orders := orders) (slots := slots)
      spec F.marked F.splitState (some A) (F.startFresh hDepth) (F.startBlank hDepth) H base fallback 0 () h := by
  rw [F.read_eq_actualOn hDepth A hFamily hFinal]
  change _ = originalForestActualReadOn 0 F.boundary.member (some A) F.outer (base h)
    (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  rw [hBase]

/-- The actual read at ledger zero accepts the common public split
state and its transcript for the subsequent steps. -/
theorem OriginalGraphFourStartFactor.read_eq_actualRead_atStart
    (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
    (hDepth : 0 < cvqcPrivate1_D lam C) (A : cvqcPrivate1_StartFamily F) (hFamily : A.family = F.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (state : F.boundary.run.OriginalCCZForestVisibleState P)
    (initial : Option (OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      F.boundary.run F.boundary.layout.place orders slots state.member 0))
    (hMember : F.boundary.member = state.member) (hInitial : HEq (some A) initial)
    (hOuter : state.operator = F.outer) (hRetired : state.retired = fun _ _ => 1)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate1_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type)
    (base : H → Fin (cczRootJobIndices F.boundary.run.jobs).length → MagicSource (cvqcPrivate1_D lam C) → RegisterBasis (cvqcPrivate1_V lam C) 3 → ℂ)
    (fallback : RegisterBasis (cvqcPrivate1_V lam C) 3 → ℂ) (h : H)
    (hFresh : fresh = F.startFresh hDepth) (hBlank : blank = F.startBlank hDepth) (hBase : base h = F.clear) :
    F.read hDepth = originalForestActualRead (place := F.boundary.layout.place) (orders := orders) (slots := slots)
      spec F.marked state initial fresh blank H base fallback 0 () h := by
  calc
    _ = originalForestActualReadOn (place := F.boundary.layout.place) (orders := orders) (slots := slots)
        0 F.boundary.member (some A) F.outer F.clear (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) :=
      F.read_eq_actualOn hDepth A hFamily hFinal
    _ = _ := by
      change _ = originalForestActualReadOn 0 state.member initial state.operator (base h) fresh state.retired blank
      rw [hOuter,hRetired,hBase,hFresh,hBlank]
      let Actual (member : Fin (cczRootJobIndices F.boundary.run.jobs).length → CCZPublicMembers (cvqcPrivate1_D lam C)) :=
        OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
          (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
          F.boundary.run F.boundary.layout.place orders slots member 0
      have hTransport (member) (hm : F.boundary.member = member) (B : Option (Actual member)) (hB : HEq (some A) B) :
          originalForestActualReadOn 0 F.boundary.member (some A) F.outer F.clear
            (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) =
          originalForestActualReadOn 0 member B F.outer F.clear (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) := by
        subst member
        rw [eq_of_heq hB]
      exact hTransport state.member hMember initial hInitial

/-- The fresh wire embedding and blank outside ket are fixed by the
common zero-boundary physical chart. -/
theorem OriginalGraphFourStartFactor.startCharts_eq
    (G : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots)
    (hDepth : 0 < cvqcPrivate1_D lam C) (hPlace : F.boundary.layout.place = G.boundary.layout.place)
    (hGeometry : F.boundary.run.SuffixGeometryOn G.boundary.run 0) :
    F.startFresh hDepth = G.startFresh hDepth ∧ F.startBlank hDepth = G.startBlank hDepth :=
  ⟨F.boundary.startFreshPlacement_eq G.boundary hDepth hPlace hGeometry,
    F.boundary.startBlank_eq G.boundary hDepth hPlace slots⟩

/-- A common accepted placement fixes both initial columns across
all of the original code and order tapes. -/
theorem OriginalGraphFourStartFactor.startCharts_eq_of_place
    {otherOrders : TargetCCZIndex lam C → Fin 3 → Bool}
    (G : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset otherOrders slots)
    (hDepth : 0 < cvqcPrivate1_D lam C) (hPlace : F.boundary.layout.place = G.boundary.layout.place) :
    F.startFresh hDepth = G.startFresh hDepth ∧ F.startBlank hDepth = G.startBlank hDepth := by
  let A := F.boundary
  let B := G.boundary
  have hNodes : A.run.nodes = B.run.nodes := by
    unfold NativeCCZRun.nodes
    rw [A.jobs,B.jobs]
  have hState : A.seed = B.seed := A.initialSeed.trans
    ((congrArg (NativeCCZKeyState.initial (Pprep lam C).n) hNodes).trans B.initialSeed.symm)
  have hChart := A.layout.selectedPhysicalInput_eq_of_place B.layout A.run B.run A.jobs B.jobs hDepth A.seed B.seed
    hPlace A.roster B.roster (fun _ => congrArg (cczStateMembers _ ∘ NativeCCZKeyState.verifierState) hState)
  refine ⟨?_,A.startBlank_eq B hDepth hPlace slots⟩
  apply Function.Embedding.ext
  intro z
  exact congrArg (fun chart : TargetSelectedPhysicalInput (cvqcPrivate1_V lam C) lam C (Pprep lam C).n => chart.originalFreshWire z) hChart

/-- The all-live reference of the same actual zero-boundary placement. -/
def OriginalGraphFourStartFactor.startReference (hDepth : 0 < cvqcPrivate1_D lam C) :
    Matrix (Qubits (Pprep lam C).n) (Qubits (Pprep lam C).n) ℂ :=
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let S := R.originalCCZForestSlots lam C 0 A.member
  let chart := R.originalCCZForestPlaceOn placed S
  let roles := @Fintype.card S (R.originalCCZForestSlotsFintype S)
  let blank (z : AmbientPacketReference chart) : ℂ := if z = (fun _ => false) then 1 else 0
  (liveReference (RegisterBasis (cvqcPrivate1_V lam C) roles) (amplitudeDensity blank)).submatrix
    (ambientPacketBasis chart) (ambientPacketBasis chart)

/-- The actual initial forest reference is the decorated Four anchor's
reference on its original ambient wire chart. -/
theorem OriginalGraphFourStartFactor.startReference_eq_anchor
    {bits base sourceRounds : ℕ} {π : Equiv.Perm (Fin (3*7^cvqcPrivate1_V lam C))} {tapes keys : List Str}
    (H : FourRosterReplay (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) bits base (Pprep lam C).n sourceRounds
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) π (cvqcPrivate1_Jobs lam C) tapes keys)
    (hDepth : 0 < cvqcPrivate1_D lam C) (hPlace : F.boundary.layout.place = H.originalWirePlacement) :
    let L := H.originalRosterAfterFourCCZPlacement
    F.startReference hDepth = L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) (cvqcPrivate1_Jobs lam C)) * Lᴴ := by
  intro L
  let A := F.boundary
  let R := A.run
  let placed := R.targetOriginalCCZForestPlace A.layout A.jobs A.roster hDepth A.seed
  let chart := R.originalCCZForestPlaceOn placed (R.originalCCZForestSlots lam C 0 A.member)
  have hChart : Set.range chart = forestSelectedWires H.originalWirePlacement isPreparedLeaf := by
    have hRange := R.targetOriginalCCZForestStart_range A.jobs A.member A.layout A.roster hDepth A.seed slots
    change Set.range chart = forestSelectedWires A.layout.place isPreparedLeaf at hRange
    exact hRange.trans (congrArg (fun p => forestSelectedWires p isPreparedLeaf) hPlace)
  exact (H.originalRosterAfterFourCCZPlacement_frontierReference chart hChart).symm

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualStartRebase


set_option autoImplicit false
set_option maxHeartbeats 180000
set_option maxRecDepth 13000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TrapCode Distillation CCZInjection OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- The original physical packet name composes along the public job
ledger even when the authenticated private rows change. -/
theorem originalCCZForestSlotTransport_trans
    {v d ambient lam : ℕ} {C : TargetCircuit} (R T U : NativeCCZRun v d ambient)
    (hRT : R.jobs = T.jobs) (hTU : T.jobs = U.jobs) (a : R.OriginalCCZForestSlot lam C) :
    T.originalCCZForestSlotTransport U hTU (R.originalCCZForestSlotTransport T hRT a) =
      R.originalCCZForestSlotTransport U (hRT.trans hTU) a := by
  cases a with
  | inl a => rfl
  | inr a => rfl

/-- At ledger zero every physical packet is occupied. The particular
future public members therefore have no effect on this pad chart. -/
def originalCCZForestStartOccupiedEquiv
    {v d ambient lam : ℕ} {C : TargetCircuit} (R T : NativeCCZRun v d ambient)
    (hJobs : R.jobs = T.jobs) (membersR : cvqcPrivate2_Roots R → CCZPublicMembers d) (membersT : cvqcPrivate2_Roots T → CCZPublicMembers d) :
    R.originalCCZForestSlots lam C 0 membersR ≃ T.originalCCZForestSlots lam C 0 membersT :=
  (R.originalCCZForestSlotTransport T hJobs).subtypeEquiv fun a => by
    rw [R.originalCCZForestSlots_zero,T.originalCCZForestSlots_zero]
    rfl

/-- Specializing the actual forest transport to zero leaves the
unopened member choices free while preserving the physical pure ket. -/
theorem originalCCZForestPureKet_transport_start
    {v d ambient lam : ℕ} {C : TargetCircuit} (R T : NativeCCZRun v d ambient)
    (B : TargetAcceptedLayout v d ambient lam C)
    (hR : R.jobs = protocolPreparationJobs lam C) (hT : T.jobs = protocolPreparationJobs lam C)
    (geometry : R.SuffixGeometryOn T 0)
    (membersR : cvqcPrivate2_Roots R → CCZPublicMembers d) (membersT : cvqcPrivate2_Roots T → CCZPublicMembers d) (gates reports : ℕ)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports)
    (clear : cvqcPrivate2_Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
    (pad : R.originalCCZForestSlots lam C 0 membersR → Pad (Positions v))
    (order : TargetCCZIndex lam C → Fin 3 → Bool)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
    (retired : cvqcPrivate2_Roots R → QState ambient) (blank : QState ambient) :
    let e := R.originalCCZRootIndexEquiv T (hR.trans hT.symm)
    let occupied := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T (hR.trans hT.symm) membersR membersT
    R.originalCCZForestPureKet B hR 0 membersR gates reports slots clear (occupiedPadValue pad) order fresh retired blank =
      T.originalCCZForestPureKet B hT 0 membersT gates reports slots
        (clear ∘ e.symm) (occupiedPadValue (pad ∘ occupied.symm)) order fresh (retired ∘ e.symm) blank := by
  intro e occupied
  let slot := R.originalCCZForestSlotTransport (lam := lam) (C := C) T (hR.trans hT.symm)
  have hPad : occupiedPadValue (pad ∘ occupied.symm) = occupiedPadValue pad ∘ slot.symm := by
    funext a
    let b : T.originalCCZForestSlots lam C 0 membersT := ⟨a,by rw [T.originalCCZForestSlots_zero]; trivial⟩
    have hb := occupiedPadValue_at (pad ∘ occupied.symm) b
    have ha := occupiedPadValue_at pad (occupied.symm b)
    exact hb.trans ha.symm
  have hGeometry : R.SuffixGeometryOn T (0*cczDistillationNodeRounds) := by simpa only [zero_mul] using geometry
  refine (R.originalCCZForestPureKet_transport T B hR hT hGeometry membersR gates reports slots clear
    (occupiedPadValue pad) order fresh retired blank).trans ?_
  rw [← hPad]
  exact T.originalCCZForestPureKet_startMembers B hT (membersR ∘ e.symm) membersT gates reports slots
    (clear ∘ e.symm) (occupiedPadValue (pad ∘ occupied.symm)) order fresh (retired ∘ e.symm) blank

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

namespace QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TrapCode Distillation CCZInjection
open scoped Classical Matrix

noncomputable section

private abbrev cvqcPrivate2_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length

/-- Reindex the same authentic zero-pad witnesses on a common original
packet ledger. Future member choices do not change the occupied word. -/
def atStartOn {v d ambient lam : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {R T : NativeCCZRun v d ambient} {membersT : cvqcPrivate2_Roots T → CCZPublicMembers d}
    (L : OriginalCCZPhysicalBoundaryFamily T membersT 0 Vfy x start gates reports split tracks lam C)
    (hJobs : R.jobs = T.jobs) (membersR : cvqcPrivate2_Roots R → CCZPublicMembers d) :
    OriginalCCZPhysicalBoundaryFamily R membersR 0 Vfy x start gates reports split tracks lam C := by
  let e := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs membersR membersT
  refine ⟨hJobs.trans L.originalJobs,fun p => L.witness (p ∘ e.symm),fun p => L.fresh (p ∘ e.symm),
    fun _ _ _ h => (Nat.not_lt_zero _ h).elim,?_⟩
  intro p a
  let W := L.witness (p ∘ e.symm)
  have h := L.pad (p ∘ e.symm) (e a)
  change W.physicalPad (L.fresh (p ∘ e.symm))
    (T.originalCCZForestSlotTransport W.run (L.originalJobs.trans W.jobs.symm)
      (R.originalCCZForestSlotTransport T hJobs a.val)) = p (e.symm (e a)) at h
  rw [R.originalCCZForestSlotTransport_trans T W.run, e.symm_apply_apply] at h
  exact h

theorem atStartOn_witness {v d ambient lam : ℕ} {C : TargetCircuit} {Vfy : ClassicalVerifier} {x : Str}
    {start gates reports : ℕ} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {R T : NativeCCZRun v d ambient} {membersT : cvqcPrivate2_Roots T → CCZPublicMembers d}
    (L : OriginalCCZPhysicalBoundaryFamily T membersT 0 Vfy x start gates reports split tracks lam C)
    (hJobs : R.jobs = T.jobs) (membersR : cvqcPrivate2_Roots R → CCZPublicMembers d)
    (p : R.originalCCZForestSlots lam C 0 membersR → Pad (Positions v)) :
    (L.atStartOn hJobs membersR).witness p =
      L.witness (p ∘ (R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs membersR membersT).symm) := rfl

end

end QSampVerif.TriorthogonalCCZ.OriginalCCZPhysicalBoundaryFamily

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ TrapCode Distillation CCZInjection FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate2_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate2_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate2_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate2_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate2_Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (cvqcPrivate2_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate2_Layout (lam : ℕ) (C : TargetCircuit) (ambient : ℕ) :=
  TargetAcceptedLayout (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
variable {orders ordersG : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate2_Slots lam C}

private abbrev cvqcPrivate2_Factor := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots

variable (F : cvqcPrivate2_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (lam := lam) (C := C) (P := P) (bank := bank) (retained := retained)
  (offset := offset) (orders := orders) (slots := slots))
variable (G : cvqcPrivate2_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (lam := lam) (C := C) (P := P) (bank := bank) (retained := retained)
  (offset := offset) (orders := ordersG) (slots := slots))

/-- The original selected bank has one entry per public job, even
when those entries retain different authenticated key bytes. -/
theorem OriginalGraphFourStartFactor.rosterLength :
    F.boundary.run.roster.length = (cvqcPrivate2_Jobs lam C).length := by
  rw [← F.boundary.roster]
  simp only [TargetAcceptedLayout.roster,preparationSelectedRosterBank,List.length_map,List.length_range]

def OriginalGraphFourStartFactor.commonStartRun : NativeCCZRun (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (Pprep lam C).n :=
  F.boundary.run.withSecrets G.boundary.run.π G.boundary.run.orders
    (G.boundary.run.orderLength.trans (G.rosterLength.trans F.rosterLength.symm))

theorem OriginalGraphFourStartFactor.commonStartGeometry (hPlace : F.boundary.layout.place = G.boundary.layout.place) :
    (F.commonStartRun G).SuffixGeometryEq G.boundary.run :=
  NativeCCZRun.SuffixGeometryEq.of_fullOrder (F.boundary.jobs.trans G.boundary.jobs.symm) rfl rfl
    (F.boundary.layout.originalCCZRootPlaces_eq G.boundary.layout F.boundary.run G.boundary.run
      F.boundary.jobs G.boundary.jobs F.boundary.roster G.boundary.roster hPlace)

/-- Every actual zero-pad witness of the cell retains its private code
and order on the common public root chart. -/
def OriginalGraphFourStartFactor.commonStartFamily
    (hPlace : F.boundary.layout.place = G.boundary.layout.place)
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      G.boundary.run G.boundary.layout.place ordersG slots G.boundary.member 0)
    (hFamily : A.family = G.pads) :
    OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      (F.commonStartRun G) F.boundary.layout.place ordersG slots F.boundary.member 0 := by
  let R := F.commonStartRun G
  let T := G.boundary.run
  let hJobs : R.jobs = T.jobs := F.boundary.jobs.trans G.boundary.jobs.symm
  let E := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs F.boundary.member G.boundary.member
  let family := A.family.atStartOn hJobs F.boundary.member
  have hPlaceAt (p) : (A.family.witness p).layout.place = F.boundary.layout.place :=
    (A.data p).place_eq.trans hPlace.symm
  have hPermAt (p) : R.π = (A.family.witness p).run.π := by
    have h := (G.geometry p).perm
    rw [← hFamily] at h
    exact h
  have hGeometryAt (p) : R.SuffixGeometryEq (A.family.witness p).run := by
    let W := A.family.witness p
    exact NativeCCZRun.SuffixGeometryEq.of_fullOrder (F.boundary.jobs.trans W.jobs.symm) (hPermAt p) (A.order p).symm
      (F.boundary.layout.originalCCZRootPlaces_eq W.layout F.boundary.run W.run F.boundary.jobs W.jobs
        F.boundary.roster W.roster (hPlaceAt p).symm)
  refine ⟨family,fun p => (hGeometryAt (p ∘ E.symm)).on _,?_,fun p => A.tape (p ∘ E.symm),
    fun p q => A.fixedTape (p ∘ E.symm) (q ∘ E.symm),fun p => A.order (p ∘ E.symm)⟩
  intro p
  exact hPlace.symm ▸ A.data (p ∘ E.symm)

/-- A common-ledger zero family reads the same actual native suffix,
with the normalized input carried by the original occupied-slot
equivalence. -/
theorem originalForestActualReadOn_startRebase
    (R T : NativeCCZRun (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (Pprep lam C).n)
    (placeR placeT : PreparedRosterAddress (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (cvqcPrivate2_Jobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate2_Slots lam C)
    (membersR : cvqcPrivate2_Roots R → CCZPublicMembers (cvqcPrivate2_D lam C)) (membersT : cvqcPrivate2_Roots T → CCZPublicMembers (cvqcPrivate2_D lam C))
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      R placeR orders slots membersR 0)
    (B : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      T placeT orders slots membersT 0)
    (hFamily : A.family = B.family.atStartOn (A.family.originalJobs.trans B.family.originalJobs.symm) membersR)
    (geometry : R.SuffixGeometryOn T 0)
    (K : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
    (clear : cvqcPrivate2_Roots R → MagicSource (cvqcPrivate2_D lam C) → RegisterBasis (cvqcPrivate2_V lam C) 3 → ℂ)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate2_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate2_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    let e := R.originalCCZRootIndexEquiv T (A.family.originalJobs.trans B.family.originalJobs.symm)
    originalForestActualReadOn 0 membersR (some A) K clear fresh retired blank =
      originalForestActualReadOn 0 membersT (some B) K (clear ∘ e.symm) fresh (retired ∘ e.symm) blank := by
  intro e
  let st := beforeCCZ.rounds (commonInput lam C)
  let left := R.originalCCZForestSlots lam C 0 membersR → Pad (Positions (cvqcPrivate2_V lam C))
  let right := T.originalCCZForestSlots lam C 0 membersT → Pad (Positions (cvqcPrivate2_V lam C))
  let occupied := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T
    (A.family.originalJobs.trans B.family.originalJobs.symm) membersR membersT
  let pads : left ≃ right := Equiv.arrowCongr occupied (Equiv.refl _)
  let : Fintype left := Fintype.ofFinite _
  let : Fintype right := Fintype.ofFinite _
  let effect (W : OriginalCCZBoundaryRealization (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (Pprep lam C).n lam C Vfy
      (commonInput lam C) st (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) 0 split tracks)
      (ψ : QState (Pprep lam C).n) :=
    nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) st
      (prior.rounds (commonInput lam C)-st+(targetReadRounds lam C).length) W.prior (amplitudeDensity (K *ᵥ ψ))
  let readL (p : left) :=
    effect (A.family.witness p) (R.originalCCZForestPureKet (A.family.witness p).layout A.family.originalJobs 0 membersR
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear (occupiedPadValue p) orders fresh retired blank)
  let readR (p : right) :=
    effect (B.family.witness p) (T.originalCCZForestPureKet (B.family.witness p).layout B.family.originalJobs 0 membersT
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots (clear ∘ e.symm) (occupiedPadValue p)
      orders fresh (retired ∘ e.symm) blank)
  have hRead (p : left) : readL p = readR (pads p) := by
    have hWitness : A.family.witness p = B.family.witness (pads p) := by
      rw [hFamily]
      rfl
    simp only [readL,readR,hWitness]
    exact congrArg (effect (B.family.witness (pads p)))
      (R.originalCCZForestPureKet_transport_start T (B.family.witness (pads p)).layout
        A.family.originalJobs B.family.originalJobs geometry membersR membersT
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots clear p orders fresh retired blank)
  change (Fintype.card left : ℂ)⁻¹ • (∑ p : left, readL p) =
    (Fintype.card right : ℂ)⁻¹ • (∑ p : right, readR p)
  rw [Fintype.card_congr pads]
  exact congrArg (fun x : Qubits (compiledTargetCircuit lam C).outW.length → ℂ =>
    (Fintype.card right : ℂ)⁻¹ • x)
    ((Finset.sum_congr rfl (fun p _ => hRead p)).trans (pads.sum_comp readR))


/-- The actual graph start read is exactly the normalized read on the
common zero ledger, using the genuine private code, order and target
order of this cell. -/
theorem OriginalGraphFourStartFactor.read_eq_commonStart
    (hPlace : F.boundary.layout.place = G.boundary.layout.place) (hDepth : 0 < cvqcPrivate2_D lam C)
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      G.boundary.run G.boundary.layout.place ordersG slots G.boundary.member 0)
    (hFamily : A.family = G.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    let R := F.commonStartRun G
    let e := R.originalCCZRootIndexEquiv G.boundary.run (F.boundary.jobs.trans G.boundary.jobs.symm)
    G.read hDepth =
      originalForestActualReadOn (R := R) (place := F.boundary.layout.place) (orders := ordersG) (slots := slots)
        0 F.boundary.member (some (F.commonStartFamily G hPlace A hFamily))
        G.outer (G.clear ∘ e) (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth) := by
  intro R e
  let B := F.commonStartFamily G hPlace A hFamily
  have hMap : B.family = A.family.atStartOn (B.family.originalJobs.trans A.family.originalJobs.symm) F.boundary.member := rfl
  have hCharts := F.startCharts_eq_of_place G hDepth hPlace
  have hClear : (G.clear ∘ e) ∘ e.symm = G.clear :=
    funext fun j => congrArg G.clear (e.apply_symm_apply j)
  have hRebase := originalForestActualReadOn_startRebase R G.boundary.run F.boundary.layout.place G.boundary.layout.place
    ordersG slots F.boundary.member G.boundary.member B A hMap ((F.commonStartGeometry G hPlace).on 0)
    G.outer (G.clear ∘ e) (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  dsimp only at hRebase
  rw [hClear] at hRebase
  have hChartRead := congrArg₂ (fun fresh blank =>
    originalForestActualReadOn (R := G.boundary.run) (place := G.boundary.layout.place) (orders := ordersG)
      (slots := slots) 0 G.boundary.member (some A) G.outer G.clear fresh (fun _ _ => 1) blank)
    hCharts.1.symm hCharts.2.symm
  exact (G.read_eq_actualOn hDepth A hFamily hFinal).trans (hChartRead.trans hRebase.symm)

/-- At the original empty ledger, the common public transcript can
carry the same initial operator and member into the later fold. -/
theorem OriginalGraphFourStartFactor.read_eq_commonStartRead
    {context seed : Str → Str}
    (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
    (hPlace : F.boundary.layout.place = G.boundary.layout.place) (hDepth : 0 < cvqcPrivate2_D lam C)
    (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      G.boundary.run G.boundary.layout.place ordersG slots G.boundary.member 0)
    (hFamily : A.family = G.pads)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (initial : Transcript)
    (leaf : cvqcPrivate2_Roots (F.commonStartRun G) → Fin (14^cvqcPrivate2_D lam C) → Bool)
    (H : Type) (base : H → cvqcPrivate2_Roots (F.commonStartRun G) → MagicSource (cvqcPrivate2_D lam C) → RegisterBasis (cvqcPrivate2_V lam C) 3 → ℂ)
    (fallback : RegisterBasis (cvqcPrivate2_V lam C) 3 → ℂ) (h : H) :
    let R := F.commonStartRun G
    let e := R.originalCCZRootIndexEquiv G.boundary.run (F.boundary.jobs.trans G.boundary.jobs.symm)
    let state : R.OriginalCCZForestVisibleState P := ⟨initial,F.boundary.member,fun _ _ => 1,G.outer⟩
    base h = G.clear ∘ e →
    G.read hDepth =
      originalForestActualRead (R := R) (place := F.boundary.layout.place) (orders := ordersG) (slots := slots)
        spec leaf state (some (F.commonStartFamily G hPlace A hFamily))
        (F.startFresh hDepth) (F.startBlank hDepth) H base fallback 0 () h := by
  intro R e state hBase
  rw [F.read_eq_commonStart G hPlace hDepth A hFamily hFinal]
  change _ = originalForestActualReadOn (R := R) 0 F.boundary.member (some (F.commonStartFamily G hPlace A hFamily))
    G.outer (base h) (F.startFresh hDepth) (fun _ _ => 1) (F.startBlank hDepth)
  rw [hBase]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledStarts


set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate3_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate3_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate3_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate3_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate3_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate3_Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate3_Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev cvqcPrivate3_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate3_Slots lam C}

private abbrev cvqcPrivate3_Factor (orders : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots

variable (anchor : cvqcPrivate3_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset)
  (slots := slots) orders)

private abbrev cvqcPrivate3_run := anchor.boundary.run
private abbrev cvqcPrivate3_placed := anchor.boundary.layout
private abbrev cvqcPrivate3_jobs := anchor.boundary.jobs
private abbrev cvqcPrivate3_length := anchor.rosterLength.symm
private abbrev cvqcPrivate3_state := anchor.splitState

variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : cvqcPrivate3_Roots (cvqcPrivate3_run anchor) → Fin (14^cvqcPrivate3_D lam C) → Bool)
variable (fallback : RegisterBasis (cvqcPrivate3_V lam C) 3 → ℂ)
variable (H : cvqcPrivate3_Code (cvqcPrivate3_V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → cvqcPrivate3_Clear (cvqcPrivate3_run anchor)) (weight : ∀ π, H π → ℝ)
variable (π : cvqcPrivate3_Code (cvqcPrivate3_V lam C)) (a : cvqcPrivate3_Control (cvqcPrivate3_run anchor)) (s : cvqcPrivate3_Target lam C)

private abbrev cvqcPrivate3_keyRun := originalForestCoupledRun (cvqcPrivate3_run anchor) (cvqcPrivate3_jobs anchor) (cvqcPrivate3_length anchor) other π a s
private abbrev cvqcPrivate3_keyState := originalForestCoupledInitial (cvqcPrivate3_run anchor) (cvqcPrivate3_jobs anchor) (cvqcPrivate3_length anchor) other (cvqcPrivate3_state anchor) π a s
private abbrev cvqcPrivate3_keyFamily := OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  (cvqcPrivate3_keyRun anchor other π a s) (cvqcPrivate3_placed anchor).place (fun i g => s (i,g)) slots (cvqcPrivate3_keyState anchor other π a s).member 0

/-- A live selected original Four start, with its actual private tape
and normalized clear input attached to the common visible geometry. -/
structure OriginalForestCoupledPhysicalStart (clear : cvqcPrivate3_Clear (cvqcPrivate3_run anchor)) where
  factor : cvqcPrivate3_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset)
    (slots := slots) (fun i g => s (i,g))
  actual : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
    factor.boundary.run factor.boundary.layout.place (fun i g => s (i,g)) slots factor.boundary.member 0
  genuine : actual.family = factor.pads
  place_eq : (cvqcPrivate3_placed anchor).place = factor.boundary.layout.place
  outer_eq : factor.outer = anchor.outer
  code_eq : factor.boundary.run.π = π
  orders_eq : factor.boundary.run.orders = originalForestCommonOrderWord (cvqcPrivate3_run anchor) (cvqcPrivate3_jobs anchor) s other a
  clear_eq : clear = factor.clear ∘ (cvqcPrivate3_run anchor).originalCCZRootIndexEquiv factor.boundary.run
    ((cvqcPrivate3_jobs anchor).trans factor.boundary.jobs.symm)

variable {anchor other π a s}
variable {clear : cvqcPrivate3_Clear (cvqcPrivate3_run anchor)}
variable (row : OriginalForestCoupledPhysicalStart anchor other π a s clear)

private theorem OriginalForestCoupledPhysicalStart.cvqcPrivate3_geometry :
    (cvqcPrivate3_keyRun anchor other π a s).SuffixGeometryEq row.factor.boundary.run :=
  NativeCCZRun.SuffixGeometryEq.of_fullOrder ((cvqcPrivate3_jobs anchor).trans row.factor.boundary.jobs.symm)
    row.code_eq.symm row.orders_eq.symm
    ((cvqcPrivate3_placed anchor).originalCCZRootPlaces_eq row.factor.boundary.layout (cvqcPrivate3_run anchor) row.factor.boundary.run
      (cvqcPrivate3_jobs anchor) row.factor.boundary.jobs anchor.boundary.roster row.factor.boundary.roster row.place_eq)

/-- Place the genuine zero-pad family on the common public run while
retaining its witness, tape, and target order for every pad. -/
def OriginalForestCoupledPhysicalStart.family : cvqcPrivate3_keyFamily anchor other π a s := by
  let R := cvqcPrivate3_keyRun anchor other π a s
  let T := row.factor.boundary.run
  let member := (cvqcPrivate3_keyState anchor other π a s).member
  let hJobs : R.jobs = T.jobs := (cvqcPrivate3_jobs anchor).trans row.factor.boundary.jobs.symm
  let E := R.originalCCZForestStartOccupiedEquiv (lam := lam) (C := C) T hJobs member row.factor.boundary.member
  let family := row.actual.family.atStartOn hJobs member
  have hPlace (p) : (row.actual.family.witness p).layout.place = (cvqcPrivate3_placed anchor).place :=
    (row.actual.data p).place_eq.trans row.place_eq.symm
  have hPerm (p) : R.π = (row.actual.family.witness p).run.π := by
    have h := (row.factor.geometry p).perm
    rw [← row.genuine] at h
    exact row.code_eq.symm.trans h
  have hOrders (p) : (row.actual.family.witness p).run.orders = R.orders :=
    (row.actual.order p).trans row.orders_eq
  have hGeo (p) : R.SuffixGeometryEq (row.actual.family.witness p).run := by
    let W := row.actual.family.witness p
    exact NativeCCZRun.SuffixGeometryEq.of_fullOrder ((cvqcPrivate3_jobs anchor).trans W.jobs.symm) (hPerm p) (hOrders p).symm
      ((cvqcPrivate3_placed anchor).originalCCZRootPlaces_eq W.layout (cvqcPrivate3_run anchor) W.run (cvqcPrivate3_jobs anchor) W.jobs
        anchor.boundary.roster W.roster (hPlace p).symm)
  exact ⟨family,fun p => (hGeo (p ∘ E.symm)).on _,fun p => row.place_eq.symm ▸ row.actual.data (p ∘ E.symm),
    fun p => row.actual.tape (p ∘ E.symm),fun p q => row.actual.fixedTape (p ∘ E.symm) (q ∘ E.symm),
    fun p => hOrders (p ∘ E.symm)⟩

/-- The common startup read agrees pointwise with the normalized actual
Four suffix of the selected live row. -/
theorem OriginalForestCoupledPhysicalStart.read_eq
    (hDepth : 0 < cvqcPrivate3_D lam C)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    originalForestActualReadOn 0 (cvqcPrivate3_keyState anchor other π a s).member (some row.family) anchor.outer clear
      (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) = row.factor.read hDepth := by
  let R := cvqcPrivate3_keyRun anchor other π a s
  let T := row.factor.boundary.run
  let e := (cvqcPrivate3_run anchor).originalCCZRootIndexEquiv T ((cvqcPrivate3_jobs anchor).trans row.factor.boundary.jobs.symm)
  have hClear : clear ∘ e.symm = row.factor.clear :=
    (congrArg (fun f : cvqcPrivate3_Clear (cvqcPrivate3_run anchor) => f ∘ e.symm) row.clear_eq).trans
      (funext fun j => congrArg row.factor.clear (e.apply_symm_apply j))
  have hCharts := anchor.startCharts_eq_of_place row.factor hDepth row.place_eq
  have hMap : row.family.family = row.actual.family.atStartOn
      (row.family.family.originalJobs.trans row.actual.family.originalJobs.symm) (cvqcPrivate3_keyState anchor other π a s).member := rfl
  have hRead := originalForestActualReadOn_startRebase R T (cvqcPrivate3_placed anchor).place row.factor.boundary.layout.place
    (fun i g => s (i,g)) slots (cvqcPrivate3_keyState anchor other π a s).member row.factor.boundary.member row.family row.actual
    hMap (row.cvqcPrivate3_geometry.on 0) anchor.outer clear (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth)
  change _ = originalForestActualReadOn 0 row.factor.boundary.member (some row.actual)
    anchor.outer (clear ∘ e.symm) (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) at hRead
  have hOut :
      originalForestActualReadOn 0 row.factor.boundary.member (some row.actual)
        anchor.outer (clear ∘ e.symm) (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) =
      originalForestActualReadOn 0 row.factor.boundary.member (some row.actual)
        row.factor.outer row.factor.clear (row.factor.startFresh hDepth) (fun _ _ => 1) (row.factor.startBlank hDepth) := by
    rw [hClear,hCharts.1,hCharts.2,row.outer_eq]
  exact hRead.trans (hOut.trans (row.factor.read_eq_actualOn hDepth row.actual row.genuine hFinal).symm)

variable (anchor other π a s)

/-- At each original private key and common label either the actual
Four row is selected or the physical contribution is zero. -/
abbrev OriginalForestCoupledPhysicalStarts :=
  ∀ π : cvqcPrivate3_Code (cvqcPrivate3_V lam C), ∀ a : cvqcPrivate3_Control (cvqcPrivate3_run anchor), ∀ s : cvqcPrivate3_Target lam C, ∀ h : H π,
    Option (OriginalForestCoupledPhysicalStart anchor other π a s (base π h))

variable (rowAt : OriginalForestCoupledPhysicalStarts anchor other H base)

/-- Carry the optional genuine physical pad families into the common
chronological forest fold. -/
def originalForestCoupledPhysicalFamilies :
    OriginalForestCoupledFamilies (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
      (cvqcPrivate3_run anchor) (cvqcPrivate3_jobs anchor) (cvqcPrivate3_length anchor) other (cvqcPrivate3_placed anchor).place slots (cvqcPrivate3_state anchor) H :=
  fun π a s h => (rowAt π a s h).map OriginalForestCoupledPhysicalStart.family

/-- The actual optional Four reader on the common row labels. -/
def originalForestCoupledPhysicalRead (hDepth : 0 < cvqcPrivate3_D lam C) (o : cvqcPrivate3_Output lam C) : ℂ :=
  (Fintype.card (cvqcPrivate3_Target lam C) : ℂ)⁻¹ * ∑ s : cvqcPrivate3_Target lam C,
    (Fintype.card (cvqcPrivate3_Code (cvqcPrivate3_V lam C)) : ℂ)⁻¹ * ∑ π : cvqcPrivate3_Code (cvqcPrivate3_V lam C),
      (Fintype.card (cvqcPrivate3_Control (cvqcPrivate3_run anchor)) : ℂ)⁻¹ * ∑ a : cvqcPrivate3_Control (cvqcPrivate3_run anchor),
        ∑ h : H π, (weight π h : ℂ) * (rowAt π a s h).elim 0 (fun row => row.factor.read hDepth o)

omit [∀ π : cvqcPrivate3_Code (cvqcPrivate3_V lam C), Fintype (H π)] in
theorem originalForestCoupledPhysicalFamilies_read
    (hDepth : 0 < cvqcPrivate3_D lam C)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length)
    (h : H π) :
    originalForestActualRead (R := cvqcPrivate3_keyRun anchor other π a s) (place := (cvqcPrivate3_placed anchor).place)
      (orders := fun i g => s (i,g)) (slots := slots) spec leaf (cvqcPrivate3_keyState anchor other π a s)
      (originalForestCoupledPhysicalFamilies anchor other H base rowAt π a s h)
      (anchor.startFresh hDepth) (anchor.startBlank hDepth) (H π) (base π) fallback 0 () h =
        (rowAt π a s h).elim 0 (fun row => row.factor.read hDepth) := by
  change originalForestActualReadOn 0 (cvqcPrivate3_keyState anchor other π a s).member ((rowAt π a s h).map OriginalForestCoupledPhysicalStart.family)
    anchor.outer (base π h) (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) = _
  cases rowAt π a s h with
  | none => rfl
  | some row => exact row.read_eq hDepth hFinal

/-- The joint key mean of the real chronological reader is exactly
the weighted average of the optional actual graph Four starts. -/
theorem originalForestCoupledPhysicalRead_eq
    (hDepth : 0 < cvqcPrivate3_D lam C)
    (hFinal : Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length) :
    originalForestCoupledRead (cvqcPrivate3_run anchor) (cvqcPrivate3_jobs anchor) (cvqcPrivate3_length anchor) other (cvqcPrivate3_placed anchor).place slots spec leaf (cvqcPrivate3_state anchor)
      (anchor.startFresh hDepth) (anchor.startBlank hDepth) fallback H base weight
      (originalForestCoupledPhysicalFamilies anchor other H base rowAt) =
        originalForestCoupledPhysicalRead anchor other H base weight rowAt hDepth := by
  funext o
  unfold originalForestCoupledRead originalForestCoupledMean originalForestCoupledKeyRead originalForestCoupledPhysicalRead
  simp only [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast,Complex.ofReal_sum]
  apply congrArg (fun x : ℂ => (Fintype.card (cvqcPrivate3_Target lam C) : ℂ)⁻¹ * x)
  refine Finset.sum_congr rfl fun s _ => congrArg (fun x : ℂ => (Fintype.card (cvqcPrivate3_Code (cvqcPrivate3_V lam C)) : ℂ)⁻¹ * x) ?_
  refine Finset.sum_congr rfl fun π _ => congrArg (fun x : ℂ => (Fintype.card (cvqcPrivate3_Control (cvqcPrivate3_run anchor)) : ℂ)⁻¹ * x) ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun h _ => congrArg (fun x : ℂ => (weight π h : ℂ) * x) ?_
  have hRead := congrArg (fun read : cvqcPrivate3_Output lam C → ℂ => read o)
    (originalForestCoupledPhysicalFamilies_read anchor other spec leaf fallback H base π a s rowAt hDepth hFinal h)
  have hEval : ((rowAt π a s h).elim 0 (fun row => row.factor.read hDepth)) o =
      (rowAt π a s h).elim 0 (fun row => row.factor.read hDepth o) := by
    cases rowAt π a s h <;> rfl
  rw [← hEval,← hRead]
  exact (originalForestActualReadOn_positive (R := cvqcPrivate3_keyRun anchor other π a s) (place := (cvqcPrivate3_placed anchor).place)
    (orders := fun i g => s (i,g)) (slots := slots) 0 (cvqcPrivate3_keyState anchor other π a s).member
    (originalForestCoupledPhysicalFamilies anchor other H base rowAt π a s h) anchor.outer (base π h)
    (anchor.startFresh hDepth) (fun _ _ => 1) (anchor.startBlank hDepth) o).2.symm

/-- The chosen original fresh coordinates extend the actual initial
layout to the common forest chart. -/
abbrev OriginalGraphFourStartFactor.startForestChart (hDepth : 0 < cvqcPrivate3_D lam C) :=
  (cvqcPrivate3_run anchor).targetOriginalCCZForestPlace (cvqcPrivate3_placed anchor) (cvqcPrivate3_jobs anchor) anchor.boundary.roster hDepth anchor.boundary.seed

/-- The prepared initial exterior is constant on all live coordinates
of the actual common forest. -/
theorem OriginalGraphFourStartFactor.startBlank_supportedOn (hDepth : 0 < cvqcPrivate3_D lam C) :
    SupportedAwayFrom (Set.range ((cvqcPrivate3_run anchor).originalCCZForestPlaceOn (anchor.startForestChart hDepth)
      ((cvqcPrivate3_run anchor).originalCCZForestSlots lam C 0 (cvqcPrivate3_state anchor).member))) (anchor.startBlank hDepth) := by
  let chart := (cvqcPrivate3_run anchor).originalCCZForestPlaceOn (anchor.startForestChart hDepth)
    ((cvqcPrivate3_run anchor).originalCCZForestSlots lam C 0 (cvqcPrivate3_state anchor).member)
  intro x y h
  have hOutside : (ambientPacketBasis chart x).2 = (ambientPacketBasis chart y).2 := by
    funext w
    rw [ambientPacketBasis_unused,ambientPacketBasis_unused]
    exact h w.val w.2
  change (if (ambientPacketBasis chart x).2 = _ then (1 : ℂ) else 0) =
    (if (ambientPacketBasis chart y).2 = _ then (1 : ℂ) else 0)
  rw [hOutside]

/-- There are no retired factors at the initial visible cut. Its
budget is the actual decorated Four reference charge. -/
theorem OriginalGraphFourStartFactor.startVisibleBudget_eq (hDepth : 0 < cvqcPrivate3_D lam C) :
    (cvqcPrivate3_run anchor).originalCCZForestVisibleBudget P (anchor.startForestChart hDepth) 0
      (cvqcPrivate3_state anchor) (anchor.startBlank hDepth) = refMass (anchor.startReference hDepth) anchor.outer := by
  let chart := (cvqcPrivate3_run anchor).originalCCZForestPlaceOn (anchor.startForestChart hDepth)
    ((cvqcPrivate3_run anchor).originalCCZForestSlots lam C 0 (cvqcPrivate3_state anchor).member)
  have hExterior : (cvqcPrivate3_run anchor).originalCCZForestExterior chart (cvqcPrivate3_state anchor).retired (anchor.startBlank hDepth) =
      (fun z : AmbientPacketReference chart => if z = (fun _ => false) then 1 else 0) := by
    funext z
    simp only [originalCCZForestExterior, OriginalGraphFourStartFactor.splitState, Finset.prod_const_one, one_mul]
    change (if (ambientPacketBasis chart ((ambientPacketBasis chart).symm (0,z))).2 = _ then (1 : ℂ) else 0) = _
    rw [Equiv.apply_symm_apply]
    rfl
  unfold originalCCZForestVisibleBudget
  change refMass ((cvqcPrivate3_run anchor).originalCCZForestReference chart (cvqcPrivate3_state anchor).retired (anchor.startBlank hDepth))
    anchor.outer = _
  unfold originalCCZForestReference
  rw [hExterior]
  rfl

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCentered


set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate4_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate4_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate4_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate4_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate4_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate4_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate4_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate4_Slots lam C}
variable (anchor : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) lam C P bank retained offset orders slots)
variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
private abbrev cvqcPrivate4_run := anchor.boundary.run
variable (leaf : cvqcPrivate4_Roots (cvqcPrivate4_run anchor) → Fin (14^cvqcPrivate4_D lam C) → Bool)
variable (fallback : RegisterBasis (cvqcPrivate4_V lam C) 3 → ℂ)
variable (H : cvqcPrivate4_Code (cvqcPrivate4_V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → cvqcPrivate4_Clear (cvqcPrivate4_run anchor)) (weight : ∀ π, H π → ℝ)
variable (rowAt : OriginalForestCoupledPhysicalStarts anchor other H base)

/-- The original verified forest bound on a common visible table of
optional physical Four starts with a subprobability of startup labels. -/
def OriginalForestPhysicalCenteredSpec (M : ℕ) (h : ℝ) : Prop :=
  let R := cvqcPrivate4_run anchor
  Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length →
  0 < (targetReadRounds lam C).length →
  (∀ π, (∀ b, 0 ≤ weight π b) ∧ ∑ b, weight π b ≤ 1) →
  (∀ π b, (R.withSecrets π R.orders R.orderLength).OriginalCCZForestClearInvariant leaf 0 (base π b)) →
  nativePlainMass fallback = 1 →
  (∀ j : cvqcPrivate4_Roots R, (Finset.univ.filter (fun l => leaf j l = true)).card < 2^cvqcPrivate4_D lam C) →
  (Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (cvqcPrivate4_V lam C)))) →
  R.nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ))
    (originalForestCoupledPhysicalRead anchor other H base weight rowAt spec.depth)) ≤
    2 * nativeFactorizableError 0 M (3^cvqcPrivate4_V lam C) h * refMass (anchor.startReference spec.depth) anchor.outer

/-- Center the original optional startup read on exactly the
decorated Four input reference of the common visible geometry. -/
theorem originalForestCoupledPhysicalRead_centered (M : ℕ) (h : ℝ) :
    OriginalForestPhysicalCenteredSpec anchor other spec leaf fallback H base weight rowAt M h := by
  delta OriginalForestPhysicalCenteredSpec
  intro R hFinal hNonempty hWeight hBase hFallback hLow aux hCount
  let F := originalForestCoupledPhysicalFamilies anchor other H base rowAt
  let B := anchor.boundary.layout
  have hBound := originalForestCoupledTarget_centered R B anchor.boundary.roster anchor.boundary.jobs
     anchor.rosterLength.symm other slots spec leaf anchor.splitState (anchor.startFresh spec.depth)
     (anchor.startBlank spec.depth) fallback H base weight F anchor.boundary.seed rfl M h
  have hResult := hBound anchor.splitState_length anchor.startClock hFinal hNonempty hWeight hBase hFallback hLow
    anchor.startRetired_supported (anchor.startBlank_supported spec.depth) (anchor.startBlank_supportedOn spec.depth) aux hCount
  rw [originalForestCoupledPhysicalRead_eq anchor other spec leaf fallback H base weight rowAt spec.depth hFinal,
    anchor.startVisibleBudget_eq spec.depth] at hResult
  exact hResult

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPhysicalCoupling


set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate5_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate5_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate5_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate5_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate5_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate5_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate5_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate5_Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate5_Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool
private abbrev cvqcPrivate5_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate5_Slots lam C}

private abbrev cvqcPrivate5_Factor (orders : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots

variable (anchor : cvqcPrivate5_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset)
  (slots := slots) orders)

private abbrev cvqcPrivate5_run := anchor.boundary.run

variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (H : cvqcPrivate5_Code (cvqcPrivate5_V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → cvqcPrivate5_Clear (cvqcPrivate5_run anchor))
variable (A : cvqcPrivate5_Code (cvqcPrivate5_V lam C) → Type) [∀ π, Fintype (A π)]

private abbrev cvqcPrivate5_Key := cvqcPrivate5_Control (cvqcPrivate5_run anchor) × cvqcPrivate5_Target lam C
private abbrev cvqcPrivate5_Row (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (i : cvqcPrivate5_Key anchor) (h : H π) :=
  OriginalForestCoupledPhysicalStart anchor other π i.1 i.2 (base π h)

/-- The original row selector at each private key, retaining the actual
accepted startup family and its canonical common clear label. -/
abbrev OriginalForestOptionalPhysicalStarts (label : ∀ π, cvqcPrivate5_Key anchor → A π → H π) :=
  ∀ π i b, Option (cvqcPrivate5_Row anchor other H base π i (label π i b))

variable (label : ∀ π, cvqcPrivate5_Key anchor → A π → H π)
variable (row : OriginalForestOptionalPhysicalStarts anchor other H base A label)
variable (budget : ∀ π, H π → ℝ) (mass : ∀ π, cvqcPrivate5_Key anchor → A π → ℝ)

private abbrev cvqcPrivate5_Refined (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) := H π × (cvqcPrivate5_Key anchor → Option (A π))
private noncomputable instance cvqcPrivate5_instFintypeRefined (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) : Fintype (cvqcPrivate5_Refined anchor H A π) := by
  classical
  letI : Fintype (cvqcPrivate5_Key anchor) := inferInstanceAs (Fintype (cvqcPrivate5_Control (cvqcPrivate5_run anchor) × cvqcPrivate5_Target lam C))
  letI : DecidableEq (cvqcPrivate5_Key anchor) := Classical.decEq _
  exact @instFintypeProd (H π) (cvqcPrivate5_Key anchor → Option (A π)) (inferInstanceAs (Fintype (H π)))
    (@Pi.instFintype (cvqcPrivate5_Key anchor) (fun _ => Option (A π)) _ _ (fun _ => inferInstanceAs (Fintype (Option (A π)))))

private abbrev cvqcPrivate5_refinedBase (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (x : cvqcPrivate5_Refined anchor H A π) := base π x.1

/-- The genuine weighted output of the optional fine graph rows,
averaged over the uniform original private keys. -/
def originalForestOptionalPhysicalRead (hDepth : 0 < cvqcPrivate5_D lam C) (y : cvqcPrivate5_Output lam C) : ℂ :=
  (Fintype.card (cvqcPrivate5_Target lam C) : ℂ)⁻¹ * ∑ s : cvqcPrivate5_Target lam C,
    (Fintype.card (cvqcPrivate5_Code (cvqcPrivate5_V lam C)) : ℂ)⁻¹ * ∑ π : cvqcPrivate5_Code (cvqcPrivate5_V lam C),
      (Fintype.card (cvqcPrivate5_Control (cvqcPrivate5_run anchor)) : ℂ)⁻¹ * ∑ a : cvqcPrivate5_Control (cvqcPrivate5_run anchor),
        ∑ b : A π, (row π (a,s) b).elim 0 (fun f => (f.factor.weight : ℂ) * f.factor.read hDepth y)

/-- A common mass envelope for each coarse startup label couples the
optional original fine graph rows over all private orders. The exact
output uses the original row weights and reads. -/
theorem originalForestOptionalPhysicalRead_couple
    (hDepth : 0 < cvqcPrivate5_D lam C)
    (hBudget : ∀ π h, 0 ≤ budget π h)
    (hMass : ∀ π i b, 0 ≤ mass π i b)
    (hWeight : ∀ π i b f, row π i b = some f →
      0 ≤ f.factor.weight ∧ f.factor.weight ≤ mass π i b)
    (hSum : ∀ π i h, (∑ b, if label π i b = h then mass π i b else 0) ≤ budget π h) :
    ∃ (joint : ∀ π, cvqcPrivate5_Refined anchor H A π → ℝ)
      (selected : OriginalForestCoupledPhysicalStarts anchor other (cvqcPrivate5_Refined anchor H A) (cvqcPrivate5_refinedBase anchor H base A)),
      (∀ π x, 0 ≤ joint π x) ∧ (∀ π, ∑ x, joint π x = ∑ h, budget π h) ∧
      originalForestOptionalPhysicalRead anchor other H base A label row hDepth =
        originalForestCoupledPhysicalRead anchor other (cvqcPrivate5_Refined anchor H A) (cvqcPrivate5_refinedBase anchor H base A) joint selected hDepth := by
  let Packed (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (i : cvqcPrivate5_Key anchor) := Σ h : H π, cvqcPrivate5_Row anchor other H base π i h
  let pack (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (i : cvqcPrivate5_Key anchor) (b : A π) : Option (Packed π i) :=
    (row π i b).map (Sigma.mk (label π i b))
  let fWeight (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (i : cvqcPrivate5_Key anchor) (f : Packed π i) := f.2.factor.weight
  let output (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (i : cvqcPrivate5_Key anchor) (y : cvqcPrivate5_Output lam C) (f : Packed π i) := f.2.factor.read hDepth y
  have hp (π : cvqcPrivate5_Code (cvqcPrivate5_V lam C)) (i : cvqcPrivate5_Key anchor) (b : A π) (f : Packed π i) (h : pack π i b = some f) :
      0 ≤ fWeight π i f ∧ fWeight π i f ≤ mass π i b := by
    cases hr : row π i b with
    | none => simp only [pack,hr,Option.map_none,reduceCtorEq] at h
    | some t =>
      have hf : (⟨label π i b,t⟩ : Packed π i) = f := Option.some.inj (by simpa only [pack,hr,Option.map_some] using h)
      subst f
      exact hWeight π i b t hr
  choose joint hPos hTotal hRead using fun π =>
    finiteCommonEnvelope_optional (pack π) (label π) (budget π) (mass π) (fWeight π)
      (hBudget π) (hMass π) (hp π) (hSum π)
  let selected : OriginalForestCoupledPhysicalStarts anchor other (cvqcPrivate5_Refined anchor H A) (cvqcPrivate5_refinedBase anchor H base A) :=
    fun π a s x => (x.2 (a,s)).bind fun b =>
      if h : label π (a,s) b = x.1 then
        (row π (a,s) b).map (fun f => cast (congrArg (cvqcPrivate5_Row anchor other H base π (a,s)) h) f)
      else none
  refine ⟨joint,selected,hPos,hTotal,?_⟩
  funext y
  unfold originalForestOptionalPhysicalRead originalForestCoupledPhysicalRead
  refine congrArg ((Fintype.card (cvqcPrivate5_Target lam C) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun s _ => ?_)
  refine congrArg ((Fintype.card (cvqcPrivate5_Code (cvqcPrivate5_V lam C)) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun π _ => ?_)
  refine congrArg ((Fintype.card (cvqcPrivate5_Control (cvqcPrivate5_run anchor)) : ℂ)⁻¹ * ·) (Finset.sum_congr rfl fun a _ => ?_)
  let i : cvqcPrivate5_Key anchor := (a,s)
  let picked (x : cvqcPrivate5_Refined anchor H A π) := (x.2 i).bind (fun b => if label π i b = x.1 then pack π i b else none)
  have hSelected (x : cvqcPrivate5_Refined anchor H A π) :
      (selected π a s x).elim 0 (fun f => f.factor.read hDepth y) = (picked x).elim 0 (output π i y) := by
    cases x with
    | mk h xs =>
      cases hx : xs i with
      | none => simp only [selected,picked,i,hx,Option.bind_none,Option.elim_none]
      | some b =>
        by_cases hb : label π i b = h
        · subst h
          cases hr : row π i b <;> simp [selected,picked,i,hx,hr,pack,output]
        · simp only [selected,picked,i,hx,Option.bind_some,Option.elim_none,if_neg hb,dif_neg hb]
  have hFine (b : A π) :
      (pack π i b).elim 0 (fun f => (fWeight π i f : ℂ) * output π i y f) =
        (row π i b).elim 0 (fun f => (f.factor.weight : ℂ) * f.factor.read hDepth y) := by
    cases hr : row π i b <;> simp only [pack,hr,fWeight,output,Option.map_none,Option.map_some,Option.elim_none,Option.elim_some]
  calc
    _ = ∑ b : A π, (pack π i b).elim 0 (fun f => (fWeight π i f : ℂ) * output π i y f) :=
      Finset.sum_congr rfl (fun b _ => (hFine b).symm)
    _ = ∑ x : cvqcPrivate5_Refined anchor H A π, (joint π x : ℂ) * (picked x).elim 0 (output π i y) :=
      (hRead π i (output π i y)).symm
    _ = _ := Finset.sum_congr rfl (fun x _ => congrArg ((joint π x : ℂ) * ·) (hSelected x).symm)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCoupledClear


set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript
open TriorthogonalCCZ NativeCCZRun TrapCode Distillation CCZInjection CCZGlobalPreparationLayout FourOriginalClearFrontier FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate6_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate6_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate6_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate6_Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (cvqcPrivate6_Jobs lam C)).length → Fin (14^cvqcPrivate6_D lam C) → Bool
private abbrev cvqcPrivate6_Columns (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate6_Jobs lam C).length, Fin ((cvqcPrivate6_Jobs lam C)[j].realCopies (cvqcPrivate6_D lam C)) →
    (Fin ((cvqcPrivate6_Jobs lam C)[j].resourceRows (cvqcPrivate6_V lam C)) → ZMod 2) → ℂ
private abbrev cvqcPrivate6_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate6_Cuts (lam : ℕ) (C : TargetCircuit) := (fourPreparationJobIndices (cvqcPrivate6_Jobs lam C)).length*(fourTreeNodeOrder (cvqcPrivate6_D lam C)).length
private abbrev cvqcPrivate6_AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (cvqcPrivate6_D lam C) (originalRosterWidth (cvqcPrivate6_Jobs lam C) (cvqcPrivate6_V lam C)) (cvqcPrivate6_Cuts lam C) ×
    ((OriginalRosterCCZRows (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (cvqcPrivate6_Jobs lam C) → Bool) × Unit)

variable {lam : ℕ} {C : TargetCircuit}

section Canonical

variable {ambient : ℕ}
variable (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate6_Jobs lam C)
variable (π : Equiv.Perm (Positions (cvqcPrivate6_V lam C))) (columns : cvqcPrivate6_Columns lam C)
variable (fault : cvqcPrivate6_Roots R → Fin (14^cvqcPrivate6_D lam C) → Bool)

private abbrev cvqcPrivate6_codeRun := R.withSecrets π R.orders R.orderLength
private abbrev cvqcPrivate6_magic (v : ℕ) := authenticatedMagicColumn (v := v) (Equiv.refl _) (fun _ => ⟨0,0⟩)

/-- The normalized CCZ clear columns depend on the original graph CCZ
columns, the fixed root bitmap, and the private code. -/
def originalForestCoupledStartClear : cvqcPrivate6_Clear R :=
  fun j => Sum.elim ((cvqcPrivate6_codeRun R π).originalCCZForestStartGraphLeaf hJobs columns fault j) (fun _ => cvqcPrivate6_magic (cvqcPrivate6_V lam C))

/-- Canonical clear startup columns satisfy the initial forest invariant,
including labels at which every physical startup read is absent. -/
theorem originalForestCoupledStartClear_invariant :
    (cvqcPrivate6_codeRun R π).OriginalCCZForestClearInvariant fault 0 (originalForestCoupledStartClear R hJobs π columns fault) := by
  apply (cvqcPrivate6_codeRun R π).originalCCZForestClearInvariant_zero
  intro j l
  let T := cvqcPrivate6_codeRun R π
  let i := T.originalCCZForestStartJobIndex hJobs j
  let a := originalCCZRosterJobIndex (cvqcPrivate6_Jobs lam C) i
  let u := originalCCZClearPacketColumn (cvqcPrivate6_Jobs lam C)[a] (originalCCZRosterJobIndex_kind i) (cvqcPrivate6_V lam C) π
    (columns a (originalCCZRosterLeafIndex (cvqcPrivate6_D lam C) i l))
  change bornWeight (originalGraphCCZColumn_unit u (fault j l)) = 1 ∧
    (fault j l = false → originalGraphCCZColumn_unit u (fault j l) = cvqcPrivate6_magic (cvqcPrivate6_V lam C))
  by_cases h : fault j l = false
  · have hu : originalGraphCCZColumn_unit u (fault j l) = cvqcPrivate6_magic (cvqcPrivate6_V lam C) := if_pos (Or.inl h)
    exact ⟨(congrArg bornWeight hu).trans (authenticatedMagicColumn_weight _ _), fun _ => hu⟩
  · obtain ⟨_,_,ha,_,hi⟩ := originalGraphCCZColumn_normalize_unit u (fault j l) (fun hx => (h hx).elim)
    exact ⟨ha,hi⟩

end Canonical

variable {F G : ClassicalVerifier} {beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (Pprep lam C).n) (hJobs : R.jobs = cvqcPrivate6_Jobs lam C)
variable (π : Equiv.Perm (Positions (cvqcPrivate6_V lam C))) (columns : cvqcPrivate6_Columns lam C)
variable (fault : cvqcPrivate6_Roots R → Fin (14^cvqcPrivate6_D lam C) → Bool)
variable {P : Prover} {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate6_Slots lam C}
variable (row : OriginalGraphFourStartFactor (Vfy := F) (beforeCCZ := beforeCCZ) (prior := prior)
  (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
variable (reference : Str) (bits base sourceRounds : ℕ) (rowColumns : cvqcPrivate6_Columns lam C) (rowFault : cvqcPrivate6_Fault lam C) (weight : ℝ)
variable (outer : Matrix (Qubits P.n) (cvqcPrivate6_AfterFour lam C) ℂ)
variable (q : Path P (G.rounds (commonInput lam C)+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C))

private abbrev cvqcPrivate6_T := row.boundary.run
private abbrev cvqcPrivate6_rowIndex := R.originalCCZRootIndexEquiv (cvqcPrivate6_T row) (hJobs.trans row.boundary.jobs.symm)

/-- In a genuine original Four start, the recorded clear field and
fault bitmap are exactly the fields reconstructed from its graph row. -/
theorem OriginalGraphFourStartFactor.matches_clear
    (hm : row.matches reference bits base sourceRounds rowColumns rowFault weight outer q) :
    row.marked = (fun j => rowFault ((cvqcPrivate6_T row).originalCCZForestStartJobIndex row.boundary.jobs j)) ∧
    row.clear = originalForestCoupledStartClear (cvqcPrivate6_T row) row.boundary.jobs (cvqcPrivate6_T row).π rowColumns row.marked := by
  obtain ⟨keys,H,hPlace,hSeed,hPerm,hCode,hOrders,hTape,hPads,hMark,hClear,hWeight,hOuter⟩ := hm
  exact ⟨hMark,hClear⟩

/-- An actual accepted startup row has the canonical common clear
columns whenever the code, selected graph columns, and original leaf
bitmap agree. The verifier transcripts may differ across rows. -/
theorem OriginalGraphFourStartFactor.matches_clear_reindex
    (hm : row.matches reference bits base sourceRounds rowColumns rowFault weight outer q)
    (hCode : (cvqcPrivate6_T row).π = π)
    (hMarks : ∀ j l, fault j l = rowFault (R.originalCCZForestStartJobIndex hJobs j) l)
    (hColumns : ∀ i l, columns (originalCCZRosterJobIndex (cvqcPrivate6_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate6_D lam C) i l) =
      rowColumns (originalCCZRosterJobIndex (cvqcPrivate6_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate6_D lam C) i l)) :
    originalForestCoupledStartClear R hJobs π columns fault = row.clear ∘ cvqcPrivate6_rowIndex R hJobs row := by
  obtain ⟨hMarked,hClear⟩ := row.matches_clear reference bits base sourceRounds rowColumns rowFault weight outer q hm
  have hFlag (j : cvqcPrivate6_Roots R) (l : Fin (14^cvqcPrivate6_D lam C)) :
      fault j l = row.marked (cvqcPrivate6_rowIndex R hJobs row j) l := by
    rw [hMarked, hMarks j l]
    rfl
  have hRow (j : cvqcPrivate6_Roots R) (a : MagicSource (cvqcPrivate6_D lam C)) :
      originalForestCoupledStartClear R hJobs π columns fault j a = row.clear (cvqcPrivate6_rowIndex R hJobs row j) a := by
    have he := congrFun (congrFun hClear (cvqcPrivate6_rowIndex R hJobs row j)) a
    refine .trans ?_ he.symm
    cases a with
    | inl l =>
      exact originalForestStartGraphLeaf_eq_of_cczColumns (cvqcPrivate6_codeRun R π) ((cvqcPrivate6_T row).withSecrets (cvqcPrivate6_T row).π (cvqcPrivate6_T row).orders (cvqcPrivate6_T row).orderLength)
        hJobs row.boundary.jobs hCode.symm columns rowColumns fault row.marked j (cvqcPrivate6_rowIndex R hJobs row j) rfl l (hFlag j l)
        (fun i => hColumns i l)
    | inr n => rfl
  exact funext fun j => funext (hRow j)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestOptionalCentered


set_option autoImplicit false
set_option maxHeartbeats 220000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ NativeCCZRun Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate7_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate7_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate7_Code (v : ℕ) := Equiv.Perm (Positions v)
private abbrev cvqcPrivate7_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate7_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate7_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate7_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate7_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate7_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate7_Control {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin R.nodes → Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate7_Target (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3 → Bool

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate7_Slots lam C}

private abbrev cvqcPrivate7_Factor (orders : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset orders slots

variable (anchor : cvqcPrivate7_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
  (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset)
  (slots := slots) orders)

private abbrev cvqcPrivate7_run := anchor.boundary.run

variable (other : OriginalForestTargetOrderOtherJobs lam C → Bool)
variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (leaf : cvqcPrivate7_Roots (cvqcPrivate7_run anchor) → Fin (14^cvqcPrivate7_D lam C) → Bool)
variable (fallback : RegisterBasis (cvqcPrivate7_V lam C) 3 → ℂ)
variable (H : cvqcPrivate7_Code (cvqcPrivate7_V lam C) → Type) [∀ π, Fintype (H π)]
variable (base : ∀ π, H π → cvqcPrivate7_Clear (cvqcPrivate7_run anchor))
variable (A : cvqcPrivate7_Code (cvqcPrivate7_V lam C) → Type) [∀ π, Fintype (A π)]

private abbrev cvqcPrivate7_Key := cvqcPrivate7_Control (cvqcPrivate7_run anchor) × cvqcPrivate7_Target lam C

variable (label : ∀ π, cvqcPrivate7_Key anchor → A π → H π)
variable (row : OriginalForestOptionalPhysicalStarts anchor other H base A label)
variable (budget : ∀ π, H π → ℝ) (mass : ∀ π, cvqcPrivate7_Key anchor → A π → ℝ)

/-- The centered forest bound for the actual optional graph rows when
their weights fit the common coarse CCZ column envelope. -/
def OriginalForestOptionalCenteredSpec (M : ℕ) (h : ℝ) : Prop :=
  Vfy.rounds (commonInput lam C) = prior.rounds (commonInput lam C)+(targetReadRounds lam C).length →
  0 < (targetReadRounds lam C).length →
  (∀ π, (∀ b, 0 ≤ budget π b) ∧ ∑ b, budget π b ≤ 1) →
  (∀ π i b, 0 ≤ mass π i b) →
  (∀ π i b f, row π i b = some f → 0 ≤ f.factor.weight ∧ f.factor.weight ≤ mass π i b) →
  (∀ π i h, (∑ b, if label π i b = h then mass π i b else 0) ≤ budget π h) →
  (∀ π b, ((cvqcPrivate7_run anchor).withSecrets π (cvqcPrivate7_run anchor).orders (cvqcPrivate7_run anchor).orderLength).OriginalCCZForestClearInvariant leaf 0 (base π b)) →
  nativePlainMass fallback = 1 →
  (∀ j : cvqcPrivate7_Roots (cvqcPrivate7_run anchor), (Finset.univ.filter (fun l => leaf j l = true)).card < 2^cvqcPrivate7_D lam C) →
  (Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions (cvqcPrivate7_V lam C)))) →
  (cvqcPrivate7_run anchor).nodes+1 ≤ M →
  acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ))
    (originalForestOptionalPhysicalRead anchor other H base A label row spec.depth)) ≤
    2 * nativeFactorizableError 0 M (3^cvqcPrivate7_V lam C) h * refMass (anchor.startReference spec.depth) anchor.outer

/-- Charge the actual fine graph row output against the common visible
Four reference after coupling the row weights across private orders. -/
theorem originalForestOptionalPhysicalRead_centered (M : ℕ) (h : ℝ) :
    OriginalForestOptionalCenteredSpec anchor other spec leaf fallback H base A label row budget mass M h := by
  delta OriginalForestOptionalCenteredSpec
  intro hFinal hNonempty hBudget hMass hWeight hSum hBase hFallback hLow aux hCount
  obtain ⟨joint,selected,hPos,hTotal,hRead⟩ := originalForestOptionalPhysicalRead_couple anchor other H base A label row budget mass
    spec.depth (fun π => (hBudget π).1) hMass hWeight hSum
  have hJoint π : (∀ x, 0 ≤ joint π x) ∧ ∑ x, joint π x ≤ 1 :=
    ⟨hPos π,(hTotal π).trans_le (hBudget π).2⟩
  have hBound := originalForestCoupledPhysicalRead_centered anchor other spec leaf fallback _ _ joint selected M h
    hFinal hNonempty hJoint (fun π x => hBase π x.1) hFallback hLow aux hCount
  exact (congrArg (fun Y => acceptedL1 (centerAccepted (fun o => ((compiledTargetCircuit lam C).outputDist o : ℂ)) Y)) hRead).trans_le hBound

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourVisibleRows


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 12600
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ FourRosterReplay FourOriginalClearFrontier
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs NativeFixedTranscript.Path

private abbrev cvqcPrivate8_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate8_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate8_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate8_Cuts (lam : ℕ) (C : TargetCircuit) := (fourPreparationJobIndices (cvqcPrivate8_Jobs lam C)).length*(fourTreeNodeOrder (cvqcPrivate8_D lam C)).length
private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Key (n : ℕ) := cvqcPrivate8_Word n × cvqcPrivate8_Word n
private abbrev cvqcPrivate8_Width (lam : ℕ) (C : TargetCircuit) := FourRosterReplay.originalRosterWidth (cvqcPrivate8_Jobs lam C) (cvqcPrivate8_V lam C)
private abbrev cvqcPrivate8_Pattern (lam : ℕ) (C : TargetCircuit) (j : Fin (fourPreparationJobIndices (cvqcPrivate8_Jobs lam C)).length) :=
  (cvqcPrivate8_Jobs lam C)[originalRosterJobIndex (cvqcPrivate8_Jobs lam C) j].distillationOrientation (cvqcPrivate8_V lam C)
private abbrev cvqcPrivate8_Rows (lam : ℕ) (C : TargetCircuit) :=
  Σ a : PreparationRosterLeaf (cvqcPrivate8_D lam C) (cvqcPrivate8_Jobs lam C), Fin ((cvqcPrivate8_Jobs lam C)[a.1].resourceRows (cvqcPrivate8_V lam C))
private abbrev cvqcPrivate8_CCZ (lam : ℕ) (C : TargetCircuit) := OriginalRosterCCZRows (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (cvqcPrivate8_Jobs lam C) → ZMod 2 × ZMod 2
private abbrev cvqcPrivate8_Leaves (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (fourPreparationJobIndices (cvqcPrivate8_Jobs lam C)).length, Fin (4^cvqcPrivate8_D lam C) → cvqcPrivate8_Key (cvqcPrivate8_Width lam C j)
private abbrev cvqcPrivate8_Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate8_Jobs lam C).length, Fin ((cvqcPrivate8_Jobs lam C)[j].realCopies (cvqcPrivate8_D lam C)) → cvqcPrivate8_Word ((cvqcPrivate8_Jobs lam C)[j].resourceRows (cvqcPrivate8_V lam C)) → ℂ
private abbrev cvqcPrivate8_Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (cvqcPrivate8_Jobs lam C)).length → Fin (14^cvqcPrivate8_D lam C) → Bool
private abbrev cvqcPrivate8_FourFault (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (cvqcPrivate8_Jobs lam C)).length → Fin (4^cvqcPrivate8_D lam C) → Bool
private abbrev cvqcPrivate8_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ
private abbrev cvqcPrivate8_Slots (lam : ℕ) (C : TargetCircuit) :=
  ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate8_V lam C) ≤ protocolFourGateSlots lam C ∧
    3*k.resourceRows (cvqcPrivate8_V lam C) ≤ protocolFourReportSlots lam C

/-- A visible Four row records the disclosure reply, raw Four replies, framed
Pauli label, and final decoration reply. -/
abbrev OriginalGraphFourVisibleRow (front : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  let cut := front.rounds (commonInput lam C)
  let start := cut+1
  Path P cut 1 × Path P start (cvqcPrivate8_Cuts lam C) ×
    (∀ i : Fin (cvqcPrivate8_Cuts lam C), cvqcPrivate8_Key (3*fourOriginalRosterWidth (cvqcPrivate8_D lam C) (cvqcPrivate8_Width lam C) i.val)) ×
    Path P (start+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)

def OriginalGraphFourVisibleRowsSpec
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate8_Slots lam C)
    (hDepth : 0 < cvqcPrivate8_D lam C) (mass : ℝ) (output : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) : Prop :=
    let Row := OriginalGraphFourVisibleRow front lam C P
    let Factor := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots
    ∀ cert : Row → Factor → Prop,
    OriginalGraphFourStartSum (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass output
      (fun a r q t cell => cert (a,r,q,t) cell) →
    ∃ cell : Row → Option Factor,
      (∀ r f, cell r = some f → 0 ≤ f.weight ∧ f.weight ≤ mass ∧ cert r f) ∧
      output = ∑ r : Row, (cell r).elim 0 (fun f => (f.weight : ℂ) • f.read hDepth)

/-- Regroup the actual Four start sum on the single finite visible row type.
Only those rows that have a passing physical start carry a continuation. -/
theorem OriginalGraphFourStartSum.visibleRows
    {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str)
    (order : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate8_Slots lam C)
    (hDepth : 0 < cvqcPrivate8_D lam C) (mass : ℝ) (output : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    OriginalGraphFourVisibleRowsSpec (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots hDepth mass output := by
  delta OriginalGraphFourVisibleRowsSpec
  intro Row Factor cert h
  unfold OriginalGraphFourStartSum at h
  obtain ⟨live,cell,hCell,hOut⟩ := h
  let f (r : Row) : Option Factor := if hu : live r.1 r.2.1 then some (cell r.1 r.2.1 r.2.2.1 hu r.2.2.2) else none
  refine ⟨f,?_,?_⟩
  · intro r F hF
    unfold f at hF
    split at hF
    · rename_i hr
      obtain rfl := Option.some.inj hF
      exact hCell r.1 r.2.1 r.2.2.1 hr r.2.2.2
    · contradiction
  · rw [hOut]
    rw [show (∑ r : Row, (f r).elim 0 (fun F => (F.weight : ℂ) • F.read hDepth)) =
      ∑ a, ∑ r, ∑ q, ∑ t, (f (a,r,q,t)).elim 0 (fun F => (F.weight : ℂ) • F.read hDepth) from by
        dsimp only [Row,OriginalGraphFourVisibleRow]
        simp only [Fintype.sum_prod_type]]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hr : live a r
    · simp only [f,dif_pos hr,Option.elim_some]
    · simp only [f,dif_neg hr,Option.elim_none,Finset.sum_const_zero]

variable {S : QFHEScheme} {b : ℕ} {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
  {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
  {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}

private abbrev cvqcPrivate8_Observe (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  (cvqcPrivate8_Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] cvqcPrivate8_Output lam C
private abbrev cvqcPrivate8_Ordering (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (reference : Str) (i : TargetCCZIndex lam C) :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
    (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length reference)

/-- A visible start carries actual public Four histories, the exceptional-copy
ledger, the normalized graph columns, and its original preparation tape. -/
def OriginalGraphFourVisibleWitness
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : cvqcPrivate8_Slots lam C) (bits base sourceRounds : ℕ) (observe : cvqcPrivate8_Observe lam C P)
    (columns : cvqcPrivate8_Cols lam C) (fault : cvqcPrivate8_Fault lam C) (fourFault : cvqcPrivate8_FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((cvqcPrivate8_Rows lam C → Bool) × Unit) ℂ)
    (row : OriginalGraphFourVisibleRow front lam C P)
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) lam C P bank retained offset (cvqcPrivate8_Ordering lam C offset reference) slots) : Prop :=
  let x := commonInput lam C
  let cut := front.rounds x
  let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
  ∃ (css : ∀ j, AddSubgroup (cvqcPrivate8_Word (cvqcPrivate8_Width lam C j))) (s : Fin (fourPreparationJobIndices (cvqcPrivate8_Jobs lam C)).length → ℂ)
    (F : FourOriginalRosterClear (cvqcPrivate8_D lam C) (cvqcPrivate8_Width lam C) (cvqcPrivate8_Pattern lam C) css s 0)
    (w : cvqcPrivate8_CCZ lam C → cvqcPrivate8_Leaves lam C → Str × Transcript) (pub : cvqcPrivate8_CCZ lam C → Transcript → Str) (coeff : ℝ),
    ProtocolNativeOriginalGraphFourLiteralHistories S b front prior Vfy Pprep suffix offset physicalBase family
      lam C P reference observe w pub ∧
    (∀ i l, (F i).bad l = fourFault i l.val) ∧
    let zero : cvqcPrivate8_CCZ lam C := fun _ => 0
    let initial := (w zero (fun _ _ => 0)).2
    let E := originalRosterSelectedGraphSplit (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (cvqcPrivate8_Jobs lam C) Unit
    let path := originalRosterReadPath P (pub zero) (cut+1) (beforeCCZ.msgBound x)
      (adaptiveResourceHistory P (fun _ => disclosure) cut 1 row.1 initial) row.2.1 css
    let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
      (adaptivePathKraus P (fun _ => disclosure) cut 1 row.1 initial * G.submatrix id E.symm)
      F (fourOriginalRosterPauliRow row.2.2.1) (cvqcPrivate8_Cuts lam C) (fun _ => 0)).1
    cell.matches (front := front) reference bits base sourceRounds columns fault (‖η ()‖^2 * coeff) M row.2.2.2

def OriginalGraphFourVisibleSourceSpec
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : cvqcPrivate8_Slots lam C) (hDepth : 0 < cvqcPrivate8_D lam C) (bits base sourceRounds : ℕ) (observe : cvqcPrivate8_Observe lam C P)
    (columns : cvqcPrivate8_Cols lam C) (fault : cvqcPrivate8_Fault lam C) (fourFault : cvqcPrivate8_FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((cvqcPrivate8_Rows lam C → Bool) × Unit) ℂ) (mass : ℝ) (output : cvqcPrivate8_Output lam C) : Prop :=
  let Row := OriginalGraphFourVisibleRow front lam C P
  let Factor := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
    (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset (cvqcPrivate8_Ordering lam C offset reference) slots
  ∃ cell : Row → Option Factor,
    (∀ r f, cell r = some f → 0 ≤ f.weight ∧ f.weight ≤ mass ∧
      OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
        (family := family) lam C P bank retained offset reference slots bits base sourceRounds observe columns fault fourFault η G r f) ∧
    output = ∑ r : Row, (cell r).elim 0 (fun f => (f.weight : ℂ) • f.read hDepth)

theorem originalGraphActualFourStartSum_visibleRows
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : cvqcPrivate8_Slots lam C) (hDepth : 0 < cvqcPrivate8_D lam C) (bits base sourceRounds : ℕ) (observe : cvqcPrivate8_Observe lam C P)
    (columns : cvqcPrivate8_Cols lam C) (fault : cvqcPrivate8_Fault lam C) (fourFault : cvqcPrivate8_FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((cvqcPrivate8_Rows lam C → Bool) × Unit) ℂ) (mass : ℝ) (output : cvqcPrivate8_Output lam C)
    (start : OriginalGraphActualFourStartSum (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      bits base sourceRounds observe columns fault fourFault η G mass output) :
    OriginalGraphFourVisibleSourceSpec (S := S) (b := b) (front := front) (Vfy := Vfy) (beforeCCZ := beforeCCZ)
      (prior := prior) (Pprep := Pprep) (suffix := suffix) (physicalBase := physicalBase) (family := family)
      (split := split) (tracks := tracks) lam C P bank retained offset reference slots hDepth
      bits base sourceRounds observe columns fault fourFault η G mass output := by
  delta OriginalGraphFourVisibleSourceSpec
  intro Row Factor
  unfold OriginalGraphActualFourStartSum at start
  rcases start with hz | ⟨css,s,F,w,pub,weight,hLiteral,hBad,start⟩
  · refine ⟨fun _ => none,?_,?_⟩
    · intro r f hf
      change none = some f at hf
      contradiction
    · simpa only [Option.elim_none,Finset.sum_const_zero] using hz
  · let x := commonInput lam C
    let cut := front.rounds x
    let zero : cvqcPrivate8_CCZ lam C := fun _ => 0
    let initial := (w zero (fun _ _ => 0)).2
    let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
    let E := originalRosterSelectedGraphSplit (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (cvqcPrivate8_Jobs lam C) Unit
    let cert (r : Row) (f : Factor) :=
      let path := originalRosterReadPath P (pub zero) (cut+1) (beforeCCZ.msgBound x)
        (adaptiveResourceHistory P (fun _ => disclosure) cut 1 r.1 initial) r.2.1 css
      let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
        (adaptivePathKraus P (fun _ => disclosure) cut 1 r.1 initial * G.submatrix id E.symm) F
        (fourOriginalRosterPauliRow r.2.2.1) (cvqcPrivate8_Cuts lam C) (fun _ => 0)).1
      f.matches (front := front) reference bits base sourceRounds columns fault (‖η ()‖^2 * weight r.1 r.2.1 r.2.2.1) M r.2.2.2
    obtain ⟨cell,hCell,hOut⟩ := OriginalGraphFourStartSum.visibleRows (front := front) (Vfy := Vfy)
      (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep) (split := split) (tracks := tracks)
      lam C P bank retained offset (cvqcPrivate8_Ordering lam C offset reference) slots hDepth mass output cert start
    refine ⟨cell,fun r f hf => ?_,hOut⟩
    obtain ⟨hNonneg,hMass,hMatch⟩ := hCell r f hf
    exact ⟨hNonneg,hMass,css,s,F,w,pub,weight r.1 r.2.1 r.2.2.1,hLiteral,hBad,hMatch⟩

private def cvqcPrivate8_sourceRounds (b : ℕ) (family : ℕ → TargetCircuit → PublicSource) (suffix offset : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (reference : Str) :=
  let x := commonInput lam C
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length reference)
  2*rspAttemptCount p.calibration p.modes.length p.defect+1

private abbrev cvqcPrivate8_RankedReplay (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (rounds ambient : ℕ) (reference : Str) (keys : List Str) :=
  let x := commonInput lam C
  FourRosterReplay (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (protocolCoinPrecision (protocolScale lam C.encode.length))
    (physicalBase x).length ambient rounds (protocolFourGateSlots lam C) (protocolFourReportSlots lam C)
    (protocolPrivatePermutation lam C (offset x).length reference) (cvqcPrivate8_Jobs lam C)
    (protocolPreparationRunTapes lam C (offset x).length reference) keys

theorem originalGraphFourSourceRounds_eq (b : ℕ) (family : ℕ → TargetCircuit → PublicSource)
    (suffix offset : Str → Str) (lam : ℕ) (C : TargetCircuit) (left right : Str) :
    cvqcPrivate8_sourceRounds b family suffix offset lam C left = cvqcPrivate8_sourceRounds b family suffix offset lam C right := by
  let x := commonInput lam C
  let plans (tape : Str) := protocolRosterPlansFromTape lam C (offset x).length tape
  have h (tape : Str) := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length
    (plans tape) (protocolRosterPlansFromTape_geometry lam C (offset x).length tape)).2
  exact congrArg (fun n : ℕ => 2*n+1) ((h left).symm.trans (h right))

/-- All replaying key banks on the same disclosed ranked selection use the
same placed packets. -/
theorem originalGraphFourRankedReplay_place_eq (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C)
    (background : (originalRankedGraphCodeOrderFiber lam C left).1 = (originalRankedGraphCodeOrderFiber lam C right).1)
    {rounds rounds' ambient : ℕ} {keys keys' : List Str}
    (L : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length left) keys)
    (R : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) keys') :
    L.originalWirePlacement = R.originalWirePlacement := by
  exact preparationRosterWirePlacement_eq_of_publicSelection (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (physicalBase (commonInput lam C)).length
    ambient (cvqcPrivate8_Jobs lam C) _ rounds _ rounds' _ _ _ keys _ keys' L.rows R.rows L.fits R.fits L.keyCount R.keyCount
    (fun j => congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C
      (offset (commonInput lam C)).length left right background j))

/-- The public Four command policy uses the same selected copy list on every
round of the ranked replay. -/
theorem originalGraphFourRankedReplay_selections (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C)
    (background : (originalRankedGraphCodeOrderFiber lam C left).1 = (originalRankedGraphCodeOrderFiber lam C right).1)
    {rounds rounds' ambient : ℕ} {keys keys' : List Str}
    (L : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length left) keys)
    (R : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) keys')
    (i : Fin (FourRosterReplay.rounds (cvqcPrivate8_Jobs lam C) (cvqcPrivate8_D lam C))) :
    (L.leaves i).selected = (R.leaves i).selected :=
  congrArg Prod.snd (originalRankedGraphCodeOrderFiber_pristineReveal lam C
    (offset (commonInput lam C)).length left right background (FourRosterReplay.job i))

/-- The visible ciphertext equation for two ranked replays of the same
public Four selection and original exceptional-copy ledger. -/
def OriginalGraphFourRankedReplayVisibleOuterEqSpec
    (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C) : Prop :=
  ∀ (_background : (originalRankedGraphCodeOrderFiber lam C left).1 = (originalRankedGraphCodeOrderFiber lam C right).1)
    {rounds rounds' ambient : ℕ} (_hRounds : rounds = rounds') {keys keys' decoKeys : List Str}
    (L : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length left) keys)
    (R : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) keys')
    (D₁ : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds' ambient
      (protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length right) decoKeys)
    (P : Prover) (cut readCap decoCap deco count : ℕ) (past past' : Transcript) (_hLen : past.length = past'.length)
    (css css' : ∀ i, AddSubgroup (cvqcPrivate8_Word (cvqcPrivate8_Width lam C i))) (s s' : Fin (fourPreparationJobIndices (cvqcPrivate8_Jobs lam C)).length → ℂ)
    (F : FourOriginalRosterClear (cvqcPrivate8_D lam C) (cvqcPrivate8_Width lam C) (cvqcPrivate8_Pattern lam C) css s 0)
    (F' : FourOriginalRosterClear (cvqcPrivate8_D lam C) (cvqcPrivate8_Width lam C) (cvqcPrivate8_Pattern lam C) css' s' 0)
    (_hBad : ∀ i, (F i).bad = (F' i).bad) (G : Matrix (Qubits P.n) (cvqcPrivate8_Rows lam C → Bool) ℂ)
    (a : Path P cut 1) (r : Path P (cut+1) (cvqcPrivate8_Cuts lam C))
    (q : ∀ i : Fin (cvqcPrivate8_Cuts lam C), cvqcPrivate8_Key (3*fourOriginalRosterWidth (cvqcPrivate8_D lam C) (cvqcPrivate8_Width lam C) i.val)) (t : Path P deco count),
    let first := (offset (commonInput lam C)).length
    let disclosure (z : OriginalRankedGraphCoins lam C) :=
      (protocolPreparationReveal lam C first (protocolNativePristineRankedRosterTape lam C first z)).take decoCap
    L.originalGraphFourVisibleOuter L P cut readCap decoCap deco count past (disclosure left) css s F G a r q t =
      R.originalGraphFourVisibleOuter D₁ P cut readCap decoCap deco count past' (disclosure right) css' s' F' G a r q t

/-- A common disclosed ranked selection gives the same original Four
ciphertext at each visible reply, on all actual replaying key banks. -/
theorem originalGraphFourRankedReplay_visibleOuter_eq
    (lam : ℕ) (C : TargetCircuit) (offset physicalBase : Str → Str)
    (left right : OriginalRankedGraphCoins lam C) :
    OriginalGraphFourRankedReplayVisibleOuterEqSpec lam C offset physicalBase left right := by
  intro background rounds rounds' ambient hRounds keys keys' decoKeys L R D₁ P cut readCap decoCap deco count past past' hLen
    css css' s s' F F' hBad G a r q t first disclosure
  let sameOuter (n : ℕ) : Prop :=
    ∀ (R : cvqcPrivate8_RankedReplay lam C offset physicalBase n ambient
        (protocolNativePristineRankedRosterTape lam C first right) keys')
      (D : cvqcPrivate8_RankedReplay lam C offset physicalBase n ambient
        (protocolNativePristineRankedRosterTape lam C first right) decoKeys),
      L.originalGraphFourVisibleOuter L P cut readCap decoCap deco count past (disclosure left) css s F G a r q t =
        R.originalGraphFourVisibleOuter D P cut readCap decoCap deco count past' (disclosure right) css' s' F' G a r q t
  have hSame : sameOuter rounds := by
    intro R₀ D₀
    have hDisclosure : disclosure left = disclosure right := congrArg (·.take decoCap)
      (originalRankedGraphCodeOrderFiber_pristineDisclosure lam C first left right background)
    have hOuter := originalGraphFourVisibleOuter_eq L R₀ D₀ P cut readCap decoCap deco count past past' (disclosure left) hLen
      (originalGraphFourRankedReplay_selections lam C offset physicalBase left right background L R₀)
      (originalGraphFourRankedReplay_place_eq lam C offset physicalBase left right background L D₀)
      css css' s s' F F' hBad G a r q t
    exact hOuter.trans (congrArg (fun msg =>
      R₀.originalGraphFourVisibleOuter D₀ P cut readCap decoCap deco count past' msg css' s' F' G a r q t) hDisclosure)
  exact (Eq.mp (congrArg sameOuter hRounds) hSame) R D₁


/-- An admitted Four row supplies its actual public path and the placement of
the decorated ciphertext, with the original exceptional-copy ledger. -/
def OriginalGraphFourVisiblePublishedSpec
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : cvqcPrivate8_Slots lam C) (observe : cvqcPrivate8_Observe lam C P)
    (columns : cvqcPrivate8_Cols lam C) (fault : cvqcPrivate8_Fault lam C) (fourFault : cvqcPrivate8_FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((cvqcPrivate8_Rows lam C → Bool) × Unit) ℂ) (row : OriginalGraphFourVisibleRow front lam C P)
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) lam C P bank retained offset (cvqcPrivate8_Ordering lam C offset reference) slots) : Prop :=
  let x := commonInput lam C
  let cut := front.rounds x
  let rounds := cvqcPrivate8_sourceRounds b family suffix offset lam C reference
  let disclosure := (protocolPreparationReveal lam C (offset x).length reference).take (Vfy.msgBound x)
  OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
    (family := family) lam C P bank retained offset reference slots (protocolCoinPrecision (protocolScale lam C.encode.length))
    (physicalBase x).length rounds observe columns fault fourFault η G row cell →
  ∃ (css : ∀ j, AddSubgroup (cvqcPrivate8_Word (cvqcPrivate8_Width lam C j))) (s : Fin (fourPreparationJobIndices (cvqcPrivate8_Jobs lam C)).length → ℂ)
    (F : FourOriginalRosterClear (cvqcPrivate8_D lam C) (cvqcPrivate8_Width lam C) (cvqcPrivate8_Pattern lam C) css s 0)
    (past : Transcript) (keys keys' : List Str)
    (L : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds (Pprep lam C).n reference keys)
    (R : cvqcPrivate8_RankedReplay lam C offset physicalBase rounds (Pprep lam C).n reference keys'),
    past.length = cut ∧ (∀ i l, (F i).bad l = fourFault i l.val) ∧ cell.boundary.layout.place = R.originalWirePlacement ∧
    cell.outer = L.originalGraphFourVisibleOuter R P cut (beforeCCZ.msgBound x) (Vfy.msgBound x)
      (cut+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C) past disclosure css s F
      (G.submatrix id (fun a => (a,()))) row.1 row.2.1 row.2.2.1 row.2.2.2

set_option maxHeartbeats 3000000 in
theorem originalGraphFourVisibleWitness_publish
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (reference : Str)
    (slots : cvqcPrivate8_Slots lam C) (observe : cvqcPrivate8_Observe lam C P)
    (columns : cvqcPrivate8_Cols lam C) (fault : cvqcPrivate8_Fault lam C) (fourFault : cvqcPrivate8_FourFault lam C) (η : Unit → ℂ)
    (G : Matrix (Qubits P.n) ((cvqcPrivate8_Rows lam C → Bool) × Unit) ℂ) (row : OriginalGraphFourVisibleRow front lam C P)
    (cell : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) lam C P bank retained offset (cvqcPrivate8_Ordering lam C offset reference) slots) :
    OriginalGraphFourVisiblePublishedSpec (S := S) (b := b) (front := front) (suffix := suffix) (physicalBase := physicalBase)
      (family := family) lam C P bank retained offset reference slots observe columns fault fourFault η G row cell := by
  delta OriginalGraphFourVisiblePublishedSpec
  intro x cut rounds disclosure witness
  delta OriginalGraphFourVisibleWitness at witness
  obtain ⟨css,s,F,w,pub,coeff,hLiteral,hBad,matched⟩ := witness
  let zero : cvqcPrivate8_CCZ lam C := fun _ => 0
  let key : cvqcPrivate8_Leaves lam C := fun _ _ => 0
  let past := (w zero key).2
  obtain ⟨_,hLength,_,_,L,_,hPublic⟩ := hLiteral zero key
  delta OriginalGraphFourStartFactor.matches at matched
  obtain ⟨keys',R,hPlace,_,_,_,_,_,_,_,_,_,hOuter⟩ := matched
  refine ⟨css,s,F,past,_,keys',L,R,hLength,hBad,hPlace,?_⟩
  have hG : (G.submatrix id (fun a : cvqcPrivate8_Rows lam C → Bool => (a,()))).submatrix id
      (Prod.fst : ((cvqcPrivate8_Rows lam C → Bool) × Unit) → (cvqcPrivate8_Rows lam C → Bool)) = G := by
    ext a ⟨b,⟨⟩⟩
    rfl
  have hPub : L.originalRosterPublicNext (cut+1) = pub zero := hPublic
  let E := originalRosterSelectedGraphSplit (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (cvqcPrivate8_Jobs lam C) Unit
  let outer (next : Transcript → Str) :=
    let path := originalRosterReadPath P next (cut+1) (beforeCCZ.msgBound x)
      (adaptiveResourceHistory P (fun _ => disclosure) cut 1 row.1 past) row.2.1 css
    let M := (fourOriginalRosterFramedHistory path.step path.msg path.raw path.select
      (adaptivePathKraus P (fun _ => disclosure) cut 1 row.1 past * G.submatrix id E.symm) F
      (fourOriginalRosterPauliRow row.2.2.1) (cvqcPrivate8_Cuts lam C) (fun _ => 0)).1
    (adaptivePathKraus P (R.originalRosterPublicDecorationNext (Vfy.msgBound x))
      (cut+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C) row.2.2.2 [] *
      R.originalRosterAfterFourCCZOuter (fun _ : Unit => 1) M).submatrix id R.originalRosterAfterFourCCZDecoration
  have hActual : cell.outer = outer (pub zero) := hOuter
  refine hActual.trans ((congrArg outer hPub.symm).trans ?_)
  unfold originalGraphFourVisibleOuter
  dsimp only
  rw [hG]
  rfl

/-- The actual start averages positive incoming densities, so projecting to
real accepted mass preserves its entire output. -/
theorem OriginalGraphFourStartFactor.read_real
    {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str}
    {order : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate8_Slots lam C}
    (F : OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset order slots)
    (hDepth : 0 < cvqcPrivate8_D lam C) (o : Qubits (compiledTargetCircuit lam C).outW.length) :
    F.read hDepth o = ((F.read hDepth o).re : ℂ) := by
  have hReal (tape : Str) (history : Transcript) (ket : QState P.n) :
      (protocolNativeRetainedFourOutput Vfy lam C P (beforeCCZ.rounds (commonInput lam C)) tape history
        (amplitudeDensity ket) o).im = 0 := by
    let x := commonInput lam C
    let next (tr : Transcript) := (Vfy.next (Vfy.view x tape tr)).take (Vfy.msgBound x)
    let out (tr : Transcript) := (Vfy.output (Vfy.view x tape tr)).bind
      (fun s => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s))
    have h := nativeAcceptedOutput_positive_real P next out (beforeCCZ.rounds x)
      (Vfy.rounds x-beforeCCZ.rounds x) history (amplitudeDensity ket) (Matrix.posSemidef_vecMulVec_self_star ket) o
    simp only [protocolNativeRetainedFourOutput]
    exact (congrArg Complex.im h).trans (Complex.ofReal_im _)
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · simp only [Complex.ofReal_im,OriginalGraphFourStartFactor.read,Pi.smul_apply,Finset.sum_apply,smul_eq_mul,
      ← Complex.ofReal_natCast,← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,
      zero_mul,add_zero,Complex.im_sum]
    rw [Finset.sum_eq_zero (fun p _ => hReal _ _ _),mul_zero]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourRankedStart


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 14500
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ TrapCode FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate9_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate9_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate9_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate9_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate9_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate9_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate9_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate9_Cols (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate9_Jobs lam C).length, Fin ((cvqcPrivate9_Jobs lam C)[j].realCopies (cvqcPrivate9_D lam C)) → (Fin ((cvqcPrivate9_Jobs lam C)[j].resourceRows (cvqcPrivate9_V lam C)) → ZMod 2) → ℂ
private abbrev cvqcPrivate9_Fault (lam : ℕ) (C : TargetCircuit) := Fin (cczRootJobIndices (cvqcPrivate9_Jobs lam C)).length → Fin (14^cvqcPrivate9_D lam C) → Bool
private abbrev cvqcPrivate9_AfterFour (lam : ℕ) (C : TargetCircuit) :=
  FourOriginalRosterWords (cvqcPrivate9_D lam C) (originalRosterWidth (cvqcPrivate9_Jobs lam C) (cvqcPrivate9_V lam C))
    ((fourPreparationJobIndices (cvqcPrivate9_Jobs lam C)).length*(fourTreeNodeOrder (cvqcPrivate9_D lam C)).length) ×
    ((OriginalRosterCCZRows (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) (cvqcPrivate9_Jobs lam C) → Bool) × Unit)

variable {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
  {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
  {lam : ℕ} {C : TargetCircuit} {P : Prover} {bank retained offset : Str → Str} {slots : cvqcPrivate9_Slots lam C}

private abbrev cvqcPrivate9_Factor (order : TargetCCZIndex lam C → Fin 3 → Bool) :=
  OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
    (split := split) (tracks := tracks) lam C P bank retained offset order slots

private theorem cvqcPrivate9_flatPermutation_injective {v : ℕ} :
    Function.Injective (flatTrapPermutation (v := v)) := by
  let E : Positions v ≃ Fin (3*7^v) := finProdFinEquiv
  intro a b h
  apply Equiv.ext
  intro x
  apply E.injective
  have hh := DFunLike.congr_fun h (E x)
  simpa only [flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply,E] using hh

/-- Reindex a genuine Four row on the private code and chronological order
decoded from its original ranked tape. Its weight and reader are preserved. -/
def OriginalGraphFourRankedStartSpec
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : cvqcPrivate9_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : cvqcPrivate9_Cols lam C) (fault : cvqcPrivate9_Roots anchor.boundary.run → Fin (14^cvqcPrivate9_D lam C) → Bool) : Prop :=
  let x := commonInput lam C
  let first := (offset x).length
  let tape := protocolNativePristineRankedRosterTape lam C first roster
  let fields := originalRankedGraphPhysicalCodeOrderFiber lam C roster
  let code := fields.2.1
  let other := fields.1.2.1
  let target := fields.2.2.2
  let control := (anchor.boundary.run.originalCCZForestChronologicalOrders anchor.boundary.jobs) fields.2.2.1
  let normalized := originalForestCoupledStartClear anchor.boundary.run anchor.boundary.jobs code columns fault
  ∀ {order : TargetCCZIndex lam C → Fin 3 → Bool}
    (F : cvqcPrivate9_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) order)
    (bits base sourceRounds : ℕ) (FColumns : cvqcPrivate9_Cols lam C) (FFault : cvqcPrivate9_Fault lam C) (weight : ℝ)
    (G : Matrix (Qubits P.n) (cvqcPrivate9_AfterFour lam C) ℂ)
    (q : Path P (front.rounds x+1+protocolFourDistillationRounds lam C) (protocolGadgetTerminalRounds lam C)),
    F.matches (front := front) tape bits base sourceRounds FColumns FFault weight G q →
    order = (fun i g => target (i,g)) →
    anchor.boundary.layout.place = F.boundary.layout.place → F.outer = anchor.outer →
    (∀ j l, fault j l = FFault (anchor.boundary.run.originalCCZForestStartJobIndex anchor.boundary.jobs j) l) →
    (∀ i l, columns (originalCCZRosterJobIndex (cvqcPrivate9_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate9_D lam C) i l) =
      FColumns (originalCCZRosterJobIndex (cvqcPrivate9_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate9_D lam C) i l)) →
    ∃ A : OriginalForestCoupledPhysicalStart anchor other code control target normalized,
      A.factor.weight = F.weight ∧ ∀ hd, A.factor.read hd = F.read hd

theorem originalGraphFourRankedStart
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : cvqcPrivate9_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : cvqcPrivate9_Cols lam C) (fault : cvqcPrivate9_Roots anchor.boundary.run → Fin (14^cvqcPrivate9_D lam C) → Bool) :
    OriginalGraphFourRankedStartSpec (front := front) anchor roster columns fault := by
  delta OriginalGraphFourRankedStartSpec
  intro x first tape fields code other target control normalized order F bits base sourceRounds FColumns FFault weight G q
    hMatches hOrder hPlace hOuter hFault hColumns
  subst order
  have hPristine := originalRankedGraphPhysicalCodeOrderFiber_pristine lam C first roster
  have info := hMatches.choose_spec.choose_spec
  have hCode : F.boundary.run.π = code :=
    cvqcPrivate9_flatPermutation_injective (info.2.2.2.1.trans hPristine.1)
  have hTape : F.boundary.run.orders = protocolDistillationOrderTable lam C first tape := info.2.2.2.2.1
  have hOrders : F.boundary.run.orders = originalForestCommonOrderWord anchor.boundary.run anchor.boundary.jobs target other control :=
    hTape.trans (originalRankedGraphForest_orderTable anchor.boundary.run anchor.boundary.jobs first roster)
  have hClear := OriginalGraphFourStartFactor.matches_clear_reindex anchor.boundary.run anchor.boundary.jobs
    code columns fault F tape bits base sourceRounds FColumns FFault weight G q hMatches hCode hFault hColumns
  let actual := F.actualFamily (front := front) tape bits base sourceRounds FColumns FFault weight G q hMatches
  exact ⟨⟨F,actual,rfl,hPlace,hOuter,hCode,hOrders,hClear⟩,rfl,fun _ => rfl⟩

private abbrev cvqcPrivate9_Selected (lam : ℕ) (C : TargetCircuit) := OriginalRecordedSelectedRows lam C
private abbrev cvqcPrivate9_FourFault (lam : ℕ) (C : TargetCircuit) :=
  Fin (fourPreparationJobIndices (cvqcPrivate9_Jobs lam C)).length → Fin (4^cvqcPrivate9_D lam C) → Bool
private abbrev cvqcPrivate9_Observe (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  (cvqcPrivate9_Selected lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
    (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)
private abbrev cvqcPrivate9_Tape (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (roster : OriginalRankedGraphCoins lam C) :=
  protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length roster
private abbrev cvqcPrivate9_Order (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (roster : OriginalRankedGraphCoins lam C)
    (i : TargetCCZIndex lam C) :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
    (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length (cvqcPrivate9_Tape lam C offset roster))

variable {S : QFHEScheme} {b : ℕ} {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}

/-- Install the actual admitted visible Four row directly on the common
chronological forest, using the code and order read from its ranked tape. -/
def OriginalGraphFourRankedWitnessStartSpec
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : cvqcPrivate9_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : cvqcPrivate9_Cols lam C) (fault : cvqcPrivate9_Roots anchor.boundary.run → Fin (14^cvqcPrivate9_D lam C) → Bool) : Prop :=
  let fields := originalRankedGraphPhysicalCodeOrderFiber lam C roster
  let code := fields.2.1
  let target := fields.2.2.2
  let control := (anchor.boundary.run.originalCCZForestChronologicalOrders anchor.boundary.jobs) fields.2.2.1
  let normalized := originalForestCoupledStartClear anchor.boundary.run anchor.boundary.jobs code columns fault
  ∀ (F : cvqcPrivate9_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots)
      (cvqcPrivate9_Order lam C offset roster))
    (bits base rounds : ℕ) (observe : cvqcPrivate9_Observe lam C P) (FColumns : cvqcPrivate9_Cols lam C) (FFault : cvqcPrivate9_Fault lam C)
    (FGraphFour : cvqcPrivate9_FourFault lam C) (η : Unit → ℂ) (G : Matrix (Qubits P.n) ((cvqcPrivate9_Selected lam C → Bool) × Unit) ℂ)
    (row : OriginalGraphFourVisibleRow front lam C P),
  OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase) (family := family)
    lam C P bank retained offset (cvqcPrivate9_Tape lam C offset roster) slots bits base rounds observe FColumns FFault FGraphFour η G row F →
  anchor.boundary.layout.place = F.boundary.layout.place → F.outer = anchor.outer →
  (∀ j l, fault j l = FFault (anchor.boundary.run.originalCCZForestStartJobIndex anchor.boundary.jobs j) l) →
  (∀ i l, columns (originalCCZRosterJobIndex (cvqcPrivate9_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate9_D lam C) i l) =
    FColumns (originalCCZRosterJobIndex (cvqcPrivate9_Jobs lam C) i) (originalCCZRosterLeafIndex (cvqcPrivate9_D lam C) i l)) →
  ∃ A : OriginalForestCoupledPhysicalStart anchor fields.1.2.1 code control target normalized,
    A.factor.weight = F.weight ∧ ∀ hd, A.factor.read hd = F.read hd

theorem originalGraphFourRankedStart_of_visibleWitness
    {anchorOrder : TargetCCZIndex lam C → Fin 3 → Bool}
    (anchor : cvqcPrivate9_Factor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior) (Pprep := Pprep)
      (split := split) (tracks := tracks) (P := P) (bank := bank) (retained := retained) (offset := offset) (slots := slots) anchorOrder)
    (roster : OriginalRankedGraphCoins lam C)
    (columns : cvqcPrivate9_Cols lam C) (fault : cvqcPrivate9_Roots anchor.boundary.run → Fin (14^cvqcPrivate9_D lam C) → Bool) :
    OriginalGraphFourRankedWitnessStartSpec (S := S) (b := b) (front := front) (suffix := suffix)
      (physicalBase := physicalBase) (family := family) anchor roster columns fault := by
  delta OriginalGraphFourRankedWitnessStartSpec
  intro fields code target control normalized F bits base rounds observe FColumns FFault FGraphFour η G row
    hWitness hPlace hOuter hFault hColumns
  unfold OriginalGraphFourVisibleWitness at hWitness
  obtain ⟨css,s,clear,w,pub,coeff,hLiteral,hBad,hMatch⟩ := hWitness
  have hOrder : cvqcPrivate9_Order lam C offset roster = fun i g => target (i,g) :=
    funext fun i => funext fun g => (originalRankedGraphPhysicalCodeOrderFiber_pristine lam C (offset (commonInput lam C)).length roster).2.2 i g
  exact originalGraphFourRankedStart (front := front) anchor roster columns fault F bits base rounds
    FColumns FFault (‖η ()‖^2 * coeff) _ row.2.2.2 hMatch hOrder hPlace hOuter hFault hColumns

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphFourCommonVisible


set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout NativeFixedTranscript Distillation
open TriorthogonalCCZ FourRosterReplay
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs NativeFixedTranscript.Path

private abbrev cvqcPrivate10_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate10_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate10_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate10_FourJobs (lam : ℕ) (C : TargetCircuit) := Fin (fourPreparationJobIndices (cvqcPrivate10_Jobs lam C)).length
private abbrev cvqcPrivate10_Width (lam : ℕ) (C : TargetCircuit) := originalRosterWidth (cvqcPrivate10_Jobs lam C) (cvqcPrivate10_V lam C)
private abbrev cvqcPrivate10_Rows (lam : ℕ) (C : TargetCircuit) :=
  Σ a : PreparationRosterLeaf (cvqcPrivate10_D lam C) (cvqcPrivate10_Jobs lam C), Fin ((cvqcPrivate10_Jobs lam C)[a.1].resourceRows (cvqcPrivate10_V lam C))
private abbrev cvqcPrivate10_Columns (lam : ℕ) (C : TargetCircuit) :=
  ∀ j : Fin (cvqcPrivate10_Jobs lam C).length, Fin ((cvqcPrivate10_Jobs lam C)[j].realCopies (cvqcPrivate10_D lam C)) →
    (Fin ((cvqcPrivate10_Jobs lam C)[j].resourceRows (cvqcPrivate10_V lam C)) → ZMod 2) → ℂ
private abbrev cvqcPrivate10_Fault (lam : ℕ) (C : TargetCircuit) :=
  Fin (cczRootJobIndices (cvqcPrivate10_Jobs lam C)).length → Fin (14^cvqcPrivate10_D lam C) → Bool
private abbrev cvqcPrivate10_FourFault (lam : ℕ) (C : TargetCircuit) := cvqcPrivate10_FourJobs lam C → Fin (4^cvqcPrivate10_D lam C) → Bool
private abbrev cvqcPrivate10_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate10_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate10_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate10_Observe (lam : ℕ) (C : TargetCircuit) (P : Prover) :=
  (cvqcPrivate10_Rows lam C → ZMod 2 × ZMod 2) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ]
    (Qubits (compiledTargetCircuit lam C).outW.length → ℂ)
private abbrev cvqcPrivate10_reference (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) :=
  protocolNativePristineRankedRosterTape lam C (offset (commonInput lam C)).length
private abbrev cvqcPrivate10_order (lam : ℕ) (C : TargetCircuit) (offset : Str → Str) (t : Str) (i : TargetCCZIndex lam C) :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
    (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length t)
private abbrev cvqcPrivate10_sourceRounds (b : ℕ) (family : ℕ → TargetCircuit → PublicSource) (suffix offset : Str → Str)
    (lam : ℕ) (C : TargetCircuit) (t : Str) :=
  let x := commonInput lam C
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length t)
  2*rspAttemptCount p.calibration p.modes.length p.defect+1

private theorem cvqcPrivate10_absent_of_no_value {A : Type*} (a : Option A) (h : ∀ x, a ≠ some x) : a = none := by
  cases a with
  | none => rfl
  | some x => exact (h x rfl).elim

/-- The original ranked Four replies carry a common outer ciphertext and live
reference. The reference masses of the visible rows exhaust the selected graph
ciphertext's mass whenever a genuine startup row supplies the public chart. -/
theorem originalGraphFourVisible_commonReference
    {S : QFHEScheme} {b : ℕ} {front Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {suffix physicalBase : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    {I : Type*} (lam : ℕ) (C : TargetCircuit) (P : Prover) (bank retained offset : Str → Str) (slots : cvqcPrivate10_Slots lam C)
    (hDepth : 0 < cvqcPrivate10_D lam C) (roster : I → OriginalRankedGraphCoins lam C)
    (background : ∀ i k, (originalRankedGraphCodeOrderFiber lam C (roster i)).1 =
      (originalRankedGraphCodeOrderFiber lam C (roster k)).1)
    (observe : I → cvqcPrivate10_Observe lam C P) (columns : I → cvqcPrivate10_Columns lam C) (fault : I → cvqcPrivate10_Fault lam C)
    (fourFault : cvqcPrivate10_FourFault lam C) (η : I → Unit → ℂ) (G : Matrix (Qubits P.n) (cvqcPrivate10_Rows lam C → Bool) ℂ) :
    let x := commonInput lam C
    let tape := cvqcPrivate10_reference lam C offset ∘ roster
    let Row := OriginalGraphFourVisibleRow front lam C P
    let Factor (i : I) := OriginalGraphFourStartFactor (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
      (Pprep := Pprep) (split := split) (tracks := tracks) lam C P bank retained offset (cvqcPrivate10_order lam C offset (tape i)) slots
    ∀ (starts : ∀ i, Row → Option (Factor i)),
      (∀ i j F, starts i j = some F →
        OriginalGraphFourVisibleWitness (S := S) (b := b) (suffix := suffix) (physicalBase := physicalBase)
          (family := family) lam C P bank retained offset (tape i) slots (protocolCoinPrecision (protocolScale lam C.encode.length))
          (physicalBase x).length (cvqcPrivate10_sourceRounds b family suffix offset lam C (tape i)) (observe i) (columns i) (fault i) fourFault (η i)
          (G.submatrix id (Prod.fst : ((cvqcPrivate10_Rows lam C → Bool) × Unit) → (cvqcPrivate10_Rows lam C → Bool))) j F) →
      (∀ i j, starts i j = none) ∨
        ∃ (place : PreparedRosterAddress (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) (cvqcPrivate10_Jobs lam C) ↪ Fin (Pprep lam C).n)
          (outer : Row → Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ)
          (Ω : Matrix (Qubits (Pprep lam C).n) (Qubits (Pprep lam C).n) ℂ),
          Ω.PosSemidef ∧ (∀ i j F, starts i j = some F →
            F.boundary.layout.place = place ∧ F.outer = outer j ∧ F.startReference hDepth = Ω) ∧
          ∑ j : Row, refMass Ω (outer j) = graphEffectiveCipherMass G := by
  intro x tape Row Factor starts hLive
  by_cases hAny : ∃ i j F, starts i j = some F
  · let i₀ := hAny.choose
    let j₀ := hAny.choose_spec.choose
    let F₀ := hAny.choose_spec.choose_spec.choose
    have live₀ : starts i₀ j₀ = some F₀ := hAny.choose_spec.choose_spec.choose_spec
    let G' := G.submatrix id (Prod.fst : ((cvqcPrivate10_Rows lam C → Bool) × Unit) → (cvqcPrivate10_Rows lam C → Bool))
    have published (i : I) (j : Row) (F : Factor i) (live : starts i j = some F) :=
      originalGraphFourVisibleWitness_publish lam C P bank retained offset (tape i) slots (observe i)
        (columns i) (fault i) fourFault (η i) G' j F (hLive i j F live)
    choose css scale clear past keys decoKeys read decorate hData using published
    let seed := read i₀ j₀ F₀ live₀
    let start := front.rounds x
    let cap := Vfy.msgBound x
    let deco := start+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let disclose := (protocolPreparationReveal lam C (offset x).length (tape i₀)).take cap
    let Gvis (j : Row) := seed.originalGraphFourVisibleOuter seed P start (beforeCCZ.msgBound x) cap deco count
      (past i₀ j₀ F₀ live₀) disclose (css i₀ j₀ F₀ live₀) (scale i₀ j₀ F₀ live₀) (clear i₀ j₀ F₀ live₀)
      G j.1 j.2.1 j.2.2.1 j.2.2.2
    let L := seed.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) (cvqcPrivate10_Jobs lam C)) * Lᴴ
    have hΩ : Ω.PosSemidef := (nativePacketUniformReference_posSemidef _).mul_mul_conjTranspose_same L
    refine Or.inr ⟨seed.originalWirePlacement,Gvis,Ω,hΩ,?_,?_⟩
    · intro i j F live
      let R := read i j F live
      let H := decorate i j F live
      have hPlace := originalGraphFourRankedReplay_place_eq lam C offset physicalBase (roster i) (roster i₀)
        (background i i₀) H seed
      have hStart : F.boundary.layout.place = H.originalWirePlacement := (hData i j F live).2.2.1
      have hRounds := originalGraphFourSourceRounds_eq b family suffix offset lam C (tape i₀) (tape i)
      have hLength := (hData i₀ j₀ F₀ live₀).1.trans (hData i j F live).1.symm
      have hBad (k : cvqcPrivate10_FourJobs lam C) : (clear i₀ j₀ F₀ live₀ k).bad = (clear i j F live k).bad := by
        funext t
        exact ((hData i₀ j₀ F₀ live₀).2.1 k t).trans ((hData i j F live).2.1 k t).symm
      have hOuter := originalGraphFourRankedReplay_visibleOuter_eq lam C offset physicalBase (roster i₀) (roster i)
        (background i₀ i) hRounds seed R H P start (beforeCCZ.msgBound x) cap deco count
        (past i₀ j₀ F₀ live₀) (past i j F live) hLength (css i₀ j₀ F₀ live₀) (css i j F live)
        (scale i₀ j₀ F₀ live₀) (scale i j F live) (clear i₀ j₀ F₀ live₀) (clear i j F live) hBad G
        j.1 j.2.1 j.2.2.1 j.2.2.2
      have hG : G'.submatrix id (fun a : cvqcPrivate10_Rows lam C → Bool => (a,())) = G := rfl
      have hActual := (hData i j F live).2.2.2
      have hActual' := hActual.trans (congrArg (fun X =>
        R.originalGraphFourVisibleOuter H P start (beforeCCZ.msgBound x) cap deco count (past i j F live)
          ((protocolPreparationReveal lam C (offset x).length (tape i)).take cap) (css i j F live) (scale i j F live)
          (clear i j F live) X j.1 j.2.1 j.2.2.1 j.2.2.2) hG)
      have hReference := F.startReference_eq_anchor H hDepth hStart
      have hPlaced := H.originalRosterAfterFourCCZPlacement_eq_of_wirePlacement seed hPlace
      exact ⟨hStart.trans hPlace,hActual'.trans hOuter.symm,
        hReference.trans (congrArg (fun T => T * nativePacketUniformReference _ * Tᴴ) hPlaced)⟩
    · have hMass := originalGraphFourVisibleOuter_reference seed P start (beforeCCZ.msgBound x) cap deco count
        (past i₀ j₀ F₀ live₀) disclose (css i₀ j₀ F₀ live₀) (scale i₀ j₀ F₀ live₀) (clear i₀ j₀ F₀ live₀) G
      simpa only [Row,OriginalGraphFourVisibleRow,Fintype.sum_prod_type,Gvis] using hMass
  · exact Or.inl (fun i j => cvqcPrivate10_absent_of_no_value (starts i j) (fun F h => hAny ⟨i,j,F,h⟩))

end

end QSampVerif.HNTest.NativeMeasurement

end


