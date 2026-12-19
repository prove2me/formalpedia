-- Prove2me | Definitions.hex_10.hex_73.Def_CVQC_TargetCircuit_2064dd24f1
-- name    : CVQC_TargetCircuit_2064dd24f1
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T08:15:59.348174+00:00
-- url     : https://prove2.me/theorems/1073c2c7-5a9b-5451-8bef-899da2a7f67d
-- title:
--   Original Forest Target Observer
-- statement:
--   - **Original Forest Target Observer.** Output labels of the literal target suffix on an original boundary witness are decoded at the actual compiled width.
--   - **Target Original Forest Start Fresh.** The actual private target order on the original CCZ gadgets.
--   - **Original Forest Target Data.** Each actual original boundary retains the same target geometry and order word, together with its own authentic original fresh pad table.
--   - **Original Forest Selected Observer.** The retained original observer supplied by a genuine native CCZ node reads the full physical target suffix with its strict original guards. The existential successor keeps the same authentic data.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeOriginalForestTargetObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestTargetObserver.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestStartFresh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestStartFresh.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestTargetData](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestTargetData.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestSelectedObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestSelectedObserver.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestPositiveObserver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestPositiveObserver.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestNodeRead](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestNodeRead.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestNodeCells](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestNodeCells.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestNodeAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestNodeAverage.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestStartFour](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestStartFour.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestPauliAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestPauliAverage.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestAdmittedStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestAdmittedStep.lean), [Lem_QSampVerif_ProtocolTargetOriginalAmbientExterior](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalAmbientExterior.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestLowStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestLowStep.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestReadStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestReadStep.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestActualHigh](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestActualHigh.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestTargetObserver.lean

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

import Definitions.hex_ac.hex_0e.Def_CVQC_TargetCircuit_740e3ff6f5
import Definitions.hex_52.hex_13.Def_CVQC_CCZ_44c0afe4f6
import Definitions.hex_55.hex_6a.Def_CVQC_TargetCircuit_2fc56cd748
import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8
import Definitions.hex_8b.hex_e0.Def_CVQC_Protocol_b3b7efe3e3
import Definitions.hex_4e.hex_54.Def_CVQC_CCZ_7ed4e90f4a
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_98.hex_5f.Def_CVQC_CCZ_e2371ec910
import Definitions.hex_4f.hex_84.Def_CVQC_CCZ_44046a5aa7
import Definitions.hex_01.hex_92.Def_CVQC_CCZ_e0dacab20d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetObserver


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 13500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate1_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate1_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate1_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate1_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate1_O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length

private abbrev cvqcPrivate1_Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks

/-- Output labels of the literal target suffix on an original
boundary witness are decoded at the actual compiled width. -/
def protocolOriginalForestTargetOutput
    {Vfy beforeCCZ : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam past : ℕ} {C : TargetCircuit}
    (A : cvqcPrivate1_Boundary Vfy beforeCCZ Pprep split tracks lam C past) (tr : Transcript) : Option (cvqcPrivate1_O lam C) :=
  nativeOutputWord (compiledTargetCircuit lam C).outW.length (Vfy.output (Vfy.view (commonInput lam C) A.tape tr))

/-- The literal decoded target reader is zero on every extension of a
failed, completed original Section 10 raw prefix. -/
theorem protocolOriginalForestTargetOutput_reject
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam past : ℕ} {C : TargetCircuit} (P : Prover)
    (A : cvqcPrivate1_Boundary Vfy beforeCCZ Pprep split tracks lam C past)
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hPrior : ∀ tr : Transcript, let x := commonInput lam C
      (Vfy.output (Vfy.view x A.tape tr)).isSome = true →
      (prior.output (prior.view x A.tape (tr.take (prior.rounds x)))).isSome = true) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let clock := st+past*cvqcPrivate1_Rounds
    ∀ count : ℕ, clock+count = prior.rounds x → ∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      A.run.stateAt split tracks st (Vfy.msgBound x) τ = none →
      ∀ tr : Transcript, τ <+: tr → protocolOriginalForestTargetOutput A tr = none := by
  intro x st clock count hClock a τ hState tr hTr
  have hLength : τ.length = prior.rounds x :=
    (adaptiveResourceHistory_length P A.next clock count a A.prior).trans ((congrArg (·+count) A.length).trans hClock)
  have hRaw := h.reject hPrior τ (List.prefix_append _ _) hLength hState tr hTr
  unfold protocolOriginalForestTargetOutput
  rw [hRaw]
  rfl

/-- Both target views at the end of a paired original CCZ suffix use
the same literal target reader, because their original physical chart,
retained root pads, fresh pads, and target order fields agree. -/
theorem protocolOriginalForestTargetOutput_agree
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank context seed retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam past : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate1_V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (cvqcPrivate1_V lam C) ≤ protocolFourReportSlots lam C)
    (hDepth : 0 < cvqcPrivate1_D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (R : NativeCCZRun (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) (Pprep lam C).n) (member : cvqcPrivate1_Roots R → CCZPublicMembers (cvqcPrivate1_D lam C))
    (A B : cvqcPrivate1_Boundary Vfy beforeCCZ Pprep split tracks lam C past)
    (hA : ProtocolOriginalForestTargetView prior bank retained A) (hB : ProtocolOriginalForestTargetView prior bank retained B)
    (hGeometry : A.run.SuffixGeometryOn B.run (past*cvqcPrivate1_Rounds)) (hPlace : A.layout.place = B.layout.place)
    (hOrder : ∀ i : TargetCCZIndex lam C,
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length A.tape) =
      targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
        (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length B.tape))
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions (cvqcPrivate1_V lam C)))
    (freshA freshB : TargetOriginalFreshPacket lam C → Pad (Positions (cvqcPrivate1_V lam C)))
    (hpA : OriginalCCZBoundaryOnPad R member A p freshA) (hpB : OriginalCCZBoundaryOnPad R member B p freshB) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let clock := st+past*cvqcPrivate1_Rounds
    let T := targetOriginalFourPadBanksEquiv (cvqcPrivate1_V lam C) (cvqcPrivate1_D lam C) lam C
    let E := targetOriginalFreshPacketPadEquiv (cvqcPrivate1_V lam C) lam C
    freshA = E (T (A.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 →
    freshB = E (T (B.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 →
    ∀ count : ℕ, clock+count = prior.rounds x → past*cvqcPrivate1_Rounds+count ≤ A.run.horizon →
    ∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      let σ := adaptiveResourceHistory P B.next clock count a B.prior
      let scope := A.run.boundaryPadSlots past (fun j : cvqcPrivate1_Roots A.run =>
        cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate1_D lam C)) A.seed.verifierState)
      ∀ s t, A.run.stateAt split tracks st (Vfy.msgBound x) τ = some s →
        B.run.stateAt split tracks st (Vfy.msgBound x) σ = some t →
        A.run.OriginalBoundaryAgreement B.run past scope s t →
        nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A) (clock+count)
          (targetReadRounds lam C).length τ =
        nativeAcceptedOutputLinear P B.next (protocolOriginalForestTargetOutput B) (clock+count)
          (targetReadRounds lam C).length σ := by
  intro x st clock T E hFreshA hFreshB count hClock hHorizon a τ σ scope s t hs ht hAgreement
  have hLenA : τ.length = clock+count :=
    (adaptiveResourceHistory_length P A.next clock count a A.prior).trans (congrArg (·+count) A.length)
  have hLenB : σ.length = clock+count :=
    (adaptiveResourceHistory_length P B.next clock count a B.prior).trans (congrArg (·+count) B.length)
  have hPrefA : A.prior <+: τ := List.prefix_append _ _
  have hPrefB : B.prior <+: σ := List.prefix_append _ _
  obtain ⟨initialA,hKeysA,hViewA⟩ := hA.initial hContext hSeed τ hPrefA (hLenA.trans hClock) s hs
  obtain ⟨initialB,hKeysB,hViewB⟩ := hB.initial hContext hSeed σ hPrefB (hLenB.trans hClock) t ht
  let old (j : cvqcPrivate1_Roots A.run) : CCZPublicMembers (cvqcPrivate1_D lam C) :=
    cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate1_D lam C)) A.seed.verifierState
  have hOld : τ.take clock = A.prior := (congrArg (fun n => τ.take n) A.length.symm).trans
    (List.prefix_iff_eq_take.mp hPrefA).symm
  have hLen : τ.length = st+(past*cvqcPrivate1_Rounds+count) := hLenA.trans (Nat.add_assoc _ _ _)
  have hFinal : τ.take (st+(past*cvqcPrivate1_Rounds+count)) = τ := List.take_of_length_le hLen.le
  have hPastState : A.run.stateAt split tracks st (Vfy.msgBound x) (τ.take (st+past*cvqcPrivate1_Rounds)) = some A.seed := by
    have hTake : τ.take (st+past*cvqcPrivate1_Rounds) = A.prior := hOld
    rw [hTake]
    exact A.state
  have hLastState : A.run.stateAt split tracks st (Vfy.msgBound x) (τ.take (st+(past*cvqcPrivate1_Rounds+count))) = some s := by
    rw [hFinal]
    exact hs
  have hMember (j : cvqcPrivate1_Roots A.run) (n : CCZTreeNode (cvqcPrivate1_D lam C)) (hn : n ∈ A.run.originalCCZTreePrefix past j) :
      cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate1_D lam C)) s.verifierState n = old j n :=
    A.run.stateAt_completedMembers past (past*cvqcPrivate1_Rounds+count) (Vfy.msgBound x) st split tracks τ A.seed s hLen.ge hHorizon
      (Nat.le_add_right _ _) hPastState hLastState j n hn
  have hBothFresh : freshA = freshB := funext (fun i => (hpA.freshKey i).trans (hpB.freshKey i).symm)
  have hFresh : (T (A.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 =
      (T (B.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) hSlots).originalRosterKeyTape.1).1 :=
    E.injective (hFreshA.symm.trans (hBothFresh.trans hFreshB))
  have hChart := NativeCCZRun.SuffixGeometryOn.selectedPhysicalInput_agree A.layout B.layout A.jobs B.jobs hDepth s t hPlace
    A.roster B.roster hAgreement
  have hPads := hGeometry.selectedPadInput_agree A.layout B.layout hSlots A.jobs B.jobs A.roster.symm B.roster.symm
    hDepth s t initialA initialB old hAgreement hMember hFresh hKeysA hKeysB
  have hOrders : (fun (i : TargetCCZIndex lam C × Fin 3) => targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length A.tape) i.2) =
      (fun (i : TargetCCZIndex lam C × Fin 3) => targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length B.tape) i.2) :=
    funext (fun i => congrFun (hOrder i.1) i.2)
  let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
  apply LinearMap.ext
  intro ρ
  funext z
  obtain ⟨k,rfl⟩ := route.surjective z
  have he := protocolNativeLiteralTargetReadout_eq_of_selectedInput Vfy beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
    lam C hOut P A.tape B.tape τ σ ρ k A.layout B.layout A.run B.run A.jobs B.jobs hDepth s t initialA initialB
    hGeometry.perm hPads hA.perm hB.perm A.roster B.roster hChart hOrders (hLenA.trans hClock) (hLenB.trans hClock) hOffset hViewA hViewB
  let raw (w : cvqcPrivate1_Boundary Vfy beforeCCZ Pprep split tracks lam C past) (q : Transcript) := Vfy.output (Vfy.view x w.tape q)
  have hDecodeA := targetNativeAcceptedOutput_compiled_decode lam C P A.next (raw A) (prior.rounds x)
    (targetReadRounds lam C).length τ ρ k
  have hDecodeB := targetNativeAcceptedOutput_compiled_decode lam C P B.next (raw B) (prior.rounds x)
    (targetReadRounds lam C).length σ ρ k
  change nativeAcceptedOutput P A.next (protocolOriginalForestTargetOutput A) (clock+count) (targetReadRounds lam C).length τ ρ (route k) =
    nativeAcceptedOutput P B.next (protocolOriginalForestTargetOutput B) (clock+count) (targetReadRounds lam C).length σ ρ (route k)
  rw [hClock]
  exact hDecodeA.trans (he.trans hDecodeB.symm)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartFresh


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 15000
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate2_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate2_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate2_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate2_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient lam C)
    (R : NativeCCZRun (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient)
    (hJobs : R.jobs = protocolPreparationJobs lam C)
    (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate2_D lam C) (s : NativeCCZKeyState (cvqcPrivate2_V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ reports)

/-- The actual private target order on the original CCZ gadgets. -/
def TargetAcceptedLayout.originalTargetCCZOrder (i : TargetCCZIndex lam C) : Fin 3 → Bool :=
  targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (FourRosterReplay.secrets B.tapes)

private theorem cvqcPrivate2_originalFreshCCZAuxPad_cast {v before depth : ℕ} {a b : List Str} (h : a = b)
    (A : TargetCCZAuxiliaryBank v before depth a) (p : TargetCCZAuxPacket) :
    let aux (L : List Str) (bank : TargetCCZAuxiliaryBank v before depth L) :=
      let o := bank.keyOrigin p
      nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
    aux b (cast (congrArg (TargetCCZAuxiliaryBank v before depth) h) A) = aux a A := by
  cases h
  rfl

include hRoster in
/-- The original Section 11 portion of a CCZ preparation interval is
exactly the future target supply in the same original pad table. -/
theorem originalCCZForestStart_targetFresh_ccz
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (cvqcPrivate2_V lam C) (cvqcPrivate2_Width lam C)) (i : TargetCCZIndex lam C) (x : Qubits ambient) :
    let j := targetOriginalCCZRootEquiv R hJobs i
    let P := R.originalCCZReplayBlock B hJobs j
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let key := B.selectedPadInput R hJobs hDepth s initial
    P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x =
      targetCCZFreshResource R.π (B.originalTargetCCZOrder i)
        (padComponents (Positions (cvqcPrivate2_V lam C)) ∘ (key.ccz i).2) (input.auxiliary i) x := by
  intro j P input key
  let v := cvqcPrivate2_V lam C
  let depth := cvqcPrivate2_D lam C
  let root := R.rootAt j
  let order : Fin (cvqcPrivate2_Last lam C) → Fin 3 → Bool :=
    fun u => targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
  obtain ⟨resources,support,hFrozen,_,_⟩ := targetFrozenResources_exists B R hJobs hRoster.symm hDepth s order
  obtain ⟨bank,_,_⟩ := targetFrozenResource_ccz_rootIndex i B R hJobs hDepth s (order i.val)
    (resources i.val) (support i.val) (hFrozen i.val)
  have hLayoutRoster : root.layout.roster = P.roster := root.rosterEq.trans
    (hRoster.symm.trans (B.originalCCZBlock_roster (hJobs.symm.trans root.jobsEq)).symm)
  let A : TargetCCZAuxiliaryBank v root.before.length depth P.roster :=
    cast (congrArg (TargetCCZAuxiliaryBank v root.before.length depth) hLayoutRoster) bank
  let aux (p : TargetCCZAuxPacket) :=
    let o := A.keyOrigin p
    nativePreparedPacketKeys o.kind v o.bank o.first o.height o.row
  have hAux : aux = padComponents (Positions v) ∘ (key.ccz i).2 := by
    funext p
    exact (cvqcPrivate2_originalFreshCCZAuxPad_cast hLayoutRoster bank p).trans ((B.selectedPadInput_ccz R hJobs hDepth s initial i).2 bank p)
  let first := j.val*cczDistillationNodes depth
  let retained := s.live (targetCCZRootPlacement P hDepth first s) (targetCCZRootOrigin P hDepth first s B.keyDigits)
  have hPlace : input.auxiliary i = P.targetUseFreshPlacement :=
    (B.selectedDecoderRoot_fromLedger R hJobs hRoster hDepth s initial i retained rfl).2.1
  obtain ⟨hStart,_⟩ := targetCCZRootIndex_run_bounds i R hJobs
  have hOrder : B.originalTargetCCZOrder i = targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes) := by
    change targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (FourRosterReplay.secrets B.tapes) =
      targetCCZSecretOrder root.before.length (FourRosterReplay.secrets B.tapes)
    exact congrArg (fun u => targetCCZSecretOrder u (FourRosterReplay.secrets B.tapes)) hStart.symm
  have hPi : PreparationTreeKind.reportPerm v P.π = R.π := by
    change PreparationTreeKind.reportPerm v B.perm = R.π
    rw [hPerm]
    apply Equiv.ext
    intro p
    simp only [PreparationTreeKind.reportPerm,flatTrapPermutation,Equiv.trans_apply,Equiv.symm_apply_apply]
  have h := P.selectedCCZInterval_targetAux gates reports B.keyDigits hSlots A
    (targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes))
    (P.targetSecretOrder_eq_originalJobSecret gates reports B.keyDigits hSlots) x
  change P.originalCCZIntervalTargetAux gates reports B.keyDigits hSlots x =
    targetCCZFreshResource (PreparationTreeKind.reportPerm v P.π)
      (targetCCZSecretOrder root.before.length (FourRosterReplay.secrets P.tapes)) aux P.targetUseFreshPlacement x at h
  rw [h,hPi,← hOrder,hAux,← hPlace]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetData


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 11500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate3_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate3_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate3_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate3_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate3_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate3_Place (Pprep : ℕ → TargetCircuit → Prover) (lam : ℕ) (C : TargetCircuit) :=
  PreparedRosterAddress (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (cvqcPrivate3_Jobs lam C) ↪ Fin (Pprep lam C).n
private abbrev cvqcPrivate3_Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks
private abbrev cvqcPrivate3_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate3_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate3_Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (cvqcPrivate3_V lam C))

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam past : ℕ} {C : TargetCircuit}

/-- Each actual original boundary retains the same target geometry and
order word, together with its own authentic original fresh pad table. -/
structure ProtocolOriginalForestTargetData
    (prior : ClassicalVerifier) (bank retained offset : Str → Str)
    (place : cvqcPrivate3_Place Pprep lam C) (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : cvqcPrivate3_Slots lam C) (A : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C past) (fresh : cvqcPrivate3_Fresh lam C) : Prop where
  view : ProtocolOriginalForestTargetView prior bank retained A
  clock : beforeCCZ.rounds (commonInput lam C)+A.run.horizon = prior.rounds (commonInput lam C)
  place_eq : A.layout.place = place
  orders_eq : ∀ i : TargetCCZIndex lam C,
    targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)
      (protocolDistillationOrderTable lam C (offset (commonInput lam C)).length A.tape) = orders i
  fresh_eq : fresh = targetOriginalFreshPacketPadEquiv (cvqcPrivate3_V lam C) lam C
    (targetOriginalFourPadBanksEquiv (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) lam C
      (A.layout.fourReplay (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) slots).originalRosterKeyTape.1).1
  layout_orders : A.layout.originalTargetCCZOrder = orders

variable {place : cvqcPrivate3_Place Pprep lam C} {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate3_Slots lam C}

/-- Original target data persists when the original node replay
advances along its literal raw history. -/
theorem ProtocolOriginalForestTargetData.extend
    {later : ℕ} {A : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    {B : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C later} {a b : cvqcPrivate3_Fresh lam C}
    (h : ProtocolOriginalForestTargetData prior bank retained offset place orders slots A a)
    (hRun : B.run = A.run) (hLayout : B.layout = A.layout)
    (hTape : B.tape = A.tape) (hPrefix : A.prior <+: B.prior) (hFresh : b = a) :
    ProtocolOriginalForestTargetData prior bank retained offset place orders slots B b := by
  refine ⟨h.view.extend hRun hLayout hTape hPrefix,?_,hLayout ▸ h.place_eq,?_,?_,?_⟩
  · rw [hRun]
    exact h.clock
  · intro i
    rw [hTape]
    exact h.orders_eq i
  · rw [hFresh,hLayout]
    exact h.fresh_eq
  · rw [hLayout]
    exact h.layout_orders

/-- The actual terminal `hEnd` relation of the original physical
suffix consumes the original target data and each live pad witness. -/
theorem ProtocolOriginalForestTargetData.acceptedReader_eq
    {A B : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C past} {freshA freshB : cvqcPrivate3_Fresh lam C}
    (hA : ProtocolOriginalForestTargetData prior bank retained offset place orders slots A freshA)
    (hB : ProtocolOriginalForestTargetData prior bank retained offset place orders slots B freshB)
    (P : Prover) (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hDepth : 0 < cvqcPrivate3_D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (Pprep lam C).n) (member : cvqcPrivate3_Roots R → CCZPublicMembers (cvqcPrivate3_D lam C))
    (hGeometry : A.run.SuffixGeometryOn B.run (past*cvqcPrivate3_Rounds))
    (p : R.originalCCZForestSlots lam C past member → Pad (Positions (cvqcPrivate3_V lam C)))
    (hpA : OriginalCCZBoundaryOnPad R member A p freshA) (hpB : OriginalCCZBoundaryOnPad R member B p freshB) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let clock := st+past*cvqcPrivate3_Rounds
    ∀ count : ℕ, clock+count = prior.rounds x → ∀ a : Path P clock count,
      let τ := adaptiveResourceHistory P A.next clock count a A.prior
      let σ := adaptiveResourceHistory P B.next clock count a B.prior
      let scope := A.run.boundaryPadSlots past (fun j : cvqcPrivate3_Roots A.run =>
        cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate3_D lam C)) A.seed.verifierState)
      ∀ s t, A.run.stateAt split tracks st (Vfy.msgBound x) τ = some s →
        B.run.stateAt split tracks st (Vfy.msgBound x) σ = some t →
        A.run.OriginalBoundaryAgreement B.run past scope s t →
        nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A) (clock+count)
          (targetReadRounds lam C).length τ =
        nativeAcceptedOutputLinear P B.next (protocolOriginalForestTargetOutput B) (clock+count)
          (targetReadRounds lam C).length σ := by
  intro x st clock count hClock
  have hLen : st+(past*cvqcPrivate3_Rounds+count) = st+A.run.horizon :=
    (Nat.add_assoc _ _ _).symm.trans (hClock.trans hA.clock.symm)
  exact protocolOriginalForestTargetOutput_agree P hOut hContext hSeed hRuntime slots hDepth hOffset R member A B
    hA.view hB.view hGeometry (hA.place_eq.trans hB.place_eq.symm)
    (fun i => (hA.orders_eq i).trans (hB.orders_eq i).symm) p freshA freshB hpA hpB hA.fresh_eq hB.fresh_eq
    count hClock (Nat.add_left_cancel hLen).le

/-- The actual retained target data propagates through a genuine
original node replay for every surviving independent physical pad. -/
theorem ProtocolOriginalForestTargetData.replaysNode
    (R : NativeCCZRun (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (Pprep lam C).n)
    (member : cvqcPrivate3_Roots R → CCZPublicMembers (cvqcPrivate3_D lam C))
    (j : cvqcPrivate3_Roots R) (node : CCZTreeNode (cvqcPrivate3_D lam C)) (P : Prover) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x st gates reports split tracks lam C)
      (M : OriginalCCZPhysicalBoundaryFamily R member (k+1) Vfy x st gates reports split tracks lam C)
      (raw : Path P (st+k*cvqcPrivate3_Rounds) cvqcPrivate3_Rounds),
      OriginalCCZPhysicalBoundaryFamily.ReplaysNode R member j node L M raw →
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
      ∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (M.witness p) (M.fresh p) := by
  intro x st gates reports k L M raw hReplay hL p
  obtain ⟨old,hRun,hLayout,hTape,hPrior,hFresh⟩ := hReplay p
  let W := OriginalCCZPhysicalBoundaryFamily.onNode R member j node L old raw
  have hPrefix : (L.witness old).prior <+: (M.witness p).prior := by
    have hRaw : W.prior <+: W.nextTranscript := W.nextTranscript_prefix ▸ List.take_prefix _ _
    exact hPrior.symm ▸ hRaw
  exact (hL old).extend hRun hLayout hTape hPrefix hFresh

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestSelectedObserver


set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 13600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate4_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate4_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate4_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate4_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate4_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate4_O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev cvqcPrivate4_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate4_Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (cvqcPrivate4_V lam C))

/-- The retained original observer supplied by a genuine native CCZ
node reads the full physical target suffix with its strict original
guards. The existential successor keeps the same authentic data. -/
theorem protocolNativeOriginalForest_selectedTargetObserver
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank context seed retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hDepth : 0 < cvqcPrivate4_D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (R : NativeCCZRun (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (Pprep lam C).n) (member : cvqcPrivate4_Roots R → CCZPublicMembers (cvqcPrivate4_D lam C))
    (j : cvqcPrivate4_Roots R) (node : CCZTreeNode (cvqcPrivate4_D lam C))
    (place : PreparedRosterAddress (cvqcPrivate4_V lam C) (cvqcPrivate4_D lam C) (cvqcPrivate4_Jobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (cvqcPrivate4_V lam C) ≤ protocolFourReportSlots lam C) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let v := cvqcPrivate4_V lam C
    let d := cvqcPrivate4_D lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := st+(k+1)*cvqcPrivate4_Rounds
    let count := prior.rounds x-clock
    let remain := (targetReadRounds lam C).length
    let S := R.originalCCZForestSlots lam C k member
    let T := R.originalCCZForestSlots lam C (k+1) member
    let AType := OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x st g r (k+1) split tracks
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D₁ := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let output (A : AType) := protocolOriginalForestTargetOutput A
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x st g r split tracks lam C)
      (raw : Path P (st+k*cvqcPrivate4_Rounds) cvqcPrivate4_Rounds)
      (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (pick : cvqcPrivate4_Labels → Prop),
      let W (p : S → Pad (Positions v)) := onNode R member j node L p raw
      let Admit (p : S → Pad (Positions v)) (s : NativeCCZKeyState v) :=
        (W p).run.stateAt split tracks st (Vfy.msgBound x) (W p).nextTranscript = some s ∧
          cczStateMembers ((W p).root.val*cczDistillationNodes d) s.verifierState (W p).node = (W p).member (W p).root (W p).node
      (∀ n, (cczUseReadWord n).length*(3*7^v) ≤ r) → 36*(3*7^v) ≤ r → 2*(3*7^v) ≤ r →
      (∀ p, (W p).run.π = π) → (∀ p, (W p).publicFields = F) → (∀ p b, (W p).selected b ↔ pick b) →
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
      (∀ p q, (W p).run.SuffixGeometryOn (W q).run ((k+1)*cvqcPrivate4_Rounds)) →
      ∃ read : (T → Pad (Positions v)) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (cvqcPrivate4_O lam C → ℂ),
        (∀ p s, Admit p s →
          let w := W p
          let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member j)
          ∃ A : AType, A.run = w.run ∧ A.layout = w.layout ∧ A.tape = w.tape ∧
            A.prior = w.nextTranscript ∧ A.seed = s ∧
            read (D₁.symm (live,(E p).2)) = nativeAcceptedOutputLinear P A.next (output A) clock (count+remain) A.prior) ∧
        ((∃ p s, Admit p s) →
          ∃ M : OriginalCCZPhysicalBoundaryFamily R member (k+1) Vfy x st g r split tracks lam C,
            ReplaysNode R member j node L M raw ∧
            (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (M.witness p) (M.fresh p)) ∧
            ∀ p, let A := M.witness p
              read p = nativeAcceptedOutputLinear P A.next (output A) clock (count+remain) A.prior) := by
  intro x st g r v d k clock count remain S T AType E D₁ output L raw π F pick W Admit hUse hSyn hBell
    hCode hFields hPick hData hGeometry
  let OnPath (A : AType) (fresh : cvqcPrivate4_Fresh lam C) :=
    ∃ p : S → Pad (Positions v), A.run = (W p).run ∧ A.layout = (W p).layout ∧ A.tape = (W p).tape ∧
      A.prior = (W p).nextTranscript ∧ fresh = L.fresh p
  have pathData (A : AType) (fresh : cvqcPrivate4_Fresh lam C) (h : OnPath A fresh) :
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots A fresh := by
    obtain ⟨p,hRun,hLayout,hTape,hPrior',hFresh⟩ := h
    have hPref : (L.witness p).prior <+: A.prior := by
      have hp : (W p).prior <+: (W p).nextTranscript := (W p).nextTranscript_prefix ▸ List.take_prefix _ _
      exact hPrior'.symm ▸ hp
    exact (hData p).extend hRun hLayout hTape hPref hFresh
  have finish (A : AType) (fresh : cvqcPrivate4_Fresh lam C) (h : OnPath A fresh) : clock+count = prior.rounds x := by
    have hRoom := (pathData A fresh h).clock
    have hStart : clock ≤ st+A.run.horizon := by
      refine Nat.add_le_add_left ?_ st
      have hRank : k+1 ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
      have hJobs : A.run.jobs = R.jobs := A.jobs.trans L.originalJobs.symm
      have hNodes : A.run.nodes = R.nodes :=
        congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes d) hJobs
      change (k+1)*cvqcPrivate4_Rounds ≤ A.run.nodes*cvqcPrivate4_Rounds
      rw [hNodes]
      exact Nat.mul_le_mul_right _ hRank
    have hAfter : clock ≤ prior.rounds x := hStart.trans hRoom.le
    exact Nat.add_sub_of_le hAfter
  have hLen (A : AType) (fresh : cvqcPrivate4_Fresh lam C) (ha : OnPath A fresh) : (k+1)*cvqcPrivate4_Rounds+count ≤ A.run.horizon := by
    apply Nat.le_of_eq
    apply Nat.add_left_cancel (n := st)
    exact (Nat.add_assoc _ _ _).symm.trans ((finish A fresh ha).trans (pathData A fresh ha).clock.symm)
  have hGeom (A B : AType) (f g : cvqcPrivate4_Fresh lam C) (ha : OnPath A f) (hb : OnPath B g) :
      A.run.SuffixGeometryOn B.run ((k+1)*cvqcPrivate4_Rounds) := by
    obtain ⟨p,hRunA,_,_,_,_⟩ := ha
    obtain ⟨q,hRunB,_,_,_,_⟩ := hb
    rw [hRunA,hRunB]
    exact hGeometry p q
  have hReject (A : AType) (fresh : cvqcPrivate4_Fresh lam C) (ha : OnPath A fresh) :=
    protocolOriginalForestTargetOutput_reject P A (pathData A fresh ha).view (hPrior A.tape) count (finish A fresh ha)
  have hEnd (A B : AType) (p : T → Pad (Positions v)) (f g : cvqcPrivate4_Fresh lam C)
      (ha : OnPath A f) (hb : OnPath B g)
      (hp : OriginalCCZBoundaryOnPad R member A p f) (hq : OriginalCCZBoundaryOnPad R member B p g) :=
    (pathData A f ha).acceptedReader_eq (pathData B g hb) P hOut hContext hSeed hRuntime hDepth hOffset R member
      (hGeom A B f g ha hb) p hp hq count (finish A f ha)
  obtain ⟨read,hRead,hSucc⟩ := selectedObserver_exists R member j node L raw π F pick hUse hSyn hBell hCode hFields hPick
    count remain output hLen hGeom hReject hEnd
  refine ⟨read,?_,?_⟩
  · intro p s hs
    obtain ⟨A,_,hR⟩ := hRead p s hs
    exact ⟨A,hR⟩
  · intro h
    obtain ⟨M,hReplay,hr⟩ := hSucc h
    exact ⟨M,hReplay,ProtocolOriginalForestTargetData.replaysNode R member j node P L M raw hReplay hData,hr⟩

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPositiveObserver


set_option autoImplicit false
set_option maxHeartbeats 2050000
set_option maxRecDepth 13600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate5_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate5_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate5_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate5_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate5_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate5_O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev cvqcPrivate5_Labels := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate5_Fresh (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C → Pad (Positions (cvqcPrivate5_V lam C))

/-- The literal original selected target observer is positive and
trace-contractive on every surviving pad assignment, with zero on
the case where the original node has no admitted continuation. -/
theorem protocolNativeOriginalForest_selectedTargetObserver_positive
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank context seed retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hDepth : 0 < cvqcPrivate5_D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (R : NativeCCZRun (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (Pprep lam C).n) (member : cvqcPrivate5_Roots R → CCZPublicMembers (cvqcPrivate5_D lam C))
    (j : cvqcPrivate5_Roots R) (node : CCZTreeNode (cvqcPrivate5_D lam C))
    (place : PreparedRosterAddress (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) (cvqcPrivate5_Jobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (cvqcPrivate5_V lam C) ≤ protocolFourReportSlots lam C) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let v := cvqcPrivate5_V lam C
    let d := cvqcPrivate5_D lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := st+(k+1)*cvqcPrivate5_Rounds
    let count := prior.rounds x-clock
    let remain := (targetReadRounds lam C).length
    let S := R.originalCCZForestSlots lam C k member
    let T := R.originalCCZForestSlots lam C (k+1) member
    let AType := OriginalCCZBoundaryRealization v d (Pprep lam C).n lam C Vfy x st g r (k+1) split tracks
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) member j node tracks
    let D₁ := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) member j node
    let output (A : AType) := protocolOriginalForestTargetOutput A
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x st g r split tracks lam C)
      (raw : Path P (st+k*cvqcPrivate5_Rounds) cvqcPrivate5_Rounds)
      (π : Equiv.Perm (Positions v)) (F : NativePacketPathFields P.n) (pick : cvqcPrivate5_Labels → Prop),
      let W (p : S → Pad (Positions v)) := onNode R member j node L p raw
      let Admit (p : S → Pad (Positions v)) (s : NativeCCZKeyState v) :=
        (W p).run.stateAt split tracks st (Vfy.msgBound x) (W p).nextTranscript = some s ∧
          cczStateMembers ((W p).root.val*cczDistillationNodes d) s.verifierState (W p).node = (W p).member (W p).root (W p).node
      (∀ n, (cczUseReadWord n).length*(3*7^v) ≤ r) → 36*(3*7^v) ≤ r → 2*(3*7^v) ≤ r →
      (∀ p, (W p).run.π = π) → (∀ p, (W p).publicFields = F) → (∀ p b, (W p).selected b ↔ pick b) →
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
      (∀ p q, (W p).run.SuffixGeometryOn (W q).run ((k+1)*cvqcPrivate5_Rounds)) →
      ∃ read : (T → Pad (Positions v)) → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (cvqcPrivate5_O lam C → ℂ),
        (∀ p s, Admit p s →
          let w := W p
          let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (member j)
          ∃ A : AType, A.run = w.run ∧ A.layout = w.layout ∧ A.tape = w.tape ∧
            A.prior = w.nextTranscript ∧ A.seed = s ∧
            read (D₁.symm (live,(E p).2)) = nativeAcceptedOutputLinear P A.next (output A) clock (count+remain) A.prior) ∧
        ((∃ p s, Admit p s) →
          ∃ M : OriginalCCZPhysicalBoundaryFamily R member (k+1) Vfy x st g r split tracks lam C,
            ReplaysNode R member j node L M raw ∧
            (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (M.witness p) (M.fresh p)) ∧
            ∀ p, let A := M.witness p
              read p = nativeAcceptedOutputLinear P A.next (output A) clock (count+remain) A.prior) ∧
        (∀ p, NativeAcceptedOutputLinear.Positive (read p)) := by
  intro x st g r v d k clock count remain S T AType E D₁ output L raw π F pick W Admit hUse hSyn hBell
    hCode hFields hPick hData hGeometry
  obtain ⟨read,hRead,hSucc⟩ := protocolNativeOriginalForest_selectedTargetObserver P hOut hContext hSeed hRuntime
    hDepth hOffset hPrior R member j node place orders slots L raw π F pick hUse hSyn hBell hCode hFields hPick hData hGeometry
  let admits := ∃ p s, Admit p s
  have hActual (ha : admits) (p : T → Pad (Positions v)) :
      ∃ (next : Transcript → Str) (result : Transcript → Option (cvqcPrivate5_O lam C)) (first rounds : ℕ) (past : Transcript),
        read p = nativeAcceptedOutputLinear P next result first rounds past := by
    obtain ⟨M,_,_,hNative⟩ := hSucc ha
    let A := M.witness p
    exact ⟨A.next,output A,clock,count+remain,A.prior,hNative p⟩
  obtain ⟨chosen,hEqual,hPositive⟩ := nativeAcceptedOutputLinear_choosePositive P admits read hActual
  refine ⟨chosen,?_,?_,hPositive⟩
  · intro p s hp
    have he := hEqual ⟨p,s,hp⟩
    simpa only [he] using hRead p s hp
  · intro h
    have he := hEqual h
    simpa only [he] using hSucc h

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestNodeRead


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13800
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate6_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate6_O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev cvqcPrivate6_Pick := Fin 14 → Fin 3 → Bool

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam k : ℕ} {C : TargetCircuit}

private abbrev cvqcPrivate6_Boundary (k : ℕ) :=
  OriginalCCZBoundaryRealization (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) k split tracks

/-- A failed original node already forces rejection on the full
verifier transcript, including at the original target decoder. -/
theorem protocolOriginalForestTargetOutput_reject_of_prefix
    (A : cvqcPrivate6_Boundary (Vfy := Vfy) (beforeCCZ := beforeCCZ) (Pprep := Pprep) (split := split) (tracks := tracks)
      (lam := lam) (C := C) k)
    (hView : ProtocolOriginalForestTargetView prior bank retained A)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (τ : Transcript) (hHead : A.prior <+: τ) (hRoom : τ.length ≤ prior.rounds (commonInput lam C))
    (hState : A.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) τ = none) :
    ∀ tr, τ <+: tr → protocolOriginalForestTargetOutput A tr = none := by
  intro tr hTr
  let x := commonInput lam C
  let cut := prior.rounds x
  by_cases ho : (Vfy.output (Vfy.view x A.tape tr)).isSome = true
  · have hTaken : (tr.take cut).take τ.length = τ := by
      rw [List.take_take,Nat.min_eq_left hRoom]
      exact (List.prefix_iff_eq_take.mp hTr).symm
    have hPref : A.prior <+: tr.take cut := hHead.trans (hTaken ▸ List.take_prefix _ _)
    have hComplete : (A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) (tr.take cut)).isSome = true := by
      have hp := hPrior A.tape tr ho
      rw [(hView.read (tr.take cut) hPref).2.2] at hp
      simpa only [Option.isSome_map] using hp
    have hPrefixState := A.run.stateAt_prefix_isSome split tracks (beforeCCZ.rounds x) (Vfy.msgBound x)
      τ.length (tr.take cut) hComplete
    rw [hTaken,hState] at hPrefixState
    cases hPrefixState
  · have hz : Vfy.output (Vfy.view x A.tape tr) = none := by
      cases h : Vfy.output (Vfy.view x A.tape tr) <;> simp_all
    unfold protocolOriginalForestTargetOutput
    rw [hz]
    rfl

private theorem cvqcPrivate6_history_at_cast_start {P : Prover} {l r count : ℕ} (h : l = r)
    (next : Transcript → Str) (q : Transcript) (raw : Path P l count) :
    adaptiveResourceHistory P next r count (h ▸ raw) q = adaptiveResourceHistory P next l count raw q := by
  cases h
  rfl

variable (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (Pprep lam C).n) (member : cvqcPrivate6_Roots R → CCZPublicMembers (cvqcPrivate6_D lam C))
variable (j : cvqcPrivate6_Roots R) (node : CCZTreeNode (cvqcPrivate6_D lam C))

private abbrev cvqcPrivate6_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate6_startClock := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate6_Gates (lam : ℕ) (C : TargetCircuit) := protocolFourGateSlots lam C
private abbrev cvqcPrivate6_Reports (lam : ℕ) (C : TargetCircuit) := protocolFourReportSlots lam C
private abbrev cvqcPrivate6_Pads (m : cvqcPrivate6_Roots R → CCZPublicMembers (cvqcPrivate6_D lam C)) (i : ℕ) :=
  R.originalCCZForestSlots lam C i m → Pad (Positions (cvqcPrivate6_V lam C))

variable (L : OriginalCCZPhysicalBoundaryFamily R member (cvqcPrivate6_rank R j node) Vfy (commonInput lam C)
  (cvqcPrivate6_startClock (beforeCCZ := beforeCCZ) (lam := lam) (C := C)) (cvqcPrivate6_Gates lam C) (cvqcPrivate6_Reports lam C) split tracks lam C)

private theorem cvqcPrivate6_onNode_nextHistory {P : Prover}
    (p : cvqcPrivate6_Pads R member (cvqcPrivate6_rank R j node))
    (a : Path P (beforeCCZ.rounds (commonInput lam C)+cvqcPrivate6_rank R j node*cvqcPrivate6_Rounds) cvqcPrivate6_Rounds) :
    (onNode R member j node L p a).nextTranscript =
      adaptiveResourceHistory P (L.witness p).next (beforeCCZ.rounds (commonInput lam C)+cvqcPrivate6_rank R j node*cvqcPrivate6_Rounds) cvqcPrivate6_Rounds a
        (L.witness p).prior := by
  let A := L.witness p
  let W := onNode R member j node L p a
  let t := R.originalCCZRootIndexEquiv A.run (L.originalJobs.trans A.jobs.symm) j
  let st := beforeCCZ.rounds (commonInput lam C)
  have h := R.literalForestNodeEquiv_of_jobs A.run (L.originalJobs.trans A.jobs.symm) j node
  have hClock : st+cvqcPrivate6_rank R j node*cvqcPrivate6_Rounds = st+(A.run.literalForestNodeEquiv (t,node)).val*cvqcPrivate6_Rounds :=
    congrArg (fun r : ℕ => st+r*cvqcPrivate6_Rounds) h
  change adaptiveResourceHistory P A.next _ cvqcPrivate6_Rounds (hClock ▸ a) A.prior = _
  exact cvqcPrivate6_history_at_cast_start hClock A.next A.prior a

/-- Rejected raw node paths contribute the zero reader in the literal
original CCZ chronology. -/
theorem protocolOriginalForestTarget_nodeReject
    {P : Prover}
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (place : PreparedRosterAddress (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool)
    (slots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourGateSlots lam C ∧
      3*k.resourceRows (cvqcPrivate6_V lam C) ≤ protocolFourReportSlots lam C)
    (hData : ∀ p : cvqcPrivate6_Pads R member (cvqcPrivate6_rank R j node),
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let k := cvqcPrivate6_rank R j node
    let clock := st+k*cvqcPrivate6_Rounds
    ∀ (p : cvqcPrivate6_Pads R member k) (a : Path P clock cvqcPrivate6_Rounds),
      let w := L.witness p
      let τ := adaptiveResourceHistory P w.next clock cvqcPrivate6_Rounds a w.prior
      w.run.stateAt split tracks st (Vfy.msgBound x) τ = none →
      ∀ tr, τ <+: tr → protocolOriginalForestTargetOutput w tr = none := by
  intro x st k clock p a w τ hState
  have hLen : τ.length = st+(k+1)*cvqcPrivate6_Rounds := by
    rw [adaptiveResourceHistory_length,w.length,Nat.succ_mul,Nat.add_assoc]
  have hNodes : R.nodes = w.run.nodes :=
    congrArg (fun jobs => (cczRootJobIndices jobs).length*cczDistillationNodes (cvqcPrivate6_D lam C))
      (L.originalJobs.trans w.jobs.symm)
  have hRank : k+1 ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  have hCut : τ.length ≤ st+w.run.horizon := by
    rw [hLen,NativeCCZRun.horizon,← hNodes]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hRank) _
  exact protocolOriginalForestTargetOutput_reject_of_prefix w (hData p).view hPrior τ
    (List.prefix_append _ _) (hCut.trans (hData p).clock.le) hState

/-- On the actual selected member and original retained keys, the
chosen positive observer reads precisely the same verifier output
after this node and the remaining original protocol rounds. -/
theorem protocolOriginalForestTarget_selectedReader
    {P : Prover} (read : Path P (beforeCCZ.rounds (commonInput lam C)+cvqcPrivate6_rank R j node*cvqcPrivate6_Rounds) cvqcPrivate6_Rounds →
      (m : cvqcPrivate6_Pick) → cvqcPrivate6_Pads R (currentMember R member j node m) (cvqcPrivate6_rank R j node+1) →
      Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (cvqcPrivate6_O lam C → ℂ)) :
    let x := commonInput lam C
    let st := beforeCCZ.rounds x
    let k := cvqcPrivate6_rank R j node
    let clock := st+k*cvqcPrivate6_Rounds
    let next := st+(k+1)*cvqcPrivate6_Rounds
    let count := prior.rounds x-next
    let remain := (targetReadRounds lam C).length
    let W (p : cvqcPrivate6_Pads R member k) := L.witness p
    let Cut (m : cvqcPrivate6_Pick) := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node tracks
    let Later (m : cvqcPrivate6_Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node
    (∀ (a : Path P clock cvqcPrivate6_Rounds) (m : cvqcPrivate6_Pick) (q : cvqcPrivate6_Pads R (currentMember R member j node m) k) (s : NativeCCZKeyState (cvqcPrivate6_V lam C)),
      let B := selectedFamily R member j node L m
      let w := onNode R (currentMember R member j node m) j node B q a
      let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (currentMember R member j node m j)
      w.run.stateAt split tracks st (Vfy.msgBound x) w.nextTranscript = some s →
      cczStateMembers (w.root.val*cczDistillationNodes (cvqcPrivate6_D lam C)) s.verifierState w.node = w.member w.root w.node →
      ∃ A : cvqcPrivate6_Boundary (Vfy := Vfy) (beforeCCZ := beforeCCZ) (Pprep := Pprep) (split := split) (tracks := tracks)
          (lam := lam) (C := C) (k+1),
        A.tape = w.tape ∧ A.prior = w.nextTranscript ∧
        read a m ((Later m).symm (live,((Cut m) q).2)) =
          nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A) next (count+remain) A.prior) →
    ∀ (p : cvqcPrivate6_Pads R member k) (a : Path P clock cvqcPrivate6_Rounds) (s : NativeCCZKeyState (cvqcPrivate6_V lam C)),
      let w := W p
      let τ := adaptiveResourceHistory P w.next clock cvqcPrivate6_Rounds a w.prior
      let e := R.originalCCZRootIndexEquiv w.run (L.originalJobs.trans w.jobs.symm)
      let m := cczStateMembers ((e j).val*cczDistillationNodes (cvqcPrivate6_D lam C)) s.verifierState node
      let q := selectedPadEquiv R member j node lam C m p
      let live := (w.run.originalCCZReplayBlock w.layout w.jobs (e j)).liveTreePad w.layout.keyDigits s ∘
        node.retainedPacket (currentMember R member j node m j)
      w.run.stateAt split tracks st (Vfy.msgBound x) τ = some s →
      read a m ((Later m).symm (live,((Cut m) q).2)) =
        nativeAcceptedOutputLinear P w.next (protocolOriginalForestTargetOutput w) (clock+cvqcPrivate6_Rounds) (count+remain) τ := by
  intro x st k clock next count remain W Cut Later hRead p a s w τ e m q live hGuard
  let chosen := currentMember R member j node m
  let B := selectedFamily R member j node L m
  let z := B.witness q
  let b := onNode R chosen j node B q a
  have hz : z = w := selectedFamily_witness R member j node L m p
  have hbRun : b.run = z.run := rfl
  have hbTape : b.tape = z.tape := rfl
  have hbLayout : b.layout = z.layout := rfl
  have hTr : b.nextTranscript = τ := by
    change (onNode R chosen j node B q a).nextTranscript = _
    rw [cvqcPrivate6_onNode_nextHistory R chosen j node B q a]
    exact congrArg (fun x => adaptiveResourceHistory P x.next clock cvqcPrivate6_Rounds a x.prior) hz
  have hState : b.run.stateAt split tracks st (Vfy.msgBound x) b.nextTranscript = some s := by
    rw [hbRun,hz,hTr]
    exact hGuard
  have hm : cczStateMembers (b.root.val*cczDistillationNodes (cvqcPrivate6_D lam C)) s.verifierState b.node =
      b.member b.root b.node := by
    have hIndex : b.root.val = (e j).val := rfl
    have hMember : b.member b.root = chosen j := witnessMember_root R chosen j node B q
    rw [hIndex,hMember]
    exact (currentMember_at R member j node m).symm
  have hLive : b.nativeLayout.liveTreePad b.layout.keyDigits s ∘ node.retainedPacket (chosen j) = live := by
    have he : b.nativeLayout.liveTreePad b.layout.keyDigits s =
        (z.run.originalCCZReplayBlock z.layout z.jobs (R.originalCCZRootIndexEquiv z.run (B.originalJobs.trans z.jobs.symm) j)).liveTreePad z.layout.keyDigits s := rfl
    rw [he]
    exact congrArg (fun x => (x.run.originalCCZReplayBlock x.layout x.jobs
      (R.originalCCZRootIndexEquiv x.run (L.originalJobs.trans x.jobs.symm) j)).liveTreePad x.layout.keyDigits s ∘
        node.retainedPacket (chosen j)) hz
  obtain ⟨A,hTape,hPast,hA⟩ := hRead a m q s hState hm
  have hC : next = clock+cvqcPrivate6_Rounds := by dsimp only [next,clock]; rw [Nat.succ_mul,Nat.add_assoc]
  have hSender : A.next = w.next := by
    unfold OriginalCCZBoundaryRealization.next
    rw [hTape,hbTape,hz]
  have hOutput : protocolOriginalForestTargetOutput A = protocolOriginalForestTargetOutput w := by
    funext tr
    unfold protocolOriginalForestTargetOutput
    rw [hTape,hbTape,hz]
  rw [hLive,hSender,hOutput,hC,hPast,hTr] at hA
  exact hA

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestNodeCells


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 15600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate7_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate7_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate7_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate7_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate7_O (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length
private abbrev cvqcPrivate7_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate7_Label := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate7_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate7_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate7_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) (Pprep lam C).n) (member : cvqcPrivate7_Roots R → CCZPublicMembers (cvqcPrivate7_D lam C))
variable (j : cvqcPrivate7_Roots R) (node : CCZTreeNode (cvqcPrivate7_D lam C))

private abbrev cvqcPrivate7_x := commonInput lam C
private abbrev cvqcPrivate7_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate7_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate7_clock := cvqcPrivate7_start beforeCCZ lam C+cvqcPrivate7_rank R j node*cvqcPrivate7_Rounds
private abbrev cvqcPrivate7_nextClock := cvqcPrivate7_start beforeCCZ lam C+(cvqcPrivate7_rank R j node+1)*cvqcPrivate7_Rounds
private abbrev cvqcPrivate7_tail := prior.rounds (commonInput lam C)-cvqcPrivate7_nextClock (beforeCCZ := beforeCCZ) R j node+(targetReadRounds lam C).length
private abbrev cvqcPrivate7_Gates := protocolFourGateSlots lam C
private abbrev cvqcPrivate7_Reports := protocolFourReportSlots lam C
private abbrev cvqcPrivate7_Pads (m : cvqcPrivate7_Roots R → CCZPublicMembers (cvqcPrivate7_D lam C)) (i : ℕ) :=
  R.originalCCZForestSlots lam C i m → Pad (Positions (cvqcPrivate7_V lam C))
private abbrev cvqcPrivate7_BFamily (m : cvqcPrivate7_Roots R → CCZPublicMembers (cvqcPrivate7_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate7_start beforeCCZ lam C) (cvqcPrivate7_Gates (lam := lam) (C := C))
    (cvqcPrivate7_Reports (lam := lam) (C := C)) split tracks lam C
private abbrev cvqcPrivate7_Boundary (k : ℕ) :=
  OriginalCCZBoundaryRealization (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (cvqcPrivate7_start beforeCCZ lam C) (cvqcPrivate7_Gates (lam := lam) (C := C)) (cvqcPrivate7_Reports (lam := lam) (C := C)) k split tracks

variable (L : cvqcPrivate7_BFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member (cvqcPrivate7_rank R j node))
variable (place : PreparedRosterAddress (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate7_Slots lam C)

private abbrev cvqcPrivate7_W (a : Path P (cvqcPrivate7_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate7_Rounds) (m : cvqcPrivate7_Pick)
    (p : cvqcPrivate7_Pads R (currentMember R member j node m) (cvqcPrivate7_rank R j node)) :=
  onNode R (currentMember R member j node m) j node (selectedFamily R member j node L m) p a

private abbrev cvqcPrivate7_Admit (a : Path P (cvqcPrivate7_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate7_Rounds) (m : cvqcPrivate7_Pick)
    (p : cvqcPrivate7_Pads R (currentMember R member j node m) (cvqcPrivate7_rank R j node)) (s : NativeCCZKeyState (cvqcPrivate7_V lam C)) : Prop :=
  let w := cvqcPrivate7_W R member j node L a m p
  w.run.stateAt split tracks (cvqcPrivate7_start beforeCCZ lam C) (Vfy.msgBound (commonInput lam C)) w.nextTranscript = some s ∧
    cczStateMembers (w.root.val*cczDistillationNodes (cvqcPrivate7_D lam C)) s.verifierState w.node = w.member w.root w.node

/-- The actual positive reader at one original raw and disclosed
member. Every admitted pad sample has the same next reader after
transport to the actual live original key. -/
structure OriginalForestPositiveNodeCell
    (a : Path P (cvqcPrivate7_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate7_Rounds) (m : cvqcPrivate7_Pick) where
  read : cvqcPrivate7_Pads R (currentMember R member j node m) (cvqcPrivate7_rank R j node+1) →
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (cvqcPrivate7_O lam C → ℂ)
  reads : ∀ p s, cvqcPrivate7_Admit R member j node L a m p s →
    let w := cvqcPrivate7_W R member j node L a m p
    let live := w.nativeLayout.liveTreePad w.layout.keyDigits s ∘ node.retainedPacket (currentMember R member j node m j)
    let E := R.originalCCZForestCutPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node tracks
    let F := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (currentMember R member j node m) j node
    ∃ A : cvqcPrivate7_Boundary (Vfy := Vfy) (beforeCCZ := beforeCCZ) (Pprep := Pprep) (split := split) (tracks := tracks)
        (lam := lam) (C := C) (cvqcPrivate7_rank R j node+1),
      A.tape = w.tape ∧ A.prior = w.nextTranscript ∧
      read (F.symm (live,(E p).2)) = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
        (cvqcPrivate7_nextClock (beforeCCZ := beforeCCZ) R j node) (cvqcPrivate7_tail (beforeCCZ := beforeCCZ) (prior := prior) R j node) A.prior
  successor : (∃ p s, cvqcPrivate7_Admit R member j node L a m p s) →
    ∃ M : cvqcPrivate7_BFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
        R (currentMember R member j node m) (cvqcPrivate7_rank R j node+1),
      ReplaysNode R (currentMember R member j node m) j node (selectedFamily R member j node L m) M a ∧
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (M.witness p) (M.fresh p)) ∧
      ∀ p, let A := M.witness p
        read p = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
          (cvqcPrivate7_nextClock (beforeCCZ := beforeCCZ) R j node) (cvqcPrivate7_tail (beforeCCZ := beforeCCZ) (prior := prior) R j node) A.prior
  positive : ∀ p, NativeAcceptedOutputLinear.Positive (read p)
  zero_of_not_admitted : (¬ ∃ p s, cvqcPrivate7_Admit R member j node L a m p s) → ∀ p, read p = 0

/-- A raw reply and disclosed member really occur on a compatible
original occupied-pad assignment. -/
def OriginalForestPositiveNodeCell.admitted {a : Path P (cvqcPrivate7_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate7_Rounds} {m : cvqcPrivate7_Pick}
    (_ : OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node L place orders slots a m) : Prop :=
  ∃ p s, cvqcPrivate7_Admit R member j node L a m p s

private theorem cvqcPrivate7_selectedFamily_fromPad (m : cvqcPrivate7_Pick) (q : cvqcPrivate7_Pads R (currentMember R member j node m) (cvqcPrivate7_rank R j node)) :
    let B := selectedFamily R member j node L m
    let p := (selectedPadEquiv R member j node lam C m).symm q
    B.witness q = L.witness p ∧ B.fresh q = L.fresh p := by
  intro B p
  let e := selectedPadEquiv R member j node lam C m
  have hw : B.witness (e p) = L.witness p := selectedFamily_witness R member j node L m p
  have hf : B.fresh (e p) = L.fresh p := by
    let t := Equiv.setCongr (R.originalCCZForestSlots_eq_of_pastMembers (lam := lam) (C := C)
      (cvqcPrivate7_rank R j node) member (currentMember R member j node m) (currentMember_past R member j node m))
    change L.fresh (fun i => p (t.symm (t i))) = L.fresh p
    exact congrArg L.fresh (funext fun i => congrArg p (t.symm_apply_apply i))
  rw [e.apply_symm_apply q] at hw hf
  exact ⟨hw,hf⟩

/-- Choose the literal positive continuation on each physical member
and raw word using the common original placement and actual order table. -/
noncomputable def originalForestPositiveNodeCell
    (hOut : C.outW.Nodup) (hContext : TargetFrontContextSpec prior.rounds bank context)
    (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks)
    (hDepth : 0 < cvqcPrivate7_D lam C) (hOffset : offset (commonInput lam C) = unary (offset (commonInput lam C)).length)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (hUse : ∀ n, (cczUseReadWord n).length*(3*7^cvqcPrivate7_V lam C) ≤ cvqcPrivate7_Reports (lam := lam) (C := C))
    (hSyn : 36*(3*7^cvqcPrivate7_V lam C) ≤ cvqcPrivate7_Reports (lam := lam) (C := C))
    (hBell : 2*(3*7^cvqcPrivate7_V lam C) ≤ cvqcPrivate7_Reports (lam := lam) (C := C))
    (hData : ∀ p : cvqcPrivate7_Pads R member (cvqcPrivate7_rank R j node),
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p))
    (hGeometry : L.HasGeometry) (hOrders : ∀ p, (L.witness p).run.orders = R.orders)
    (a : Path P (cvqcPrivate7_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate7_Rounds) (m : cvqcPrivate7_Pick) :
    OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node L place orders slots a m := by
  let chosen := currentMember R member j node m
  let B := selectedFamily R member j node L m
  let z : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node) := fun _ => ⟨0,0⟩
  let w := cvqcPrivate7_W R member j node L a m
  let rawFields := (w z).publicFields
  let pick (b : cvqcPrivate7_Label) := (w z).selected b
  have hB (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) := cvqcPrivate7_selectedFamily_fromPad R member j node L m p
  have hDataB (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) :
      ProtocolOriginalForestTargetData prior bank retained offset place orders slots (B.witness p) (B.fresh p) := by
    rw [(hB p).1,(hB p).2]
    exact hData _
  have hGeomB : B.HasGeometry := fun p => by rw [(hB p).1]; exact hGeometry _
  have hOrderB (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) : (w p).run.orders = R.orders := by
    change (B.witness p).run.orders = R.orders
    rw [(hB p).1]
    exact hOrders _
  have hCode (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) : (w p).run.π = R.π := (hGeomB p).perm.symm
  have hFields (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) : (w p).publicFields = rawFields :=
    onNode_fields_of_geometry (j := j) (node := node) B a hGeomB p z
  have hPick (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) (b : cvqcPrivate7_Label) : (w p).selected b ↔ pick b := by
    let root := fun p => R.originalCCZRootIndexEquiv (w p).run (B.originalJobs.trans (w p).jobs.symm) j
    have hLength (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) : (R.rootAt j).before.length = ((w p).run.rootAt (root p)).before.length :=
      (hGeomB p).otherRoot_beforeLength j
    have hOrder (p : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) : (w p).order = (w z).order := by
      funext i g
      change (w p).run.orders.getD (cczUseControlJob (firstNodeJob ((w p).run.rootAt (root p)).before node) i g) false =
        (w z).run.orders.getD (cczUseControlJob (firstNodeJob ((w z).run.rootAt (root z)).before node) i g) false
      rw [hOrderB p,hOrderB z,firstNodeJob,firstNodeJob,←hLength p,←hLength z]
    have hp : (w p).member (w p).root = chosen j := witnessMember_root R chosen j node B p
    have hz : (w z).member (w z).root = chosen j := witnessMember_root R chosen j node B z
    change (∀ i, (w p).member (w p).root node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) ((w p).order i)) ↔
      (∀ i, (w z).member (w z).root node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) ((w z).order i))
    rw [hOrder p,hp,hz]
  have hFuture (p q : cvqcPrivate7_Pads R chosen (cvqcPrivate7_rank R j node)) :
      (w p).run.SuffixGeometryOn (w q).run ((cvqcPrivate7_rank R j node+1)*cvqcPrivate7_Rounds) :=
    ((hGeomB p).pair (hGeomB q)).mono (Nat.mul_le_mul_right _ (Nat.le_succ _))
  let h := protocolNativeOriginalForest_selectedTargetObserver_positive P hOut hContext hSeed hRuntime
    hDepth hOffset hPrior R chosen j node place orders slots B a R.π rawFields pick hUse hSyn hBell
    hCode hFields hPick hDataB hFuture
  by_cases ha : ∃ p s, cvqcPrivate7_Admit R member j node L a m p s
  · exact ⟨h.choose,fun p s hs => by
      obtain ⟨A,_,_,ht,hp,_,hr⟩ := h.choose_spec.1 p s hs
      exact ⟨A,ht,hp,hr⟩,h.choose_spec.2.1,h.choose_spec.2.2,fun hn => (hn ha).elim⟩
  · refine ⟨fun _ => 0,fun p s hs => (ha ⟨p,s,hs⟩).elim,fun h => (ha h).elim,?_,fun _ _ => rfl⟩
    intro p ρ hρ
    refine ⟨fun _ => by simp,?_⟩
    simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).1

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestNodeAverage


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 15100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate8_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate8_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate8_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate8_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate8_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate8_Label := (Fin 14 → UseDecodedRecord) × (Fin 11 → BellLabel)
private abbrev cvqcPrivate8_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate8_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate8_V lam C) ≤ protocolFourReportSlots lam C

/-- At each admissible original node the remaining round count is the
node itself followed by the exact original CCZ and target suffix. -/
theorem originalForest_nodeRemaining
    {prior beforeCCZ : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit} {ambient : ℕ}
    (R : NativeCCZRun (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) ambient) (j : cvqcPrivate8_Roots R) (node : CCZTreeNode (cvqcPrivate8_D lam C))
    (hClock : beforeCCZ.rounds (commonInput lam C)+R.horizon = prior.rounds (commonInput lam C)) :
    let x := commonInput lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := beforeCCZ.rounds x+k*cvqcPrivate8_Rounds
    let next := beforeCCZ.rounds x+(k+1)*cvqcPrivate8_Rounds
    let remain := (targetReadRounds lam C).length
    cvqcPrivate8_Rounds+(prior.rounds x-next+remain) = prior.rounds x-clock+remain := by
  intro x k clock next remain
  have hNext : next = clock+cvqcPrivate8_Rounds := by dsimp only [next,clock]; rw [Nat.succ_mul,Nat.add_assoc]
  have hRank : k+1 ≤ R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  have hLe : next ≤ prior.rounds x := by
    rw [← hClock]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hRank) _
  omega

/-- Split the exact original target-decoded forest read into the real
node outcomes, physical public members, and original next-pad average.
Each local reader carries its authentic next boundary and is positive. -/
theorem protocolNativeOriginalForest_nodeAverage
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (P : Prover)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (R : NativeCCZRun (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (Pprep lam C).n) (member : cvqcPrivate8_Roots R → CCZPublicMembers (cvqcPrivate8_D lam C))
    (j : cvqcPrivate8_Roots R) (node : CCZTreeNode (cvqcPrivate8_D lam C))
    (place : PreparedRosterAddress (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate8_Slots lam C)
    {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (cvqcPrivate8_V lam C) (cvqcPrivate8_D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place) :
    let x := commonInput lam C
    let v := cvqcPrivate8_V lam C
    let d := cvqcPrivate8_D lam C
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := start+k*cvqcPrivate8_Rounds
    let next := start+(k+1)*cvqcPrivate8_Rounds
    let remain := prior.rounds x-next+(targetReadRounds lam C).length
    let S := R.originalCCZForestSlots lam C k member → Pad (Positions v)
    let chosen (m : cvqcPrivate8_Pick) := currentMember R member j node m
    let T (m : cvqcPrivate8_Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x start g r split tracks lam C),
    let A (m : cvqcPrivate8_Pick) := selectedFamily R member j node L m
    let z (m : cvqcPrivate8_Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : cvqcPrivate8_Pick) (a : Path P clock cvqcPrivate8_Rounds) := onNode R (chosen m) j node (A m) (z m) a
    let E (m : cvqcPrivate8_Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    L.HasGeometry →
    (∀ p : S, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
    (∀ n, (cczUseReadWord n).length*(3*7^v) ≤ r) → 36*(3*7^v) ≤ r → 2*(3*7^v) ≤ r →
    (∀ p : S, (L.witness p).run.orders = secrets (L.witness p).layout.tapes) →
    (∀ p q : S, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes) →
    ∀ (cells : ∀ (a : Path P clock cvqcPrivate8_Rounds) (m : cvqcPrivate8_Pick),
        OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
          R member j node L place orders slots a m)
      (clear : cvqcPrivate8_Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
      (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
      (retired : cvqcPrivate8_Roots R → QState ambient) (blank : QState ambient),
    (∀ i : cvqcPrivate8_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place)) →
    (∀ i : cvqcPrivate8_Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix k i) (retired i)) →
    (∀ i : cvqcPrivate8_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
    ∀ G : Matrix (Qubits P.n) (Qubits ambient) ℂ,
      let cipher (p : S) := G *ᵥ R.originalCCZForestPureKet (L.witness p).layout L.originalJobs k
        member g r slots clear (occupiedPadValue p) orders fresh retired blank
      let child (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
      let _ : Fintype S := Fintype.ofFinite _
      let _ (m : cvqcPrivate8_Pick) : Fintype (T m) := Fintype.ofFinite _
      (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
        nativeAcceptedOutputLinear P (L.witness p).next (protocolOriginalForestTargetOutput (L.witness p))
          clock (cvqcPrivate8_Rounds+remain) (L.witness p).prior (amplitudeDensity (cipher p)) =
      ∑ a : Path P clock cvqcPrivate8_Rounds, ∑ m : cvqcPrivate8_Pick, ∑ b : cvqcPrivate8_Label, if (W m a).selected b then
        (Fintype.card (T m) : ℂ)⁻¹ • ∑ q : T m,
          (cells a m).read q (Q.originalNodePhysicalOutsideExpansion node (chosen m j) split tracks R.π (Vfy.msgBound x)
            (W m a).publicFields b G (E m q).1 child
            (pureNodeOutside R (chosen m) j node (A m) (z m) slots clear orders fresh retired blank (E m q).2))
        else 0 := by
  intro x v d ambient start g r k clock next remain S chosen T L A z W E hGeom hData hUse hSyn hBell hTape hOrder
    cells clear fresh retired blank hFresh hRet hBlank G cipher child inst₀ inst₁
  let read (a : Path P clock cvqcPrivate8_Rounds) (m : cvqcPrivate8_Pick) := (cells a m).read
  have hReject := protocolOriginalForestTarget_nodeReject (P := P) R member j node L hPrior place orders slots hData
  have hRead := protocolOriginalForestTarget_selectedReader (prior := prior) R member j node L read
    (fun a m p s hs hm => (cells a m).reads p s ⟨hs,hm⟩)
  have hCode (p : S) : (L.witness p).layout.perm = flatTrapPermutation R.π :=
    (hData p).view.perm.trans (congrArg flatTrapPermutation (hGeom p).perm.symm)
  exact nativeReadout_average_pureNode R member j node L hGeom Q hChart P remain (fun p => protocolOriginalForestTargetOutput (L.witness p))
    slots hUse hSyn hBell hCode hTape hOrder clear orders fresh retired blank hFresh hRet hBlank G read hReject hRead

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartFour


set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate9_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate9_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate9_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate9_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate9_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {ambient lam gates reports : ℕ} {C : TargetCircuit}
    (B : TargetAcceptedLayout (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient lam C)
    (R : NativeCCZRun (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) ambient)
    (hJobs : R.jobs = cvqcPrivate9_Jobs lam C)
    (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate9_D lam C) (s : NativeCCZKeyState (cvqcPrivate9_V lam C))
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate9_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate9_V lam C) ≤ reports)

private theorem cvqcPrivate9_originalCCZForestFreshHadamard_column
    (initial : RegisterKeys (cvqcPrivate9_V lam C) (cvqcPrivate9_Width lam C))
    (order : Fin (cvqcPrivate9_Last lam C) → Fin 3 → Bool) (i : TargetHadamardIndex lam C)
    (resource : QState ambient) (support : Set (Fin ambient))
    (hFrozen : TargetFrozenResourceAt i.val B R hJobs hDepth s (order i.val) resource support)
    (x : Qubits ambient) :
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let k := (B.selectedPadInput R hJobs hDepth s initial).hadamard i
    resource x = encryptedHadamardResource (cvqcPrivate9_V lam C) R.π (padComponents _ k.1) (padComponents _ k.2)
      (fun w => packetBit (x (input.hadamard i (0,finProdFinEquiv w))))
      (fun w => packetBit (x (input.hadamard i (1,finProdFinEquiv w)))) := by
  intro input k
  have hGate := targetHadamardOperand_gate i
  rcases hFrozen with ⟨q,h,pads,_,hRes,hKeys⟩ | ⟨op,h,_,_,_⟩
  · have he : q = targetHadamardOperand i := RealInstr.h.inj (h.symm.trans hGate)
    subst q
    let place := (targetHadamardResourceAddress (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) lam C i.val
      (targetHadamardOperand i) hGate).trans B.place
    obtain ⟨L,_,_,_,hRoster,_⟩ := targetHadamardFromAcceptedRoster (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) B.bits B.base ambient B.sourceRounds
      lam C B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit i.val (targetHadamardOperand i) hGate
    have hPads := B.selectedPadInput_hadamard R hJobs hDepth s initial i L hRoster
    have k0 : padComponents _ k.1 = pads 0 := hPads.1.trans (hKeys L hRoster 0).symm
    have k1 : padComponents _ k.2 = pads 1 := hPads.2.trans (hKeys L hRoster 1).symm
    have hPlace : input.hadamard i = place :=
      B.selectedPhysicalInput_hadamard R hJobs hDepth s i.val (targetHadamardOperand i) hGate
    change ∀ z : Qubits ambient, resource z = encryptedHadamardResource (cvqcPrivate9_V lam C) R.π (pads 0) (pads 1)
      ((ambientPacketBasis place z).1 0) ((ambientPacketBasis place z).1 1) at hRes
    rw [hRes x,k0,k1,hPlace]
    congr 1 <;> funext w <;> rw [ambientPacketBasis_used]
  · rw [hGate] at h
    contradiction

private theorem cvqcPrivate9_originalCCZForestStart_freshCCZ_column
    (bank : TargetOriginalFourPadBanks (cvqcPrivate9_V lam C) lam C) (i : TargetCCZIndex lam C) (x : Qubits ambient) :
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let a : OriginalTargetFreshGroup lam C := .inr i
    let k := targetOriginalFreshPacketPadEquiv (cvqcPrivate9_V lam C) lam C bank
    originalTargetFreshCipher R.π B.originalTargetCCZOrder a
      (fun r => k (originalTargetFreshGroupEquiv lam C ⟨a,r⟩))
      (fun r w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv w)))) =
      targetCCZFreshResource R.π (B.originalTargetCCZOrder i)
        (fun p => padComponents (Positions (cvqcPrivate9_V lam C)) (bank.2 (i,p)))
        ((B.selectedPhysicalInput R hJobs hDepth s).auxiliary i) x := rfl

/-- The original selected Four zero/H factors are precisely their
groups of the full initial forest ket. -/
theorem originalCCZForestStart_targetFresh_four
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (cvqcPrivate9_V lam C) (cvqcPrivate9_Width lam C)) (x : Qubits ambient) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) B.bits B.perm (cvqcPrivate9_Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) lam C F.originalRosterKeyTape.1).1
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let k := targetOriginalFreshPacketPadEquiv (cvqcPrivate9_V lam C) lam C bank
    (∀ q : Fin (cvqcPrivate9_Width lam C), ∃ (L : PreparationLeafPlacement .zero (cvqcPrivate9_V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate9_V lam C))
        (L.distillationBank B.keys) 0 (cvqcPrivate9_D lam C) ⟨0,by decide⟩) →
    forestSelectedProduct F.originalWirePlacement
      (fun a => a ∈ Set.range (targetOriginalFourRoots (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) lam C)) F.preparedLeaf x =
        ∏ a : Fin (cvqcPrivate9_Width lam C) ⊕ TargetHadamardIndex lam C,
          originalTargetFreshCipher R.π B.originalTargetCCZOrder (.inl a)
            (fun r => k (originalTargetFreshGroupEquiv lam C ⟨.inl a,r⟩))
            (fun r w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨.inl a,r⟩,finProdFinEquiv w)))) := by
  intro F plans bank fresh k hInitial
  let v := cvqcPrivate9_V lam C
  let depth := cvqcPrivate9_D lam C
  let order : Fin (cvqcPrivate9_Last lam C) → Fin 3 → Bool :=
    fun u => targetCCZSecretOrder (targetInstructionRosterBase lam C u.val) (FourRosterReplay.secrets B.tapes)
  let input := B.selectedPhysicalInput R hJobs hDepth s
  let selected := B.selectedPadInput R hJobs hDepth s initial
  obtain ⟨resources,support,hFrozen,_,_⟩ := targetFrozenResources_exists B R hJobs hRoster.symm hDepth s order
  have hPads : bank.targetInput (fun i => (selected.ccz i).1) = selected :=
    B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth s initial hInitial
  have hProd := targetOriginalFourProduct B hSlots R hJobs hDepth s order initial resources support
    hPerm hInitial hFrozen x
  rw [hProd,Fintype.prod_sum_type]
  congr 1
  · apply Finset.prod_congr rfl
    intro q _
    have hKey : padComponents (Positions v) (bank.1.1 q) = initial q := by
      have hw := congrArg (fun p : TargetPhysicalPadInput v lam C => p.initial q) hPads
      change bank.1.1 q = (padComponents (Positions v)).symm (initial q) at hw
      exact (congrArg (padComponents (Positions v)) hw).trans (Equiv.apply_symm_apply _ _)
    let place := (targetInitialLiveGeometry v depth lam C).place.trans B.place
    change cipherBasis v R.π (initial q) false ((ambientPacketBasis place x).1 q) =
      cipherBasis v R.π (padComponents (Positions v) (bank.1.1 q)) false
        (fun w => packetBit (x (place (q,finProdFinEquiv w))))
    rw [hKey]
    apply congrArg (cipherBasis v R.π (initial q) false)
    funext w
    exact ambientPacketBasis_used place x q w
  · apply Finset.prod_congr rfl
    intro i _
    have hKey : bank.1.2 i = selected.hadamard i :=
      congrArg (fun p : TargetPhysicalPadInput v lam C => p.hadamard i) hPads
    change resources i.val x = encryptedHadamardResource v R.π (padComponents _ (bank.1.2 i).1)
      (padComponents _ (bank.1.2 i).2)
      (fun w => packetBit (x (input.hadamard i (0,finProdFinEquiv w))))
      (fun w => packetBit (x (input.hadamard i (1,finProdFinEquiv w))))
    rw [hKey]
    exact cvqcPrivate9_originalCCZForestFreshHadamard_column B R hJobs hDepth s initial order i (resources i.val)
      (support i.val) (hFrozen i.val) x

/-- The complete target-only supply inside one original CCZ interval
belongs to its own fresh group with the exact original pad projection. -/
theorem originalCCZForestStart_targetFresh_bank_ccz
    (hPerm : B.perm = flatTrapPermutation R.π)
    (initial : RegisterKeys (cvqcPrivate9_V lam C) (cvqcPrivate9_Width lam C)) (i : TargetCCZIndex lam C) (x : Qubits ambient) :
    let F := B.fourReplay gates reports hSlots
    let plans := preparationRosterPlans (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) B.bits B.perm (cvqcPrivate9_Jobs lam C) B.tapes
    let bank := (targetOriginalFourPadBanksEquiv (cvqcPrivate9_V lam C) (cvqcPrivate9_D lam C) lam C F.originalRosterKeyTape.1).1
    let fresh := targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s
    let k := targetOriginalFreshPacketPadEquiv (cvqcPrivate9_V lam C) lam C bank
    let a : OriginalTargetFreshGroup lam C := .inr i
    (∀ q : Fin (cvqcPrivate9_Width lam C), ∃ (L : PreparationLeafPlacement .zero (cvqcPrivate9_V lam C) B.base ambient B.sourceRounds plans),
      B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
      initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate9_V lam C))
        (L.distillationBank B.keys) 0 (cvqcPrivate9_D lam C) ⟨0,by decide⟩) →
    (R.originalCCZReplayBlock B hJobs (targetOriginalCCZRootEquiv R hJobs i)).originalCCZIntervalTargetAux
      gates reports B.keyDigits hSlots x =
      originalTargetFreshCipher R.π B.originalTargetCCZOrder a
        (fun r => k (originalTargetFreshGroupEquiv lam C ⟨a,r⟩))
        (fun r w => packetBit (x (fresh (originalTargetFreshGroupEquiv lam C ⟨a,r⟩,finProdFinEquiv w)))) := by
  intro F plans bank fresh k a hInitial
  let selected := B.selectedPadInput R hJobs hDepth s initial
  have hPads : bank.targetInput (fun i => (selected.ccz i).1) = selected :=
    B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth s initial hInitial
  have hAux : (fun p => padComponents (Positions (cvqcPrivate9_V lam C)) (bank.2 (i,p))) =
      padComponents (Positions (cvqcPrivate9_V lam C)) ∘ (selected.ccz i).2 := by
    exact congrArg (fun p : TargetPhysicalPadInput (cvqcPrivate9_V lam C) lam C => padComponents (Positions (cvqcPrivate9_V lam C)) ∘ (p.ccz i).2) hPads
  have h := originalCCZForestStart_targetFresh_ccz B R hJobs hRoster hDepth s hSlots hPerm initial i x
  have hFresh := cvqcPrivate9_originalCCZForestStart_freshCCZ_column B R hJobs hRoster hDepth s bank i x
  rw [hAux] at hFresh
  exact h.trans hFresh.symm

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestPauliAverage


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 15100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate10_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate10_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate10_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate10_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate10_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate10_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate10_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate10_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate10_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate10_V lam C) ≤ protocolFourReportSlots lam C

/-- The actual selected original forest read expands into its literal
native raw paths and Pauli cells, with the exact next-pad means. -/
theorem protocolNativeOriginalForest_pauliAverage
    {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained offset : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    {lam : ℕ} {C : TargetCircuit} (P : Prover)
    (hPrior : ∀ tape tr, let x := commonInput lam C
      (Vfy.output (Vfy.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (R : NativeCCZRun (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) (Pprep lam C).n) (member : cvqcPrivate10_Roots R → CCZPublicMembers (cvqcPrivate10_D lam C))
    (j : cvqcPrivate10_Roots R) (node : CCZTreeNode (cvqcPrivate10_D lam C))
    (place : PreparedRosterAddress (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
    (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate10_Slots lam C)
    {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place) :
    let x := commonInput lam C
    let v := cvqcPrivate10_V lam C
    let d := cvqcPrivate10_D lam C
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let k := (R.literalForestNodeEquiv (j,node)).val
    let clock := start+k*cvqcPrivate10_Rounds
    let next := start+(k+1)*cvqcPrivate10_Rounds
    let remain := prior.rounds x-next+(targetReadRounds lam C).length
    let S := R.originalCCZForestSlots lam C k member → Pad (Positions v)
    let chosen (m : cvqcPrivate10_Pick) := currentMember R member j node m
    let T (m : cvqcPrivate10_Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    ∀ (L : OriginalCCZPhysicalBoundaryFamily R member k Vfy x start g r split tracks lam C),
    let A (m : cvqcPrivate10_Pick) := selectedFamily R member j node L m
    let z (m : cvqcPrivate10_Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : cvqcPrivate10_Pick) (a : Path P clock cvqcPrivate10_Rounds) := onNode R (chosen m) j node (A m) (z m) a
    let E (m : cvqcPrivate10_Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    L.HasGeometry →
    (∀ p : S, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p)) →
    (∀ n, (cczUseReadWord n).length*(3*7^v) ≤ r) → 36*(3*7^v) ≤ r → 2*(3*7^v) ≤ r →
    (∀ p : S, (L.witness p).run.orders = secrets (L.witness p).layout.tapes) →
    (∀ p q : S, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes) →
    ∀ (cells : ∀ (a : Path P clock cvqcPrivate10_Rounds) (m : cvqcPrivate10_Pick),
        OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
          R member j node L place orders slots a m)
      (clear : cvqcPrivate10_Roots R → MagicSource d → RegisterBasis v 3 → ℂ)
      (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^v) ↪ Fin ambient)
      (retired : cvqcPrivate10_Roots R → QState ambient) (blank : QState ambient),
    (∀ i : cvqcPrivate10_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place)) →
    (∀ i : cvqcPrivate10_Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix k i) (retired i)) →
    (∀ i : cvqcPrivate10_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) →
    ∀ G : Matrix (Qubits P.n) (Qubits ambient) ℂ,
      let cipher (p : S) := G *ᵥ R.originalCCZForestPureKet (L.witness p).layout L.originalJobs k
        member g r slots clear (occupiedPadValue p) orders fresh retired blank
      let child (a : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (a i)
      let _ : Fintype S := Fintype.ofFinite _
      let _ (m : cvqcPrivate10_Pick) : Fintype (T m) := Fintype.ofFinite _
      (Fintype.card S : ℂ)⁻¹ • ∑ p : S,
        nativeAcceptedOutputLinear P (L.witness p).next (protocolOriginalForestTargetOutput (L.witness p))
          clock (cvqcPrivate10_Rounds+remain) (L.witness p).prior (amplitudeDensity (cipher p)) =
      ∑ a : Path P clock cvqcPrivate10_Rounds, ∑ m : cvqcPrivate10_Pick,
        let F := (W m a).publicFields
        let cap := Vfy.msgBound x
        let U := ∀ i : Fin (14*10), nativeUseLayerGroupWidth v i ≤ ((List.ofFn ((originalNodeFieldSuffix F 1).raw i)).take cap).length
        let S := 36*(3*7^v) ≤ ((List.ofFn (F.raw 141)).take cap).length
        let B := ∀ i : Fin 11, 2*(3*7^v) ≤ ((List.ofFn ((originalNodeFieldSuffix F 143).raw i)).take cap).length
        if (U ∧ S) ∧ B then
          ∑ q : cvqcPrivate10_Mask v, ∑ s : cvqcPrivate10_Syn v × cvqcPrivate10_Syn v, ∑ d : OriginalDecoderPauliTape v,
            (Fintype.card (T m) : ℂ)⁻¹ • ∑ p : T m,
              Q.originalNodePauliReadout node (chosen m j) split tracks R.π cap F q s d G (E m p).1 child
                (pureNodeOutside R (chosen m) j node (A m) (z m) slots clear orders fresh retired blank (E m p).2)
                ((cells a m).read p) (W m a).selected
        else 0 := by
  intro x v d ambient start g r k clock next remain S chosen T L A z W E hGeom hData hUse hSyn hBell hTape hOrder
    cells clear fresh retired blank hFresh hRet hBlank G cipher child inst₀ inst₁
  refine (protocolNativeOriginalForest_nodeAverage P hPrior R member j node place orders slots Q hChart L hGeom hData
    hUse hSyn hBell hTape hOrder cells clear fresh retired blank hFresh hRet hBlank G).trans ?_
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro m _
  let out (p : T m) :=
    pureNodeOutside R (chosen m) j node (A m) (z m) slots clear orders fresh retired blank (E m p).2
  exact Q.originalNodeSelectedPauliReadout_eq node (chosen m j) split tracks R.π (Vfy.msgBound x) (W m a).publicFields
    G (fun p : T m => (E m p).1) child out (cells a m).read (W m a).selected

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestAdmittedStep


set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 14600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate11_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate11_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate11_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate11_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate11_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate11_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate11_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate11_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate11_V lam C) (cvqcPrivate11_D lam C) (Pprep lam C).n) (member : cvqcPrivate11_Roots R → CCZPublicMembers (cvqcPrivate11_D lam C))
variable (j : cvqcPrivate11_Roots R) (node : CCZTreeNode (cvqcPrivate11_D lam C))

private abbrev cvqcPrivate11_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate11_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate11_clock := cvqcPrivate11_start beforeCCZ lam C + cvqcPrivate11_rank R j node*cvqcPrivate11_Rounds
private abbrev cvqcPrivate11_nextClock := cvqcPrivate11_start beforeCCZ lam C + (cvqcPrivate11_rank R j node+1)*cvqcPrivate11_Rounds
private abbrev cvqcPrivate11_PadTable (m : cvqcPrivate11_Roots R → CCZPublicMembers (cvqcPrivate11_D lam C)) (k : ℕ) :=
  R.originalCCZForestSlots lam C k m → Pad (Positions (cvqcPrivate11_V lam C))
private abbrev cvqcPrivate11_Family (m : cvqcPrivate11_Roots R → CCZPublicMembers (cvqcPrivate11_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate11_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C

variable (L : cvqcPrivate11_Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member (cvqcPrivate11_rank R j node))
variable (place : PreparedRosterAddress (cvqcPrivate11_V lam C) (cvqcPrivate11_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate11_Slots lam C)

/-- A genuine selected cell supplies its own next physical pad family,
its replay evidence, and the exact positive accepted suffix. The
private roster order word remains fixed across this replay. -/
theorem OriginalForestPositiveNodeCell.admittedStep
    (a : Path P (cvqcPrivate11_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate11_Rounds) (m : cvqcPrivate11_Pick)
    (cell : OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node L place orders slots a m)
    (hAdmit : cell.admitted R member j node L place orders slots)
    (hGeom : L.HasGeometry)
    (hTape : ∀ p, (L.witness p).run.orders = secrets (L.witness p).layout.tapes)
    (hFixedTape : ∀ p q, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes) :
    let chosen := currentMember R member j node m
    let selected := selectedFamily R member j node L m
    ∃ T : cvqcPrivate11_Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R chosen (cvqcPrivate11_rank R j node+1),
      ReplaysNode R chosen j node selected T a ∧ T.HasGeometry ∧
      (∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (T.witness p) (T.fresh p)) ∧
      (∀ p, (T.witness p).run.orders = secrets (T.witness p).layout.tapes) ∧
      (∀ p q, secrets (T.witness p).layout.tapes = secrets (T.witness q).layout.tapes) ∧
      ∀ p, let A := T.witness p
        cell.read p = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
          (cvqcPrivate11_nextClock (beforeCCZ := beforeCCZ) R j node)
          (prior.rounds (commonInput lam C)-cvqcPrivate11_nextClock (beforeCCZ := beforeCCZ) R j node+(targetReadRounds lam C).length) A.prior := by
  intro chosen selected
  obtain ⟨T,replay,hData,hRead⟩ := cell.successor hAdmit
  let E := selectedPadEquiv R member j node lam C m
  have hSelected (p : cvqcPrivate11_PadTable R chosen (cvqcPrivate11_rank R j node)) : selected.witness p = L.witness (E.symm p) :=
    (congrArg selected.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness R member j node L m (E.symm p))
  have hG : selected.HasGeometry := fun p => by rw [hSelected]; exact hGeom _
  have hT (p : cvqcPrivate11_PadTable R chosen (cvqcPrivate11_rank R j node+1)) :
      ∃ q, (T.witness p).run = (L.witness q).run ∧ (T.witness p).layout = (L.witness q).layout := by
    obtain ⟨old,hRun,hLayout,_,_,_⟩ := replay p
    change (T.witness p).run = (selected.witness old).run at hRun
    change (T.witness p).layout = (selected.witness old).layout at hLayout
    rw [hSelected old] at hRun hLayout
    exact ⟨E.symm old,hRun,hLayout⟩
  refine ⟨T,replay,replay.hasGeometry hG,hData,?_,?_,hRead⟩
  · intro p
    obtain ⟨q,hr,hl⟩ := hT p
    rw [hr,hl]
    exact hTape q
  · intro p q
    obtain ⟨p',_,hp⟩ := hT p
    obtain ⟨q',_,hq⟩ := hT q
    rw [hp,hq]
    exact hFixedTape p' q'

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalAmbientExterior


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10600
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

/-- Read an ambient exterior column on the original target's
unoccupied bit coordinates, filling the occupied registers with zero. -/
def targetOriginalAmbientExterior {v lam ambient : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (ψ : QState ambient) : TargetInitialOutside chart → ℂ :=
  fun r => ψ (fun j => if h : j ∉ chart.initialWires then r ⟨j,h⟩ else false)

/-- An exterior factor specified on all ambient points gives the same
column on the exact target outside coordinates. -/
theorem targetOriginalAmbientExterior_eq {v lam ambient : ℕ} {C : TargetCircuit}
    (chart : TargetSelectedPhysicalInput v lam C ambient) (ψ : QState ambient) (η : TargetInitialOutside chart → ℂ)
    (h : ∀ x : Qubits ambient, ψ x = η (fun w => x w.val)) : targetOriginalAmbientExterior chart ψ = η := by
  funext r
  let x : Qubits ambient := fun j => if h : j ∉ chart.initialWires then r ⟨j,h⟩ else false
  have hExt : (fun w : {w : Fin ambient // w ∉ chart.initialWires} => x w.val) = r := by
    funext w
    dsimp only [x]
    rw [dif_pos w.property]
  exact (h x).trans (congrArg η hExt)

private abbrev cvqcPrivate12_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate12_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

namespace TriorthogonalCCZ.NativeCCZRun

/-- The chronological target exterior is determined by the original
retired ambient column and the public target wire chart. This removes
its dependence on the particular terminal verifier pad realization. -/
theorem originalCCZForestExterior_target_column {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) ambient) (B : TargetAcceptedLayout (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) ambient lam C)
    (hJobs : R.jobs = protocolPreparationJobs lam C) (hRoster : B.roster = R.roster)
    (hDepth : 0 < cvqcPrivate12_D lam C) (s : NativeCCZKeyState (cvqcPrivate12_V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate12_D lam C))
    (retired : Fin (cczRootJobIndices R.jobs).length → QState ambient) (blank : QState ambient)
    (hRetired : ∀ j, (R.originalCCZReplayBlock B hJobs j).TreeResidueSupported (member j)
      (R.originalCCZTreePrefix R.nodes j) (retired j))
    (hMember : ∀ j, member j (cczTreeRoot hDepth) =
      cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate12_D lam C)) s.verifierState (cczTreeRoot hDepth)) :
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMember
    let ξ := R.originalCCZForestExterior final retired blank
    SupportedAwayFrom (Set.range final) blank →
    targetPlacedFrontierOutside chart final hRange ξ = targetOriginalAmbientExterior chart (fun x => (∏ j, retired j x) * blank x) := by
  intro geom final chart hRange ξ hBlank
  exact (targetOriginalAmbientExterior_eq chart _ _
    (R.originalCCZForestExterior_target_at B hJobs hRoster hDepth s member retired blank hRetired hMember hBlank)).symm

end TriorthogonalCCZ.NativeCCZRun

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestLowStep


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 17100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate13_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate13_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate13_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate13_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate13_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate13_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate13_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate13_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate13_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate13_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate13_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate13_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable (R : NativeCCZRun (cvqcPrivate13_V lam C) (cvqcPrivate13_D lam C) (Pprep lam C).n) (member : cvqcPrivate13_Roots R → CCZPublicMembers (cvqcPrivate13_D lam C))
variable (j : cvqcPrivate13_Roots R) (node : CCZTreeNode (cvqcPrivate13_D lam C))

private abbrev cvqcPrivate13_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate13_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate13_clock := cvqcPrivate13_start beforeCCZ lam C + cvqcPrivate13_rank R j node*cvqcPrivate13_Rounds
private abbrev cvqcPrivate13_nextClock := cvqcPrivate13_start beforeCCZ lam C + (cvqcPrivate13_rank R j node+1)*cvqcPrivate13_Rounds
private abbrev cvqcPrivate13_PadTable (m : cvqcPrivate13_Roots R → CCZPublicMembers (cvqcPrivate13_D lam C)) (k : ℕ) :=
  R.originalCCZForestSlots lam C k m → Pad (Positions (cvqcPrivate13_V lam C))
private abbrev cvqcPrivate13_Family (m : cvqcPrivate13_Roots R → CCZPublicMembers (cvqcPrivate13_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate13_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C

variable (L : cvqcPrivate13_Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member (cvqcPrivate13_rank R j node))
variable (place : PreparedRosterAddress (cvqcPrivate13_V lam C) (cvqcPrivate13_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate13_Slots lam C)

/-- The actual low continuation of an admitted original cell is the
weighted uniform-pad average of its next original forest read. All
alternative inactive and retired records enter the same visible
ciphertext operator used by the trace budget. -/
theorem OriginalForestPositiveNodeCell.lowStep {before after : List PreparationTreeKind}
    (a : Path P (cvqcPrivate13_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate13_Rounds) (m : cvqcPrivate13_Pick)
    (cell : OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node L place orders slots a m)
    (hGeom : L.HasGeometry)
    (hData : ∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (L.witness p) (L.fresh p))
    (hFixedTape : ∀ p q, secrets (L.witness p).layout.tapes = secrets (L.witness q).layout.tapes)
    (Q : CCZGlobalPreparationLayout (cvqcPrivate13_V lam C) (cvqcPrivate13_D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = cvqcPrivate13_clock (beforeCCZ := beforeCCZ) R j node)
    (clear : cvqcPrivate13_Roots R → MagicSource (cvqcPrivate13_D lam C) → RegisterBasis (cvqcPrivate13_V lam C) 3 → ℂ)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate13_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate13_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : cvqcPrivate13_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : cvqcPrivate13_Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (cvqcPrivate13_rank R j node) i) (retired i))
    (hBlank : ∀ i : cvqcPrivate13_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (q : cvqcPrivate13_Mask (cvqcPrivate13_V lam C)) (s : cvqcPrivate13_Syn (cvqcPrivate13_V lam C) × cvqcPrivate13_Syn (cvqcPrivate13_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate13_V lam C))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (bad : Option (Fin 14))
    (hClean : ∀ i, bad = some i → ∀ a ≠ i, clear j (node.childSource a) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hLow : originalCCZNodeLow (cvqcPrivate13_V lam C) split q s d bad)
    (aux : UseAuxiliaryPads (Pad (Positions (cvqcPrivate13_V lam C)))) (opened : OriginalNodeOpenedKeys (cvqcPrivate13_V lam C))
    (nodeOrder : Fin 14 → Fin 3 → Bool)
    (fallback : RegisterBasis (cvqcPrivate13_V lam C) 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let x := commonInput lam C
    let v := cvqcPrivate13_V lam C
    let cap := Vfy.msgBound x
    let k := cvqcPrivate13_rank R j node
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let chosen := currentMember R member j node m
    let B := selectedFamily R member j node L m
    let z : cvqcPrivate13_PadTable R chosen k := fun _ => ⟨0,0⟩
    let W := onNode R chosen j node B z a
    let command := Q.originalCCZSelectedNodeNext node (chosen j) split tracks (cvqcPrivate13_clock (beforeCCZ := beforeCCZ) R j node) g r cap
    let F := NativePacketPathFields.adaptive P command (cvqcPrivate13_clock (beforeCCZ := beforeCCZ) R j node) cvqcPrivate13_Rounds a common
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let M := Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d G bad
    let K (i : cvqcPrivate13_Inactive v) (l : SyndromeRetiredBank v) (a : cvqcPrivate13_Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks records tail M i l a
    let child (w : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (w i)
    let cc (i : Fin 14) := clear j (node.childSource i)
    let weight := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d cc W.selected (bad := bad)
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d cc fallback (bad := bad)
    let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad) := Function.update clear j
      (Function.update (clear j) (.inr node) (parent h))
    let retired' (i : cvqcPrivate13_Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestRetiredUpdate chosen j node Q split tracks retired (records,tail,i,l)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
    let out := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank
    let TPad := cvqcPrivate13_PadTable R chosen (k+1)
    letI : Fintype TPad := Fintype.ofFinite _
    let inv := (Fintype.card TPad : ℂ)⁻¹
    let remain := prior.rounds x-cvqcPrivate13_nextClock (beforeCCZ := beforeCCZ) R j node + (targetReadRounds lam C).length
    ∀ T : cvqcPrivate13_Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R chosen (k+1),
      ReplaysNode R chosen j node B T a →
      (∀ p, let A := T.witness p
        cell.read p = nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
          (cvqcPrivate13_nextClock (beforeCCZ := beforeCCZ) R j node) remain A.prior) →
      (∀ p : cvqcPrivate13_PadTable R chosen k, (onNode R chosen j node B p a).publicFields = F) ∧
      inv • (∑ p : TPad,
        Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out (D p).2)
          (cell.read p) W.selected) =
      ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ b,
        inv • ∑ p : TPad,
          let A := T.witness p
          nativeAcceptedOutputLinear P A.next (protocolOriginalForestTargetOutput A)
            (cvqcPrivate13_nextClock (beforeCCZ := beforeCCZ) R j node) remain A.prior
            (amplitudeDensity (K i l b *ᵥ R.originalCCZForestPureKet A.layout T.originalJobs (k+1) chosen
              g r slots (clear' h) (occupiedPadValue p) orders fresh (retired' i l) blank)) := by
  intro x v cap k g r chosen B z W command F raw records tail M K child cc weight parent clear' retired' D out TPad
  letI : Fintype TPad := Fintype.ofFinite _
  intro inv remain T replay hRead
  let E := selectedPadEquiv R member j node lam C m
  have hB (p : cvqcPrivate13_PadTable R chosen k) : B.witness p = L.witness (E.symm p) :=
    (congrArg B.witness (E.apply_symm_apply p).symm).trans (selectedFamily_witness R member j node L m (E.symm p))
  have hGeomB : B.HasGeometry := fun p => by rw [hB]; exact hGeom _
  have hCodeB (p : cvqcPrivate13_PadTable R chosen k) : (B.witness p).layout.perm = flatTrapPermutation R.π := by
    rw [hB]
    rw [(hData (E.symm p)).view.perm,(hGeom (E.symm p)).perm]
  have hOrderB (p q : cvqcPrivate13_PadTable R chosen k) : secrets (B.witness p).layout.tapes = secrets (B.witness q).layout.tapes := by
    rw [hB,hB]
    exact hFixedTape _ _
  have hRetB (i : cvqcPrivate13_Roots R) := R.originalCCZForestResidue_of_pastMembers k member chosen
    (currentMember_past R member j node m) i (retired i) (hRet i)
  have hOut (p : TPad) : SupportedAwayFrom (Set.range (Q.fullBankPlace node (chosen j))) (out (D p).2) :=
    pureNodeOutside_supported R chosen j node Q hChart B hGeomB z slots clear orders fresh retired blank hFresh hRetB hBlank _
  have hLowRead := originalSelectedLowCell_read_next R chosen j node Q hChart B hGeomB T a replay slots hCodeB hOrderB
    z clear orders fresh retired blank (hRetB j) F q s d G bad hClean hLow aux opened nodeOrder fallback hFallback
    W.selected cell.read hOut
  refine ⟨fun p => onNode_publicFields_eq_common R chosen j node B hGeomB Q hChart a p common hCommon,hLowRead.trans ?_⟩
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg ((↑(weight h) : ℂ) • ·)
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
  apply congrArg (inv • ·)
  refine Finset.sum_congr rfl fun p _ => ?_
  exact congrArg (fun read => read (amplitudeDensity (K i l b *ᵥ R.originalCCZForestPureKet (T.witness p).layout
    T.originalJobs (k+1) chosen g r slots (clear' h) (occupiedPadValue p) orders fresh (retired' i l) blank))) (hRead p)

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualPrefix


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

universe u

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate14_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate14_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate14_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate14_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate14_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate14_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate14_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate14_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate14_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate14_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate14_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate14_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} (P : Prover)
variable (R : NativeCCZRun (cvqcPrivate14_V lam C) (cvqcPrivate14_D lam C) (Pprep lam C).n)

private abbrev cvqcPrivate14_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate14_Family (m : cvqcPrivate14_Roots R → CCZPublicMembers (cvqcPrivate14_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate14_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev cvqcPrivate14_Visible := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C))
private abbrev cvqcPrivate14_Leaf := cvqcPrivate14_Roots R → Fin (14^cvqcPrivate14_D lam C) → Bool
private abbrev cvqcPrivate14_Clear := cvqcPrivate14_Roots R → MagicSource (cvqcPrivate14_D lam C) → RegisterBasis (cvqcPrivate14_V lam C) 3 → ℂ
private abbrev cvqcPrivate14_rank (j : cvqcPrivate14_Roots R) (node : CCZTreeNode (cvqcPrivate14_D lam C)) := (R.literalForestNodeEquiv (j,node)).val

variable (place : PreparedRosterAddress (cvqcPrivate14_V lam C) (cvqcPrivate14_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate14_Slots lam C)

/-- An actual family records a genuine boundary for each surviving
original pad assignment and the private order word common to that
family. -/
structure OriginalForestActualFamily (member : cvqcPrivate14_Roots R → CCZPublicMembers (cvqcPrivate14_D lam C)) (k : ℕ) where
  family : cvqcPrivate14_Family (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks) R member k
  geometry : family.HasGeometry
  data : ∀ p, ProtocolOriginalForestTargetData prior bank retained offset place orders slots (family.witness p) (family.fresh p)
  tape : ∀ p, (family.witness p).run.orders = secrets (family.witness p).layout.tapes
  fixedTape : ∀ p q, secrets (family.witness p).layout.tapes = secrets (family.witness q).layout.tapes
  order : ∀ p, (family.witness p).run.orders = R.orders

/-- Runtime witnesses needed to synthesize the authentic positive
reader on each literal node. -/
structure OriginalForestActualRuntime where
  outputNodup : C.outW.Nodup
  contextSpec : TargetFrontContextSpec prior.rounds bank context
  seedSpec : TargetInitialFromViewSpec context seed
  runtime : ProtocolNativeLiteralTargetRuntime Vfy prior Pprep offset bank retained context seed split tracks
  depth : 0 < cvqcPrivate14_D lam C
  offsetEq : offset (commonInput lam C) = unary (offset (commonInput lam C)).length
  acceptsPrior : ∀ tape tr, let x := commonInput lam C
    (Vfy.output (Vfy.view x tape tr)).isSome = true →
    (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true
  useWidth : ∀ n, (cczUseReadWord n).length*(3*7^cvqcPrivate14_V lam C) ≤ protocolFourReportSlots lam C
  syndromeWidth : 36*(3*7^cvqcPrivate14_V lam C) ≤ protocolFourReportSlots lam C
  bellWidth : 2*(3*7^cvqcPrivate14_V lam C) ≤ protocolFourReportSlots lam C

variable {P R place orders slots}

private abbrev cvqcPrivate14_Actual (member : cvqcPrivate14_Roots R → CCZPublicMembers (cvqcPrivate14_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
    (prior := prior) (bank := bank) (retained := retained) (offset := offset) R place orders slots member k
private abbrev cvqcPrivate14_Runtime := OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C)

variable (spec : cvqcPrivate14_Runtime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate14_Roots R → CCZPublicMembers (cvqcPrivate14_D lam C)) (j : cvqcPrivate14_Roots R) (node : CCZTreeNode (cvqcPrivate14_D lam C))
variable (A : cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
  member (cvqcPrivate14_rank R j node))
variable (a : Path P (cvqcPrivate14_start beforeCCZ lam C+(cvqcPrivate14_rank R j node)*cvqcPrivate14_Rounds) cvqcPrivate14_Rounds) (m : cvqcPrivate14_Pick)

/-- The actual node cell contains its original native continuation
and its genuine successor when the raw reply and disclosure admit. -/
def OriginalForestActualFamily.nodeCell :
    OriginalForestPositiveNodeCell (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      R member j node A.family place orders slots a m :=
  originalForestPositiveNodeCell R member j node A.family place orders slots spec.outputNodup spec.contextSpec spec.seedSpec
    spec.runtime spec.depth spec.offsetEq spec.acceptsPrior spec.useWidth spec.syndromeWidth spec.bellWidth
    A.data A.geometry A.order a m

/-- Extend an actual family at the boundary of an admitted node. Its
private order table is exactly the one already used by the run. -/
theorem OriginalForestActualFamily.admitted_next
    (h : (OriginalForestActualFamily.nodeCell spec member j node A a m).admitted R member j node A.family place orders slots) :
    let chosen := currentMember R member j node m
    let k := cvqcPrivate14_rank R j node+1
    let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
    ∃ T : cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) chosen k,
      ReplaysNode R chosen j node (selectedFamily R member j node A.family m) T.family a ∧
      ∀ p, let W := T.family.witness p
        let clock := cvqcPrivate14_start beforeCCZ lam C + k*cvqcPrivate14_Rounds
        let remain := prior.rounds (commonInput lam C)-clock+(targetReadRounds lam C).length
        cell.read p = nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) clock remain W.prior := by
  intro chosen k cell
  obtain ⟨T,hReplay,hGeom,hData,hTape,hFixed,hRead⟩ := cell.admittedStep R member j node A.family place orders slots a m
    h A.geometry A.tape A.fixedTape
  let B := selectedFamily R member j node A.family m
  let E := selectedPadEquiv R member j node lam C m
  have hOrder (q : R.originalCCZForestSlots lam C (cvqcPrivate14_rank R j node) chosen → Pad (Positions (cvqcPrivate14_V lam C))) :
      (B.witness q).run.orders = R.orders := by
    have hw : B.witness q = A.family.witness (E.symm q) :=
      (congrArg B.witness (E.apply_symm_apply q).symm).trans (selectedFamily_witness R member j node A.family m (E.symm q))
    rw [hw]
    exact A.order _
  exact ⟨⟨T,hGeom,hData,hTape,hFixed,hReplay.sameOrder hOrder⟩,hReplay,hRead⟩

/-- Retain the actual next pad family of a disclosed node precisely
when the original raw path admits. -/
def OriginalForestActualFamily.next? :
    Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      (currentMember R member j node m) (cvqcPrivate14_rank R j node+1)) :=
  let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
  if h : cell.admitted R member j node A.family place orders slots then
    some (OriginalForestActualFamily.admitted_next spec member j node A a m h).choose
  else none

private def cvqcPrivate14_originalForestActualAdvanceBase
    (state : R.OriginalCCZForestVisibleState P) (k : ℕ) (address : cvqcPrivate14_Roots R × CCZTreeNode (cvqcPrivate14_D lam C))
    (hr : cvqcPrivate14_rank R address.1 address.2 = k)
    (prev : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member k))
    (a : OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C) k) :
    Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      (currentMember R state.member address.1 address.2 a.2.1) (cvqcPrivate14_rank R address.1 address.2+1)) := by
  let AType (m : cvqcPrivate14_Roots R → CCZPublicMembers (cvqcPrivate14_D lam C)) (n : ℕ) :=
    Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) m n)
  let old : AType state.member (cvqcPrivate14_rank R address.1 address.2) :=
    prev.map (cast (congrArg (fun n => cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member n) hr.symm))
  let raw : Path P (cvqcPrivate14_start beforeCCZ lam C + cvqcPrivate14_rank R address.1 address.2*cvqcPrivate14_Rounds) cvqcPrivate14_Rounds := hr.symm ▸ a.1
  let next := old.bind fun B => OriginalForestActualFamily.next? spec state.member address.1 address.2 B raw a.2.1
  exact next

/-- Move an actual pad family through the selected original node,
preserving its genuine successor or recording rejection. -/
def originalForestActualAdvance
    (state : R.OriginalCCZForestVisibleState P) (leaf : cvqcPrivate14_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (prev : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member k))
    (a : OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C) k) :
    let next := NativeCCZRun.originalCCZForestVisibleStep split tracks (cvqcPrivate14_start beforeCCZ lam C)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf k hk state a
    Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      next.member (k+1)) := by
  intro visibleNext
  let address := R.literalForestNodeEquiv.symm ⟨k,hk⟩
  have hr : cvqcPrivate14_rank R address.1 address.2 = k := congrArg Fin.val (R.literalForestNodeEquiv.apply_symm_apply ⟨k,hk⟩)
  let next := cvqcPrivate14_originalForestActualAdvanceBase spec state k address hr prev a
  have hMember : visibleNext.member = currentMember R state.member address.1 address.2 a.2.1 :=
    NativeCCZRun.originalCCZForestVisibleStep_member split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf k hk state a
  exact next.map (cast (congrArg₂ (fun m n => cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained)
    (offset := offset) (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place)
    (orders := orders) (slots := slots) m (n+1)) hMember.symm hr))

/-- A rejected original prefix has no admitted successors. -/
theorem originalForestActualAdvance_none
    (state : R.OriginalCCZForestVisibleState P) (leaf : cvqcPrivate14_Leaf R) (k : ℕ) (hk : k < R.nodes)
    (a : OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C) k) :
    originalForestActualAdvance (place := place) (orders := orders) (slots := slots) spec state leaf k hk none a = none := by
  unfold originalForestActualAdvance
  rfl

private theorem cvqcPrivate14_option_map_cast_heq {A B : Type u} (h : A = B) (a : Option A) :
    HEq (a.map (cast h)) a := by
  cases h
  cases a <;> rfl

/-- The indexed successor used in the forest recursion is the same
actual next family supplied by the named node's positive reader. -/
theorem originalForestActualAdvance_at
    (state : R.OriginalCCZForestVisibleState P) (leaf : cvqcPrivate14_Leaf R) (j : cvqcPrivate14_Roots R) (node : CCZTreeNode (cvqcPrivate14_D lam C))
    (A : cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member (cvqcPrivate14_rank R j node))
    (a : OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C) (cvqcPrivate14_rank R j node)) :
    HEq (originalForestActualAdvance spec state leaf (cvqcPrivate14_rank R j node) (R.literalForestNodeEquiv (j,node)).isLt (some A) a)
      (OriginalForestActualFamily.next? spec state.member j node A a.1 a.2.1) := by
  unfold originalForestActualAdvance
  dsimp only
  refine (cvqcPrivate14_option_map_cast_heq _ _).trans ?_
  have hBase (address : cvqcPrivate14_Roots R × CCZTreeNode (cvqcPrivate14_D lam C))
      (hr : cvqcPrivate14_rank R address.1 address.2 = cvqcPrivate14_rank R j node) (h : address = (j,node)) :
      HEq (cvqcPrivate14_originalForestActualAdvanceBase spec state (cvqcPrivate14_rank R j node) address hr (some A) a)
        (OriginalForestActualFamily.next? spec state.member j node A a.1 a.2.1) := by
    subst address
    rfl
  exact hBase _ _ (R.literalForestNodeEquiv.symm_apply_apply (j,node))

/-- A complete original visible prefix carries a genuine occupied-pad
family exactly along the branch that continues to be admitted. -/
def originalForestActualPrefix
    (splitState : R.OriginalCCZForestVisibleState P) (leaf : cvqcPrivate14_Leaf R)
    (initial : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0)) :
    (k : ℕ) → (p : cvqcPrivate14_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P k) →
    Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      (R.originalCCZForestVisibleState split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
        (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState k p).member k)
  | 0, () => initial
  | k+1, (p,a) => by
    by_cases hk : k < R.nodes
    · let state := R.originalCCZForestVisibleState split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
        (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState k p
      let step := R.originalCCZForestVisibleStep split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
        (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf k hk state a
      have hMember : (R.originalCCZForestVisibleState split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
          (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState (k+1) (p,a)).member = step.member := by
        simp only [NativeCCZRun.originalCCZForestVisibleState,dif_pos hk,step,state]
      let next := originalForestActualAdvance spec state leaf k hk (originalForestActualPrefix splitState leaf initial k p) a
      exact next.map (cast (congrArg (fun m => cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained)
        (offset := offset) (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place)
        (orders := orders) (slots := slots) m (k+1)) hMember.symm))
    · exact none

theorem originalForestActualPrefix_none_succ
    (splitState : R.OriginalCCZForestVisibleState P) (leaf : cvqcPrivate14_Leaf R)
    (initial : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (k : ℕ) (p : cvqcPrivate14_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P k)
    (a : OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C) k)
    (h : originalForestActualPrefix spec splitState leaf initial k p = none) :
    originalForestActualPrefix spec splitState leaf initial (k+1) (p,a) = none := by
  by_cases hk : k < R.nodes
  · simp only [originalForestActualPrefix,dif_pos hk,h,originalForestActualAdvance_none,Option.map_none]
  · simp only [originalForestActualPrefix,dif_neg hk]

theorem originalForestActualPrefix_succ_at
    (splitState : R.OriginalCCZForestVisibleState P) (leaf : cvqcPrivate14_Leaf R)
    (initial : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (j : cvqcPrivate14_Roots R) (node : CCZTreeNode (cvqcPrivate14_D lam C))
    (p : cvqcPrivate14_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (cvqcPrivate14_rank R j node))
    (a : OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C) (cvqcPrivate14_rank R j node)) :
    let k := cvqcPrivate14_rank R j node
    let state := R.originalCCZForestVisibleState split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState k p
    ∀ A : cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      state.member k,
    originalForestActualPrefix spec splitState leaf initial k p = some A →
    HEq (originalForestActualPrefix spec splitState leaf initial (k+1) (p,a))
      (OriginalForestActualFamily.next? spec state.member j node A a.1 a.2.1) := by
  intro k state A h
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  simp only [originalForestActualPrefix,dif_pos hk,h]
  exact (cvqcPrivate14_option_map_cast_heq _ _).trans (originalForestActualAdvance_at spec state leaf j node A a)

/-- Evaluate the actual original suffix from a physically carried
operator, retired word, and normalized clear forest on the exact
independent pad family. -/
def originalForestActualReadOn
    (k : ℕ) (chosen : cvqcPrivate14_Roots R → CCZPublicMembers (cvqcPrivate14_D lam C))
    (family : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) chosen k))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate14_Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate14_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate14_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    Qubits (compiledTargetCircuit lam C).outW.length → ℂ :=
  let st := cvqcPrivate14_start beforeCCZ lam C
  let v := cvqcPrivate14_V lam C
  let x := commonInput lam C
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let clock := st+k*cvqcPrivate14_Rounds
  let remain := prior.rounds x-clock+(targetReadRounds lam C).length
  let Tape := R.originalCCZForestSlots lam C k chosen → Pad (Positions v)
  letI : Fintype Tape := Fintype.ofFinite _
  match family with
  | none => 0
  | some A =>
    (Fintype.card Tape : ℂ)⁻¹ • ∑ t : Tape,
      let W := A.family.witness t
      let input := G *ᵥ R.originalCCZForestPureKet W.layout A.family.originalJobs k chosen
        g r slots clear (occupiedPadValue t) orders fresh retired blank
      nativeAcceptedOutputLinear P W.next (protocolOriginalForestTargetOutput W) clock remain W.prior (amplitudeDensity input)

theorem originalForestActualReadOn_congr
    (k : ℕ) (m m' : cvqcPrivate14_Roots R → CCZPublicMembers (cvqcPrivate14_D lam C)) (hm : m = m')
    (A : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) m k))
    (A' : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) m' k))
    (hA : HEq A A') (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate14_Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate14_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate14_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n) :
    originalForestActualReadOn k m A G clear fresh retired blank =
      originalForestActualReadOn k m' A' G clear fresh retired blank := by
  subst m'
  rw [eq_of_heq hA]

/-- The native accepted suffix at an actual visible and strict clear
prefix, evaluated on its original independent surviving pad table. -/
def originalForestActualRead
    (leaf : cvqcPrivate14_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate14_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) (base : H → cvqcPrivate14_Clear R) (fallback : RegisterBasis (cvqcPrivate14_V lam C) 3 → ℂ)
    (k : ℕ) (p : cvqcPrivate14_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P k)
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H k p) :
    Qubits (compiledTargetCircuit lam C).outW.length → ℂ :=
  let st := cvqcPrivate14_start beforeCCZ lam C
  let cap := Vfy.msgBound (commonInput lam C)
  let g := protocolFourGateSlots lam C
  let r := protocolFourReportSlots lam C
  let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
  let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback k p h
  originalForestActualReadOn k state.member (originalForestActualPrefix spec splitState leaf initial k p)
    state.operator clear fresh state.retired blank

/-- The accepted suffix carried by a strict successor is the same
local read on the named node's actual next family and visible operator. -/
theorem originalForestActualRead_succ_at
    (leaf : cvqcPrivate14_Leaf R) (splitState : R.OriginalCCZForestVisibleState P)
    (initial : Option (cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
      splitState.member 0))
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate14_V lam C) ↪ Fin (Pprep lam C).n)
    (blank : QState (Pprep lam C).n) (H : Type) (base : H → cvqcPrivate14_Clear R) (fallback : RegisterBasis (cvqcPrivate14_V lam C) 3 → ℂ)
    (j : cvqcPrivate14_Roots R) (node : CCZTreeNode (cvqcPrivate14_D lam C))
    (p : cvqcPrivate14_Visible (beforeCCZ := beforeCCZ) (lam := lam) (C := C) P (cvqcPrivate14_rank R j node))
    (a : OriginalCCZVisibleCell (cvqcPrivate14_V lam C) P (cvqcPrivate14_start beforeCCZ lam C) (cvqcPrivate14_rank R j node))
    (h : NativeCCZRun.OriginalCCZForestHiddenPrefix split tracks (cvqcPrivate14_start beforeCCZ lam C) (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)) leaf splitState R.π H (cvqcPrivate14_rank R j node+1) (p,a)) :
    let k := cvqcPrivate14_rank R j node
    let st := cvqcPrivate14_start beforeCCZ lam C
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let cap := Vfy.msgBound (commonInput lam C)
    let state := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState k p
    let next := NativeCCZRun.originalCCZForestVisibleAt split tracks st g r cap leaf k (j,node) state a
    let clear := R.originalCCZForestHiddenClear split tracks st g r cap leaf splitState R.π H base fallback (k+1) (p,a) h
    ∀ A : cvqcPrivate14_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots) state.member k,
    originalForestActualPrefix spec splitState leaf initial k p = some A →
    originalForestActualRead spec leaf splitState initial fresh blank H base fallback (k+1) (p,a) h =
      originalForestActualReadOn (k+1) (currentMember R state.member j node a.2.1)
        (OriginalForestActualFamily.next? spec state.member j node A a.1 a.2.1) next.operator clear fresh next.retired blank := by
  intro k st g r cap state next clear A hA
  let stateNext := R.originalCCZForestVisibleState split tracks st g r cap leaf splitState (k+1) (p,a)
  have hk : k < R.nodes := (R.literalForestNodeEquiv (j,node)).isLt
  have hv : stateNext = next := by
    unfold stateNext NativeCCZRun.originalCCZForestVisibleState
    rw [dif_pos hk]
    exact congrArg (fun address => NativeCCZRun.originalCCZForestVisibleAt split tracks st g r cap leaf k address state a)
      (R.literalForestNodeEquiv.symm_apply_apply (j,node))
  have hm : stateNext.member = currentMember R state.member j node a.2.1 := by
    rw [hv]
    obtain ⟨raw,pick,q,s,d,i,l,b⟩ := a
    rfl
  change originalForestActualReadOn (k+1) stateNext.member (originalForestActualPrefix spec splitState leaf initial (k+1) (p,a))
    stateNext.operator clear fresh stateNext.retired blank = _
  refine (originalForestActualReadOn_congr (k+1) _ _ hm _ _
    (originalForestActualPrefix_succ_at spec splitState leaf initial j node p a A hA) stateNext.operator clear fresh stateNext.retired blank).trans ?_
  exact congrArg₂ (fun G retired => originalForestActualReadOn (k+1) (currentMember R state.member j node a.2.1)
    (OriginalForestActualFamily.next? spec state.member j node A a.1 a.2.1) G clear fresh retired blank)
    (congrArg NativeCCZRun.OriginalCCZForestVisibleState.operator hv)
    (congrArg NativeCCZRun.OriginalCCZForestVisibleState.retired hv)

/-- The actual low Pauli cell is the exact weighted read on the next
original family, with zero read when the original raw path rejects. -/
theorem OriginalForestActualFamily.lowRead {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (cvqcPrivate14_V lam C) (cvqcPrivate14_D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = (cvqcPrivate14_start beforeCCZ lam C+cvqcPrivate14_rank R j node*cvqcPrivate14_Rounds))
    (clear : cvqcPrivate14_Roots R → MagicSource (cvqcPrivate14_D lam C) → RegisterBasis (cvqcPrivate14_V lam C) 3 → ℂ)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate14_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate14_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : cvqcPrivate14_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : cvqcPrivate14_Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (cvqcPrivate14_rank R j node) i) (retired i))
    (hBlank : ∀ i : cvqcPrivate14_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (q : cvqcPrivate14_Mask (cvqcPrivate14_V lam C)) (s : cvqcPrivate14_Syn (cvqcPrivate14_V lam C) × cvqcPrivate14_Syn (cvqcPrivate14_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate14_V lam C))
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (bad : Option (Fin 14))
    (hClean : ∀ i, bad = some i → ∀ a ≠ i, clear j (node.childSource a) = authenticatedMagicColumn (Equiv.refl _) (fun _ => ⟨0,0⟩))
    (hLow : originalCCZNodeLow (cvqcPrivate14_V lam C) split q s d bad)
    (aux : UseAuxiliaryPads (Pad (Positions (cvqcPrivate14_V lam C)))) (opened : OriginalNodeOpenedKeys (cvqcPrivate14_V lam C))
    (nodeOrder : Fin 14 → Fin 3 → Bool)
    (fallback : RegisterBasis (cvqcPrivate14_V lam C) 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let x := commonInput lam C
    let v := cvqcPrivate14_V lam C
    let cap := Vfy.msgBound x
    let k := cvqcPrivate14_rank R j node
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let chosen := currentMember R member j node m
    let B := selectedFamily R member j node A.family m
    let z : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W := onNode R chosen j node B z a
    let command := Q.originalCCZSelectedNodeNext node (chosen j) split tracks ((cvqcPrivate14_start beforeCCZ lam C+cvqcPrivate14_rank R j node*cvqcPrivate14_Rounds)) g r cap
    let F := NativePacketPathFields.adaptive P command ((cvqcPrivate14_start beforeCCZ lam C+cvqcPrivate14_rank R j node*cvqcPrivate14_Rounds)) cvqcPrivate14_Rounds a common
    let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix F 1)
    let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
    let tail := originalPlacedTailReports v cap F
    let M := Q.originalCCZNodeRetainedOperator node (chosen j) split tracks cap F q s d G bad
    let K (i : cvqcPrivate14_Inactive v) (l : SyndromeRetiredBank v) (a : cvqcPrivate14_Alt v) :=
      Q.originalNodeFrontierAmbientOperator node (chosen j) split tracks records tail M i l a
    let child (w : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (w i)
    let cc (i : Fin 14) := clear j (node.childSource i)
    let weight := originalCCZNodeRefinementWeight split tracks R.π cap F raw q s d cc W.selected (bad := bad)
    let parent := originalCCZNodeRefinementParent split tracks R.π cap F raw q s d cc fallback (bad := bad)
    let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad) := Function.update clear j
      (Function.update (clear j) (.inr node) (parent h))
    let retired' (i : cvqcPrivate14_Inactive v) (l : SyndromeRetiredBank v) :=
      R.originalCCZForestRetiredUpdate chosen j node Q split tracks retired (records,tail,i,l)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
    let out := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank
    let TPad := R.originalCCZForestSlots lam C (k+1) chosen → Pad (Positions v)
    letI : Fintype TPad := Fintype.ofFinite _
    let inv := (Fintype.card TPad : ℂ)⁻¹
    let next := OriginalForestActualFamily.next? spec member j node A a m
    let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
    inv • (∑ p : TPad,
      Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out (D p).2) (cell.read p) W.selected) =
    ∑ h : OriginalCCZNodeRefinement split tracks R.π cap F raw bad, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ b,
      originalForestActualReadOn (k+1) chosen next (K i l b) (clear' h) fresh (retired' i l) blank := by
  intro x v cap k g r chosen B z W command F raw records tail M K child cc weight parent clear' retired' D out TPad
  letI : Fintype TPad := Fintype.ofFinite _
  intro inv next cell
  by_cases ha : cell.admitted R member j node A.family place orders slots
  · let T := (OriginalForestActualFamily.admitted_next spec member j node A a m ha).choose
    obtain ⟨hReplay,hRead⟩ := (OriginalForestActualFamily.admitted_next spec member j node A a m ha).choose_spec
    have hh := cell.lowStep R member j node A.family place orders slots a m A.geometry A.data A.fixedTape Q hChart
      common hCommon clear fresh retired blank hFresh hRet hBlank q s d G bad hClean hLow aux opened nodeOrder fallback hFallback
      T.family hReplay hRead
    have hn : next = some T := dif_pos ha
    rw [hn]
    exact hh.2
  · have hn : next = none := dif_neg ha
    have hz (p : TPad) : cell.read p = 0 := cell.zero_of_not_admitted ha p
    rw [hn]
    simp only [originalForestActualReadOn,originalNodePauliReadout,hz,LinearMap.zero_apply,ite_self,
      Finset.sum_const_zero,smul_zero]



end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestReadStep


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 14500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ TrapCode CCZInjection CCZGlobalPreparationLayout FourRosterReplay
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

universe u

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate15_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate15_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate15_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate15_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate15_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate15_Alt (v : ℕ) := Fin 14 → Fin 3 → GadgetMemberEndpoint 2 → Report v
private abbrev cvqcPrivate15_Inactive (v : ℕ) := OriginalDecoderInactiveSlot → Report v
private abbrev cvqcPrivate15_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate15_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate15_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate15_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate15_V lam C) ≤ protocolFourReportSlots lam C

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} (P : Prover)
variable (R : NativeCCZRun (cvqcPrivate15_V lam C) (cvqcPrivate15_D lam C) (Pprep lam C).n)

private abbrev cvqcPrivate15_start (beforeCCZ : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) := beforeCCZ.rounds (commonInput lam C)
private abbrev cvqcPrivate15_Family (m : cvqcPrivate15_Roots R → CCZPublicMembers (cvqcPrivate15_D lam C)) (k : ℕ) :=
  OriginalCCZPhysicalBoundaryFamily R m k Vfy (commonInput lam C) (cvqcPrivate15_start beforeCCZ lam C)
    (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) split tracks lam C
private abbrev cvqcPrivate15_Visible := OriginalCCZVisiblePrefix (OriginalCCZVisibleCell (cvqcPrivate15_V lam C) P (cvqcPrivate15_start beforeCCZ lam C))
private abbrev cvqcPrivate15_Leaf := cvqcPrivate15_Roots R → Fin (14^cvqcPrivate15_D lam C) → Bool
private abbrev cvqcPrivate15_Clear := cvqcPrivate15_Roots R → MagicSource (cvqcPrivate15_D lam C) → RegisterBasis (cvqcPrivate15_V lam C) 3 → ℂ
private abbrev cvqcPrivate15_rank (j : cvqcPrivate15_Roots R) (node : CCZTreeNode (cvqcPrivate15_D lam C)) := (R.literalForestNodeEquiv (j,node)).val

variable (place : PreparedRosterAddress (cvqcPrivate15_V lam C) (cvqcPrivate15_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n)
variable (orders : TargetCCZIndex lam C → Fin 3 → Bool) (slots : cvqcPrivate15_Slots lam C)

variable {P R place orders slots}

private abbrev cvqcPrivate15_Actual (member : cvqcPrivate15_Roots R → CCZPublicMembers (cvqcPrivate15_D lam C)) (k : ℕ) :=
  OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (split := split) (tracks := tracks)
    (prior := prior) (bank := bank) (retained := retained) (offset := offset) R place orders slots member k
private abbrev cvqcPrivate15_Runtime := OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C)

variable (spec : cvqcPrivate15_Runtime (Vfy := Vfy) (prior := prior) (Pprep := Pprep) (context := context) (seed := seed)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate15_Roots R → CCZPublicMembers (cvqcPrivate15_D lam C)) (j : cvqcPrivate15_Roots R) (node : CCZTreeNode (cvqcPrivate15_D lam C))
variable (A : cvqcPrivate15_Actual (Vfy := Vfy) (prior := prior) (bank := bank) (retained := retained) (offset := offset)
      (split := split) (tracks := tracks) (R := R) (beforeCCZ := beforeCCZ) (place := place) (orders := orders) (slots := slots)
  member (cvqcPrivate15_rank R j node))
variable (a : Path P (cvqcPrivate15_start beforeCCZ lam C+(cvqcPrivate15_rank R j node)*cvqcPrivate15_Rounds) cvqcPrivate15_Rounds) (m : cvqcPrivate15_Pick)

/-- Evaluating the actual native suffix at a present boundary gives
the sum of its exact physical Pauli reads at this literal node. -/
theorem OriginalForestActualFamily.pauliRead
    (hClock : cvqcPrivate15_start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (cvqcPrivate15_V lam C) (cvqcPrivate15_D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = cvqcPrivate15_start beforeCCZ lam C+cvqcPrivate15_rank R j node*cvqcPrivate15_Rounds)
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate15_Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate15_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate15_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : cvqcPrivate15_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : cvqcPrivate15_Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (cvqcPrivate15_rank R j node) i) (retired i))
    (hBlank : ∀ i : cvqcPrivate15_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank) :
    let k := cvqcPrivate15_rank R j node
    let st := cvqcPrivate15_start beforeCCZ lam C
    let clock := st+k*cvqcPrivate15_Rounds
    let x := commonInput lam C
    let cap := Vfy.msgBound x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let v := cvqcPrivate15_V lam C
    let chosen (m : cvqcPrivate15_Pick) := currentMember R member j node m
    let B (m : cvqcPrivate15_Pick) := selectedFamily R member j node A.family m
    let z (m : cvqcPrivate15_Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : cvqcPrivate15_Pick) (a : Path P clock cvqcPrivate15_Rounds) := onNode R (chosen m) j node (B m) (z m) a
    let T (m : cvqcPrivate15_Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    letI (m : cvqcPrivate15_Pick) : Fintype (T m) := Fintype.ofFinite _
    let D (m : cvqcPrivate15_Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    let F (m : cvqcPrivate15_Pick) (a : Path P clock cvqcPrivate15_Rounds) :=
      NativePacketPathFields.adaptive P (Q.originalCCZSelectedNodeNext node (chosen m j) split tracks clock g r cap) clock cvqcPrivate15_Rounds a common
    let cell (a : Path P clock cvqcPrivate15_Rounds) (m : cvqcPrivate15_Pick) := OriginalForestActualFamily.nodeCell spec member j node A a m
    let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out (m : cvqcPrivate15_Pick) (p : T m) :=
      pureNodeOutside R (chosen m) j node (B m) (z m) slots clear orders fresh retired blank (D m p).2
    originalForestActualReadOn k member (some A) G clear fresh retired blank =
      ∑ a : Path P clock cvqcPrivate15_Rounds, ∑ m : cvqcPrivate15_Pick, if NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap then
        ∑ q : cvqcPrivate15_Mask v, ∑ s : cvqcPrivate15_Syn v × cvqcPrivate15_Syn v, ∑ d : OriginalDecoderPauliTape v,
          (Fintype.card (T m) : ℂ)⁻¹ • ∑ p : T m,
            Q.originalNodePauliReadout node (chosen m j) split tracks R.π cap (F m a) q s d G (D m p).1 child
              (out m p) ((cell a m).read p) (W m a).selected
        else 0 := by
  intro k st clock x cap g r v chosen B z W T
  letI (m : cvqcPrivate15_Pick) : Fintype (T m) := Fintype.ofFinite _
  intro D F cell child out
  have hMean := protocolNativeOriginalForest_pauliAverage P spec.acceptsPrior R member j node place orders slots Q hChart
    A.family A.geometry A.data spec.useWidth spec.syndromeWidth spec.bellWidth A.tape A.fixedTape
    cell clear fresh retired blank hFresh hRet hBlank G
  have hRounds := originalForest_nodeRemaining (prior := prior) (beforeCCZ := beforeCCZ) R j node hClock
  dsimp only at hRounds
  unfold originalForestActualReadOn
  dsimp only
  rw [← hRounds]
  refine hMean.trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
  let E := selectedPadEquiv R member j node lam C m
  have hSelected (p : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v)) :
      (B m).witness p = A.family.witness (E.symm p) :=
    (congrArg (B m).witness (E.apply_symm_apply p).symm).trans
      (selectedFamily_witness R member j node A.family m (E.symm p))
  have hGeo : (B m).HasGeometry := fun p => by rw [hSelected]; exact A.geometry _
  have hFields : (W m a).publicFields = F m a :=
    onNode_publicFields_eq_common R (chosen m) j node (B m) hGeo Q hChart a (z m) common hCommon
  dsimp only [W,B,chosen,z] at hFields
  rw [hFields]
  dsimp only
  by_cases h : NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap
  · have ht := h
    unfold NativeCCZRun.originalCCZForestVisibleWidth at ht
    rw [if_pos ht,if_pos h]
  · have ht := h
    unfold NativeCCZRun.originalCCZForestVisibleWidth at ht
    rw [if_neg ht,if_neg h]


/-- The actual native forest read has the exact original low
successors and an explicit stopped term for each first-high cell. -/
theorem OriginalForestActualFamily.nodeRead_step
    (hClock : cvqcPrivate15_start beforeCCZ lam C + R.horizon = prior.rounds (commonInput lam C))
    {before after : List PreparationTreeKind}
    (Q : CCZGlobalPreparationLayout (cvqcPrivate15_V lam C) (cvqcPrivate15_D lam C) (Pprep lam C).n before after)
    (hChart : Q.place = (R.rootAt j).layout.place)
    (common : Transcript) (hCommon : common.length = cvqcPrivate15_start beforeCCZ lam C+cvqcPrivate15_rank R j node*cvqcPrivate15_Rounds)
    (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate15_Clear R)
    (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate15_V lam C) ↪ Fin (Pprep lam C).n)
    (retired : cvqcPrivate15_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
    (hFresh : ∀ i : cvqcPrivate15_Roots R, Disjoint (Set.range fresh) (Set.range (R.rootAt i).layout.place))
    (hRet : ∀ i : cvqcPrivate15_Roots R, (R.rootAt i).layout.TreeResidueSupported (member i) (R.originalCCZTreePrefix (cvqcPrivate15_rank R j node) i) (retired i))
    (hBlank : ∀ i : cvqcPrivate15_Roots R, SupportedAwayFrom (Set.range (R.rootAt i).layout.place) blank)
    (leaf : cvqcPrivate15_Leaf R) (hClear : R.OriginalCCZForestClearInvariant leaf (cvqcPrivate15_rank R j node) clear)
    (fallback : RegisterBasis (cvqcPrivate15_V lam C) 3 → ℂ) (hFallback : nativePlainMass fallback = 1) :
    let k := cvqcPrivate15_rank R j node
    let st := cvqcPrivate15_start beforeCCZ lam C
    let clock := st+k*cvqcPrivate15_Rounds
    let x := commonInput lam C
    let cap := Vfy.msgBound x
    let g := protocolFourGateSlots lam C
    let r := protocolFourReportSlots lam C
    let v := cvqcPrivate15_V lam C
    let chosen (m : cvqcPrivate15_Pick) := currentMember R member j node m
    let B (m : cvqcPrivate15_Pick) := selectedFamily R member j node A.family m
    let z (m : cvqcPrivate15_Pick) : R.originalCCZForestSlots lam C k (chosen m) → Pad (Positions v) := fun _ => ⟨0,0⟩
    let W (m : cvqcPrivate15_Pick) (a : Path P clock cvqcPrivate15_Rounds) := onNode R (chosen m) j node (B m) (z m) a
    let T (m : cvqcPrivate15_Pick) := R.originalCCZForestSlots lam C (k+1) (chosen m) → Pad (Positions v)
    letI (m : cvqcPrivate15_Pick) : Fintype (T m) := Fintype.ofFinite _
    let D (m : cvqcPrivate15_Pick) := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) (chosen m) j node
    let F (m : cvqcPrivate15_Pick) (a : Path P clock cvqcPrivate15_Rounds) :=
      NativePacketPathFields.adaptive P (Q.originalCCZSelectedNodeNext node (chosen m j) split tracks clock g r cap) clock cvqcPrivate15_Rounds a common
    let cell (a : Path P clock cvqcPrivate15_Rounds) (m : cvqcPrivate15_Pick) := OriginalForestActualFamily.nodeCell spec member j node A a m
    let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out (m : cvqcPrivate15_Pick) (p : T m) :=
      pureNodeOutside R (chosen m) j node (B m) (z m) slots clear orders fresh retired blank (D m p).2
    let cc (i : Fin 14) := clear j (node.childSource i)
    let bad := R.originalCCZNodeBadIndex leaf j node
    originalForestActualReadOn k member (some A) G clear fresh retired blank =
      ∑ a : Path P clock cvqcPrivate15_Rounds, ∑ m : cvqcPrivate15_Pick, if NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap then
        ∑ q : cvqcPrivate15_Mask v, ∑ s : cvqcPrivate15_Syn v × cvqcPrivate15_Syn v, ∑ d : OriginalDecoderPauliTape v,
          if originalCCZNodeLow v split q s d bad then
            let raw := nativeCCZOriginalLayerRaw v cap (originalNodeFieldSuffix (F m a) 1)
            let records (i : Fin 14) := (useBankRawRecordEquiv v).symm (raw i)
            let tail := originalPlacedTailReports v cap (F m a)
            let M := Q.originalCCZNodeRetainedOperator node (chosen m j) split tracks cap (F m a) q s d G bad
            let K (i : cvqcPrivate15_Inactive v) (l : SyndromeRetiredBank v) (b : cvqcPrivate15_Alt v) :=
              Q.originalNodeFrontierAmbientOperator node (chosen m j) split tracks records tail M i l b
            let weight := originalCCZNodeRefinementWeight split tracks R.π cap (F m a) raw q s d cc (W m a).selected (bad := bad)
            let parent := originalCCZNodeRefinementParent split tracks R.π cap (F m a) raw q s d cc fallback (bad := bad)
            let clear' (h : OriginalCCZNodeRefinement split tracks R.π cap (F m a) raw bad) := Function.update clear j
              (Function.update (clear j) (.inr node) (parent h))
            let retired' (i : cvqcPrivate15_Inactive v) (l : SyndromeRetiredBank v) :=
              R.originalCCZForestRetiredUpdate (chosen m) j node Q split tracks retired (records,tail,i,l)
            let next := OriginalForestActualFamily.next? spec member j node A a m
            ∑ h : OriginalCCZNodeRefinement split tracks R.π cap (F m a) raw bad, (↑(weight h) : ℂ) • ∑ i, ∑ l, ∑ b,
              originalForestActualReadOn (k+1) (chosen m) next (K i l b) (clear' h) fresh (retired' i l) blank
          else
            (Fintype.card (T m) : ℂ)⁻¹ • ∑ p : T m,
              Q.originalNodePauliReadout node (chosen m j) split tracks R.π cap (F m a) q s d G (D m p).1 child
                (out m p) ((cell a m).read p) (W m a).selected
        else 0 := by
  intro k st clock x cap g r v chosen B z W T
  letI (m : cvqcPrivate15_Pick) : Fintype (T m) := Fintype.ofFinite _
  intro D F cell child out cc bad
  refine (OriginalForestActualFamily.pauliRead spec member j node A hClock Q hChart common hCommon
    G clear fresh retired blank hFresh hRet hBlank).trans ?_
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  by_cases hw : NativeCCZRun.originalCCZForestVisibleWidth v (F m a) cap
  · have hw' : NativeCCZRun.originalCCZForestVisibleWidth (cvqcPrivate15_V lam C)
        (NativePacketPathFields.adaptive P
          (Q.originalCCZSelectedNodeNext node (currentMember R member j node m j) split tracks
            (cvqcPrivate15_start beforeCCZ lam C + cvqcPrivate15_rank R j node * cvqcPrivate15_Rounds) (protocolFourGateSlots lam C)
            (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)))
          (cvqcPrivate15_start beforeCCZ lam C + cvqcPrivate15_rank R j node * cvqcPrivate15_Rounds) cvqcPrivate15_Rounds a common) (Vfy.msgBound (commonInput lam C)) := hw
    rw [if_pos hw',if_pos hw]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun d _ => ?_
    by_cases hl : originalCCZNodeLow v split q s d bad
    · rw [if_pos hl]
      have hClean (i : Fin 14) (hi : bad = some i) (u : Fin 14) (hu : u ≠ i) :=
        R.originalCCZNodeBadIndex_other leaf clear j node hClear i hi u hu
      exact OriginalForestActualFamily.lowRead spec member j node A a m Q hChart common hCommon clear fresh retired blank
        hFresh hRet hBlank q s d G bad hClean hl (originalNativeUseAux ((W m a).oldKeys.1 (bad.getD 0)))
        (W m a).oldKeys (W m a).order fallback hFallback
    · rw [if_neg hl]
  · have hw' : ¬ NativeCCZRun.originalCCZForestVisibleWidth (cvqcPrivate15_V lam C)
        (NativePacketPathFields.adaptive P
          (Q.originalCCZSelectedNodeNext node (currentMember R member j node m j) split tracks
            (cvqcPrivate15_start beforeCCZ lam C + cvqcPrivate15_rank R j node * cvqcPrivate15_Rounds) (protocolFourGateSlots lam C)
            (protocolFourReportSlots lam C) (Vfy.msgBound (commonInput lam C)))
          (cvqcPrivate15_start beforeCCZ lam C + cvqcPrivate15_rank R j node * cvqcPrivate15_Rounds) cvqcPrivate15_Rounds a common) (Vfy.msgBound (commonInput lam C)) := hw
    rw [if_neg hw',if_neg hw]


end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestActualHigh


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 15500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false
set_option linter.style.haveILetI false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TriorthogonalCCZ Distillation TrapCode CCZInjection CCZGlobalPreparationLayout
open OriginalCCZPhysicalBoundaryFamily
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs compiledTargetCircuit

private abbrev cvqcPrivate16_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate16_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate16_Rounds := cczDistillationNodeRounds
private abbrev cvqcPrivate16_Roots {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := Fin (cczRootJobIndices R.jobs).length
private abbrev cvqcPrivate16_Pick := Fin 14 → Fin 3 → Bool
private abbrev cvqcPrivate16_Mask (v : ℕ) := FutureUseMasks (nativeUseLayerGroupWidth v) 0 (14*10)
private abbrev cvqcPrivate16_Syn (v : ℕ) := NativeMeasuredWord (36*(3*7^v))
private abbrev cvqcPrivate16_Clear {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate16_Roots R → MagicSource d → RegisterBasis v 3 → ℂ
private abbrev cvqcPrivate16_Leaf {v d ambient : ℕ} (R : NativeCCZRun v d ambient) := cvqcPrivate16_Roots R → Fin (14^d) → Bool
private abbrev cvqcPrivate16_Slots (lam : ℕ) (C : TargetCircuit) := ∀ k : PreparationTreeKind,
  6*k.resourceRows (cvqcPrivate16_V lam C) ≤ protocolFourGateSlots lam C ∧ 3*k.resourceRows (cvqcPrivate16_V lam C) ≤ protocolFourReportSlots lam C
private abbrev cvqcPrivate16_Output (lam : ℕ) (C : TargetCircuit) := Qubits (compiledTargetCircuit lam C).outW.length → ℂ

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained offset : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam : ℕ} {C : TargetCircuit} {P : Prover}
variable {R : NativeCCZRun (cvqcPrivate16_V lam C) (cvqcPrivate16_D lam C) (Pprep lam C).n}
variable {place : PreparedRosterAddress (cvqcPrivate16_V lam C) (cvqcPrivate16_D lam C) (protocolPreparationJobs lam C) ↪ Fin (Pprep lam C).n}
variable {orders : TargetCCZIndex lam C → Fin 3 → Bool} {slots : cvqcPrivate16_Slots lam C}

variable (spec : OriginalForestActualRuntime (Vfy := Vfy) (prior := prior) (Pprep := Pprep)
  (context := context) (seed := seed) (bank := bank) (retained := retained) (offset := offset)
  (split := split) (tracks := tracks) (lam := lam) (C := C))
variable (member : cvqcPrivate16_Roots R → CCZPublicMembers (cvqcPrivate16_D lam C)) (j : cvqcPrivate16_Roots R) (node : CCZTreeNode (cvqcPrivate16_D lam C))
private abbrev cvqcPrivate16_rank := (R.literalForestNodeEquiv (j,node)).val
private abbrev cvqcPrivate16_clock := beforeCCZ.rounds (commonInput lam C)+(cvqcPrivate16_rank j node)*cvqcPrivate16_Rounds
variable (A : OriginalForestActualFamily (Vfy := Vfy) (beforeCCZ := beforeCCZ) (prior := prior)
  (bank := bank) (retained := retained) (offset := offset) (split := split) (tracks := tracks)
  R place orders slots member (cvqcPrivate16_rank j node))
variable {before after : List PreparationTreeKind}
variable (Q : CCZGlobalPreparationLayout (cvqcPrivate16_V lam C) (cvqcPrivate16_D lam C) (Pprep lam C).n before after)
variable (common : Transcript)
variable (G : Matrix (Qubits P.n) (Qubits (Pprep lam C).n) ℂ) (clear : cvqcPrivate16_Clear R)
variable (fresh : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate16_V lam C) ↪ Fin (Pprep lam C).n)
variable (retired : cvqcPrivate16_Roots R → QState (Pprep lam C).n) (blank : QState (Pprep lam C).n)
variable (leaf : cvqcPrivate16_Leaf R)
variable (a : Path P (cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node) cvqcPrivate16_Rounds) (m : cvqcPrivate16_Pick)
variable (q : cvqcPrivate16_Mask (cvqcPrivate16_V lam C)) (s : cvqcPrivate16_Syn (cvqcPrivate16_V lam C) × cvqcPrivate16_Syn (cvqcPrivate16_V lam C)) (d : OriginalDecoderPauliTape (cvqcPrivate16_V lam C))

/-- Stop at the actual accepted first-high cell of the original node.
The continuation is the same actual positive reader on the surviving original pad fibre. -/
def OriginalForestActualFamily.highCell : cvqcPrivate16_Output lam C :=
  let k := cvqcPrivate16_rank j node
  let cap := Vfy.msgBound (commonInput lam C)
  let v := cvqcPrivate16_V lam C
  let chosen := currentMember R member j node m
  let B := selectedFamily R member j node A.family m
  let z : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
  let W := onNode R chosen j node B z a
  let T := R.originalCCZForestSlots lam C (k+1) chosen → Pad (Positions v)
  letI : Fintype T := Fintype.ofFinite _
  let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
  let F := NativePacketPathFields.adaptive P
    (Q.originalCCZSelectedNodeNext node (chosen j) split tracks (cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap)
    (cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node) cvqcPrivate16_Rounds a common
  let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
  let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
  let out (p : T) := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank (D p).2
  if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧
      ¬originalCCZNodeLow v split q s d (R.originalCCZNodeBadIndex leaf j node) then
    (Fintype.card T : ℂ)⁻¹ • ∑ p : T,
      Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out p)
        (cell.read p) W.selected
  else 0

/-- The stopped contribution of a present original family on its
literal raw paths, disclosures, and Pauli tapes. -/
def OriginalForestActualFamily.highRead : cvqcPrivate16_Output lam C :=
  ∑ a : Path P (cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node) cvqcPrivate16_Rounds, ∑ m : cvqcPrivate16_Pick,
    ∑ q : cvqcPrivate16_Mask (cvqcPrivate16_V lam C), ∑ s : cvqcPrivate16_Syn (cvqcPrivate16_V lam C) × cvqcPrivate16_Syn (cvqcPrivate16_V lam C), ∑ d : OriginalDecoderPauliTape (cvqcPrivate16_V lam C),
      OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d

/-- Each realized first-high cell already contains a positive
accepted output, including when its actual successor is absent. -/
theorem OriginalForestActualFamily.highCell_nonneg (y : Qubits (compiledTargetCircuit lam C).outW.length) :
    0 ≤ (OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d y).re := by
  unfold OriginalForestActualFamily.highCell
  dsimp only
  split
  · simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← Complex.ofReal_natCast,
      ← Complex.ofReal_inv, Complex.re_ofReal_mul, Complex.re_sum]
    apply mul_nonneg (by positivity)
    refine Finset.sum_nonneg fun p _ => ?_
    apply Q.originalNodePauliReadout_re_nonneg
    exact fun ρ hρ z => (((OriginalForestActualFamily.nodeCell spec member j node A a m).positive p ρ hρ).1 z).1
  · exact le_rfl

/-- The literal Pauli reader uses the current order bits only in its
disclosed-member predicate. A missing final Bell round gives zero. -/
theorem OriginalForestActualFamily.highCell_eq_on_currentOrder
    (o : cvqcPrivate16_Pick)
    (hOrder : ∀ i g, R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false = o i g) :
    let k := cvqcPrivate16_rank j node
    let cap := Vfy.msgBound (commonInput lam C)
    let v := cvqcPrivate16_V lam C
    let chosen := currentMember R member j node m
    let B := selectedFamily R member j node A.family m
    let z : R.originalCCZForestSlots lam C k chosen → Pad (Positions v) := fun _ => ⟨0,0⟩
    let T := R.originalCCZForestSlots lam C (k+1) chosen → Pad (Positions v)
    let D := R.originalCCZForestNextPadEquiv (lam := lam) (C := C) chosen j node
    let F := NativePacketPathFields.adaptive P
      (Q.originalCCZSelectedNodeNext node (chosen j) split tracks (cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node)
        (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) cap)
      (cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node) cvqcPrivate16_Rounds a common
    let cell := OriginalForestActualFamily.nodeCell spec member j node A a m
    let child (u : Fin 14 → RegisterBasis v 3) := ∏ i, clear j (node.childSource i) (u i)
    let out (p : T) := pureNodeOutside R chosen j node B z slots clear orders fresh retired blank (D p).2
    letI : Fintype T := Fintype.ofFinite _
    OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d =
      if NativeCCZRun.originalCCZForestVisibleWidth v F cap ∧
          ¬originalCCZNodeLow v split q s d (R.originalCCZNodeBadIndex leaf j node) then
        (Fintype.card T : ℂ)⁻¹ • ∑ p : T,
          Q.originalNodePauliReadout node (chosen j) split tracks R.π cap F q s d G (D p).1 child (out p)
            (cell.read p) (fun b => ∀ i, chosen j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i))
      else 0 := by
  intro k cap v chosen B z T D F cell child out
  letI : Fintype T := Fintype.ofFinite _
  let E := selectedPadEquiv R member j node lam C m
  have hWitness (p : R.originalCCZForestSlots lam C k chosen → Pad (Positions v)) :
      B.witness p = A.family.witness (E.symm p) :=
    (congrArg B.witness (E.apply_symm_apply p).symm).trans
      (selectedFamily_witness R member j node A.family m (E.symm p))
  have hGeo : B.HasGeometry := fun p => by rw [hWitness]; exact A.geometry _
  have hOrders : (B.witness z).run.orders = R.orders := by rw [hWitness]; exact A.order _
  have hSelected := onNode_selected_eq_common R chosen j node B hGeo a z hOrders
  have hKeep : (onNode R chosen j node B z a).selected =
      (fun b => ∀ i, chosen j node i = orderedNativeUseMembers (useDecodedBit (b.1 i).2.2) (o i)) := by
    funext b
    have ho (i : Fin 14) : (fun g => R.orders.getD
      (cczUseControlJob (firstNodeJob (R.rootAt j).before node) i g) false) = o i := funext (hOrder i)
    exact propext ((hSelected b).trans (by simp only [ho]))
  unfold OriginalForestActualFamily.highCell
  dsimp only
  rw [show (onNode R chosen j node B z a).selected = _ from hKeep]

theorem OriginalForestActualFamily.highCell_eq_zero_of_short
    (hShort : P.steps.length < cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node+154) :
    OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d = 0 := by
  unfold OriginalForestActualFamily.highCell
  dsimp only
  refine if_neg fun h => (Nat.not_le_of_gt hShort) ?_
  exact NativeCCZRun.originalCCZForestVisibleWidth_length (cvqcPrivate16_V lam C) P _ _ _ a common h.1

theorem OriginalForestActualFamily.highCell_eq_zero_of_no_bad
    (hBad : R.originalCCZNodeBadIndex leaf j node = none) :
    OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d = 0 := by
  simp only [OriginalForestActualFamily.highCell,hBad,originalCCZNodeLow,not_true,and_false,if_false]

/-- The stopped mass is the sum of the actual original selected high
cells in the disclosure order used by the literal budget. -/
theorem OriginalForestActualFamily.highRead_total :
    (∑ y, (OriginalForestActualFamily.highRead spec member j node A Q common G clear fresh retired blank leaf y).re) =
      ∑ m : cvqcPrivate16_Pick, ∑ a : Path P (cvqcPrivate16_clock (beforeCCZ := beforeCCZ) j node) cvqcPrivate16_Rounds,
        ∑ q : cvqcPrivate16_Mask (cvqcPrivate16_V lam C), ∑ s : cvqcPrivate16_Syn (cvqcPrivate16_V lam C) × cvqcPrivate16_Syn (cvqcPrivate16_V lam C), ∑ d : OriginalDecoderPauliTape (cvqcPrivate16_V lam C), ∑ y,
          (OriginalForestActualFamily.highCell spec member j node A Q common G clear fresh retired blank leaf a m q s d y).re := by
  unfold OriginalForestActualFamily.highRead
  simp only [Finset.sum_apply,Complex.re_sum]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Qubits (compiledTargetCircuit lam C).outW.length)))]
  rw [Finset.sum_comm]

end

end QSampVerif.HNTest.NativeMeasurement

end


