-- Prove2me | Definitions.hex_ac.hex_0e.Def_CVQC_TargetCircuit_740e3ff6f5
-- name    : CVQC_TargetCircuit_740e3ff6f5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:32:19.369487+00:00
-- url     : https://prove2.me/theorems/ac0eb538-5a3d-5f19-a130-b155eb83140a
-- title:
--   Target Retained Four Effect
-- statement:
--   - **Target Retained Four Effect.** The literal target effect on every incoming density is the same on accepted continuations with the same physical record and retained packet keys. The complete strict original target guards are preserved.
--   - **Target Original Forest Start Geometry.** The original initial root and leaf pad banks have exactly the dimension of the complete physical forest register.
--   - **Original Forest Target View.** Original Section 10 admission and the protected target view along all extensions of the actual admitted boundary.
--   - **Target Short Reply.** One target round with an insufficient clipped reply makes every literal accepted target word vanish, even on a signed input at the actual grouped source boundary.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetRetainedFourEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetRetainedFourEffect.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestStartGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestStartGeometry.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestTargetView](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestTargetView.lean), [Lem_QSampVerif_ProtocolNativeTargetShortReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeTargetShortReply.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestTerminalGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestTerminalGeometry.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestTerminalReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestTerminalReference.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestTerminalPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestTerminalPads.lean), [Lem_QSampVerif_ProtocolTargetPhysicalRetainedReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPhysicalRetainedReadout.lean), [Lem_QSampVerif_ProtocolTargetPhysicalRetainedCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPhysicalRetainedCentered.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestCentered.lean), [Lem_QSampVerif_ProtocolTargetOriginalDependentForestCentered](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalDependentForestCentered.lean), [Lem_QSampVerif_ProtocolTargetOriginalForestPadTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetOriginalForestPadTransport.lean), [Lem_QSampVerif_ProtocolNativeOriginalForestCenteredRead](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalForestCenteredRead.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetRetainedFourEffect.lean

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

import Definitions.hex_05.hex_a4.Def_CVQC_Protocol_72fbdd92c0
import Definitions.hex_55.hex_6a.Def_CVQC_TargetCircuit_2fc56cd748
import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_fb.hex_77.Def_CVQC_CCZ_5a6ec44e83
import Definitions.hex_bf.hex_10.Def_CVQC_CCZ_7ae02d90e7
import Definitions.hex_70.hex_91.Def_CVQC_TargetCircuit_ad354713d8
import Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d
import Definitions.hex_e5.hex_7c.Def_CVQC_TargetCircuit_bc821ddf8b
import Definitions.hex_12.hex_d5.Def_CVQC_Protocol_4ddab61719
import Definitions.hex_47.hex_a6.Def_CVQC_CCZ_cf980ba0ab
import Definitions.hex_9c.hex_e4.Def_CVQC_CCZ_34ebec9e63
import Definitions.hex_5f.hex_62.Def_CVQC_Protocol_6b1b2e9dd7


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetRetainedFourEffect


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 14700
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

private noncomputable def cvqcPrivate1_retainedTargetGuardedOutput
    {v ambient lam : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ) (π : Equiv.Perm (Positions v)) (chart : TargetSelectedPhysicalInput v lam C ambient)
    (pads : TargetPhysicalPadInput v lam C) (orders : (TargetCCZIndex lam C × Fin 3) → Bool)
    (past : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) : ℂ :=
  let count := (targetReadRounds lam C).length
  if ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length then
    ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
      let o := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz orders
      let cb (tr : Transcript) := (chart.command split tracks o (protocolFourGateSlots lam C)
        (protocolFourReportSlots lam C) (tr.length-start)).take cap
      let b := (d.withOutput z).padRefinement orders
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (pads.tape π split tracks b)).1
      let K := adaptivePathKraus P cb start count a past
      if (targetNativePauliPath_adaptive π cap b z P cb start a past).passes 0 count mask then (K * ρ * Kᴴ).trace else 0
  else 0

private theorem cvqcPrivate1_retainedTargetGuardedOutput_prefix
    {v ambient lam : ℕ} {C : TargetCircuit} (P : Prover) (hOut : C.outW.Nodup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (start cap : ℕ) (π : Equiv.Perm (Positions v)) (chart : TargetSelectedPhysicalInput v lam C ambient)
    (pads : TargetPhysicalPadInput v lam C) (orders : (TargetCCZIndex lam C × Fin 3) → Bool)
    (left right : Transcript) (hLen : left.length = right.length)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) :
    cvqcPrivate1_retainedTargetGuardedOutput P hOut split tracks start cap π chart pads orders left ρ z =
      cvqcPrivate1_retainedTargetGuardedOutput P hOut split tracks start cap π chart pads orders right ρ z := by
  unfold cvqcPrivate1_retainedTargetGuardedOutput
  dsimp only
  split
  next _ =>
    apply Finset.sum_congr rfl
    intro d _
    apply Finset.sum_congr rfl
    intro a _
    let b := (d.withOutput z).padRefinement orders
    let o := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz orders
    let send (j : ℕ) := (chart.command split tracks o (protocolFourGateSlots lam C)
      (protocolFourReportSlots lam C) (j-start)).take cap
    let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (pads.tape π split tracks b)).1
    exact targetNativeSelectedPath_trace_prefix_congr π cap b z P send start left right hLen a mask ρ
  next _ => rfl

/-- The literal target effect on every incoming density is the same on
accepted continuations with the same physical record and retained
packet keys. The complete strict original target guards are preserved. -/
theorem protocolNativeLiteralTargetReadout_eq_of_selectedInput
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (left right : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tape : Str) (tr : Transcript) := V.output (V.view x tape tr)
    let orders (tape : Str) (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    ∀ (L M : TargetAcceptedLayout v depth ambient lam C)
      (R T : NativeCCZRun v depth ambient) (hJobsR : R.jobs = protocolPreparationJobs lam C)
      (hJobsT : T.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (s t : NativeCCZKeyState v)
      (initialL initialR : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let viewData (B : TargetAcceptedLayout v depth ambient lam C) (U : NativeCCZRun v depth ambient)
          (tape : Str) (past : Transcript) (k : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))) :=
        ∀ tr, past <+: tr → let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
          U.stateAt split tracks (beforeCCZ.rounds x) cap tr = some k ∧
          retained view = encOpt (some k.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation U.π)),tup U.roster] ∧
          seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)
      R.π = T.π →
      L.selectedPadInput R hJobsR hDepth s initialL = M.selectedPadInput T hJobsT hDepth t initialR →
      L.perm = flatTrapPermutation R.π → M.perm = flatTrapPermutation T.π →
      L.roster = R.roster → M.roster = T.roster →
      L.selectedPhysicalInput R hJobsR hDepth s = M.selectedPhysicalInput T hJobsT hDepth t →
      orders leftTape = orders rightTape → left.length = start → right.length = start →
      offset x = unary (offset x).length → viewData L R leftTape left s initialL → viewData M T rightTape right t initialR →
      nativeAcceptedOutput P (next leftTape) (output leftTape) start count left ρ (List.ofFn z) =
        nativeAcceptedOutput P (next rightTape) (output rightTape) start count right ρ (List.ofFn z) := by
  intro x μ v depth ambient cap start count next output orders L M R T hJobsR hJobsT hDepth s t initialL initialR viewData
    hPerm hPads hPermL hPermR hRosterL hRosterR hChart hOrder hLenL hLenR hOffset hViewL hViewR
  let lChart := L.selectedPhysicalInput R hJobsR hDepth s
  let rChart := M.selectedPhysicalInput T hJobsT hDepth t
  let lPad := L.selectedPadInput R hJobsR hDepth s initialL
  let rPad := M.selectedPadInput T hJobsT hDepth t initialR
  let E := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
  let width := (compiledTargetCircuit lam C).outW.length
  have hDecodeL := targetNativeAcceptedOutput_compiled_decode lam C P (next leftTape) (output leftTape) start count left ρ z
  have hDecodeR := targetNativeAcceptedOutput_compiled_decode lam C P (next rightTape) (output rightTape) start count right ρ z
  have hReplayL : nativeAcceptedOutput P (next leftTape) (fun tr => nativeOutputWord width (output leftTape tr))
      start count left ρ (E z) = cvqcPrivate1_retainedTargetGuardedOutput P hOut split tracks start cap R.π lChart lPad (orders leftTape) left ρ z :=
    protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
      hRuntime lam C hOut leftTape left P ρ z L R hJobsR hDepth s initialL hPermL hRosterL hLenL hOffset hViewL
  have hReplayR : nativeAcceptedOutput P (next rightTape) (fun tr => nativeOutputWord width (output rightTape tr))
      start count right ρ (E z) = cvqcPrivate1_retainedTargetGuardedOutput P hOut split tracks start cap T.π rChart rPad (orders rightTape) right ρ z :=
    protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
      hRuntime lam C hOut rightTape right P ρ z M T hJobsT hDepth t initialR hPermR hRosterR hLenR hOffset hViewR
  have hEq : cvqcPrivate1_retainedTargetGuardedOutput P hOut split tracks start cap R.π lChart lPad (orders leftTape) left ρ z =
      cvqcPrivate1_retainedTargetGuardedOutput P hOut split tracks start cap T.π rChart rPad (orders rightTape) right ρ z := by
    have hc : lChart = rChart := hChart
    have hp : lPad = rPad := hPads
    rw [hc,hp,hPerm,hOrder]
    exact cvqcPrivate1_retainedTargetGuardedOutput_prefix P hOut split tracks start cap T.π rChart rPad
      (orders rightTape) left right (hLenL.trans hLenR.symm) ρ z
  exact hDecodeL.symm.trans (hReplayL.trans (hEq.trans (hReplayR.symm.trans hDecodeR)))

/-- Pair the original target continuation when the two lower ledgers select the same physical packets and effective keys. -/
theorem protocolNativeLiteralTargetReadout_eq_of_retainedFourBank
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (left right : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tape : Str) (tr : Transcript) := V.output (V.view x tape tr)
    let orders (tape : Str) (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    ∀ (L M : TargetAcceptedLayout v depth ambient lam C)
      (R T : NativeCCZRun v depth ambient) (hJobsR : R.jobs = protocolPreparationJobs lam C)
      (hJobsT : T.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (s : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let viewData (B : TargetAcceptedLayout v depth ambient lam C) (U : NativeCCZRun v depth ambient)
          (tape : Str) (past : Transcript) :=
        ∀ tr, past <+: tr → let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
          U.stateAt split tracks (beforeCCZ.rounds x) cap tr = some s ∧
          retained view = encOpt (some s.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation U.π)),tup U.roster] ∧
          seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)
      L.RetainedFourBankEq M → R.RetainedKeysEq T →
      L.perm = flatTrapPermutation R.π → M.perm = flatTrapPermutation T.π →
      L.roster = R.roster → M.roster = T.roster →
      L.selectedPhysicalInput R hJobsR hDepth s = M.selectedPhysicalInput T hJobsT hDepth s →
      orders leftTape = orders rightTape → left.length = start → right.length = start →
      offset x = unary (offset x).length → viewData L R leftTape left → viewData M T rightTape right →
      nativeAcceptedOutput P (next leftTape) (output leftTape) start count left ρ (List.ofFn z) =
        nativeAcceptedOutput P (next rightTape) (output rightTape) start count right ρ (List.ofFn z) := by
  intro x μ v depth ambient cap start count next output orders L M R T hJobsR hJobsT hDepth s initial viewData
    hBank hRun hPermL hPermR hRosterL hRosterR hChart hOrder hLenL hLenR hOffset hViewL hViewR
  have hPads := hBank.selectedPadInput R T hJobsR hJobsT hDepth s hRosterL hRosterR hRun initial
  exact protocolNativeLiteralTargetReadout_eq_of_selectedInput V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut P leftTape rightTape left right ρ z L M R T hJobsR hJobsT hDepth s s initial initial
    hRun.perm hPads hPermL hPermR hRosterL hRosterR hChart hOrder hLenL hLenR hOffset hViewL hViewR

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestStartGeometry


set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 11000
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement FourRosterReplay
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate2_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate2_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate2_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate2_Four (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Letter := ZMod 2 × ZMod 2
private abbrev cvqcPrivate2_PadTable (lam : ℕ) (C : TargetCircuit) :=
  ((OriginalRosterCCZRows (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (cvqcPrivate2_Jobs lam C) → cvqcPrivate2_Letter) × TargetOriginalFourRootPads (cvqcPrivate2_V lam C) lam C)
private abbrev cvqcPrivate2_StartWords (lam : ℕ) (C : TargetCircuit) := OriginalRosterAfterFourCCZWords (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) (cvqcPrivate2_Jobs lam C)

private def cvqcPrivate2_pairedRootWordEquiv (jobs : List PreparationTreeKind) (v : ℕ) :
    (∀ i : cvqcPrivate2_Four jobs, cvqcPrivate2_Word (originalRosterWidth jobs v i) × cvqcPrivate2_Word (originalRosterWidth jobs v i)) ≃
      ((∀ i : cvqcPrivate2_Four jobs, cvqcPrivate2_Word (originalRosterWidth jobs v i)) × (∀ i : cvqcPrivate2_Four jobs, cvqcPrivate2_Word (originalRosterWidth jobs v i))) where
  toFun p := (fun i => (p i).1,fun i => (p i).2)
  invFun p i := (p.1 i,p.2 i)
  left_inv p := funext fun i => Prod.eta (p i)
  right_inv p := Prod.eta p

private def cvqcPrivate2_startWordsPadPairEquiv (lam : ℕ) (C : TargetCircuit) : cvqcPrivate2_PadTable lam C ≃ cvqcPrivate2_StartWords lam C × cvqcPrivate2_StartWords lam C :=
  let word := fourOriginalRosterTerminalWordEquiv (cvqcPrivate2_Jobs lam C) (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C)
  let bits : cvqcPrivate2_Letter ≃ Bool × Bool := ((mbqcReportDecodeEquiv 0).symm).prodCongr (mbqcReportDecodeEquiv 0).symm
  let cc := (Equiv.arrowCongr (Equiv.refl _) bits).trans (Equiv.arrowProdEquivProdArrow _ _ _)
  let four := (cvqcPrivate2_pairedRootWordEquiv (cvqcPrivate2_Jobs lam C) (cvqcPrivate2_V lam C)).trans (word.prodCongr word)
  (cc.prodCongr four).trans
    ⟨fun p => ((p.2.1,p.1.1),(p.2.2,p.1.2)),fun p => ((p.1.2,p.2.2),(p.1.1,p.2.1)),fun _ => rfl,fun _ => rfl⟩

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient)
variable (hJobs : R.jobs = cvqcPrivate2_Jobs lam C)
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate2_D lam C))

include hJobs in
/-- The original initial root and leaf pad banks have exactly the dimension of the complete physical forest register. -/
theorem targetOriginalCCZForestStart_card :
    let S := R.originalCCZForestSlots lam C 0 member
    let _ : Fintype S := R.originalCCZForestSlotsFintype S
    Fintype.card (cvqcPrivate2_StartWords lam C) = Fintype.card (RegisterBasis (cvqcPrivate2_V lam C) (Fintype.card S)) := by
  intro S _
  let A := R.OriginalCCZForestSlot lam C
  let e : S ≃ A :=
    ⟨Subtype.val,fun a => ⟨a,by rw [show S = Set.univ from R.originalCCZForestSlots_zero lam C member]; trivial⟩,
      fun a => Subtype.ext rfl,fun _ => rfl⟩
  let full := (targetOriginalForestPadBanks R hJobs).trans (targetOriginalForestPhysicalPadEquiv R)
  let law := full.trans (Equiv.arrowCongr e.symm (Equiv.refl _))
  let packed : (S → Pad (Positions (cvqcPrivate2_V lam C))) ≃
      RegisterBasis (cvqcPrivate2_V lam C) (Fintype.card S) × RegisterBasis (cvqcPrivate2_V lam C) (Fintype.card S) :=
    (Equiv.arrowCongr (Fintype.equivFin S) (padComponents (Positions (cvqcPrivate2_V lam C))).symm).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  have hCard := Fintype.card_congr ((cvqcPrivate2_startWordsPadPairEquiv lam C).symm.trans (law.trans packed))
  apply Nat.pow_left_injective (by decide : (2 : ℕ) ≠ 0)
  simpa only [pow_two,Fintype.card_prod] using hCard

variable (B : TargetAcceptedLayout (cvqcPrivate2_V lam C) (cvqcPrivate2_D lam C) ambient lam C) (hRoster : B.roster = R.roster)
variable (hDepth : 0 < cvqcPrivate2_D lam C) (s : NativeCCZKeyState (cvqcPrivate2_V lam C))

private theorem cvqcPrivate2_targetOriginalFreshPacketPlacement_prepared
    (z : TargetOriginalFreshPacket lam C × Fin (3*7^cvqcPrivate2_V lam C)) :
    targetOriginalFreshPacketPlacement B R hJobs hRoster hDepth s z ∈ forestSelectedWires B.place isPreparedLeaf := by
  let v := cvqcPrivate2_V lam C
  let d := cvqcPrivate2_D lam C
  let input := B.selectedPhysicalInput R hJobs hDepth s
  rcases z with ⟨(q | ⟨i,b⟩) | ⟨i,b⟩,u⟩
  · exact ⟨targetInitialPreparedAddress v d lam C q u,Or.inr rfl,rfl⟩
  · let h := targetHadamardOperand_gate i
    let a := targetHadamardResourceAddress v d lam C i.val (targetHadamardOperand i) h (finTwoEquiv.symm b,u)
    refine ⟨a,Or.inr rfl,?_⟩
    exact (congrFun (B.selectedPhysicalInput_hadamard R hJobs hDepth s i.val (targetHadamardOperand i) h)
      (finTwoEquiv.symm b,u)).symm
  · let j := targetOriginalCCZRootEquiv R hJobs i
    let root := R.rootAt j
    let P := root.layout
    let jobs := cczGlobalJobs d root.before root.after
    let hChart : jobs = cvqcPrivate2_Jobs lam C := root.jobsEq.symm.trans hJobs
    let a := targetCCZFreshPreparedAddress v d root.before root.after b u
    let addr := transportPreparedRosterAddress hChart a
    have hZero : addr.2.1.val = 0 := (transportPreparedRosterAddress_coordinates hChart a).1
    refine ⟨addr,Or.inr hZero,?_⟩
    have hWire := preparationRosterWire_transport v d ambient hChart P.bits P.base P.sourceRounds B.bits B.base B.sourceRounds
      P.π B.perm P.tapes P.keys B.tapes B.keys P.tapes_length B.tapesLength P.dataFits B.dataFits P.keysFit B.keysFit
      (root.rosterEq.trans hRoster.symm) a
    have hChosen := congrFun (B.selectedPhysicalInput_ccz R hJobs hDepth s i).2 (b,u)
    exact hWire.symm.trans hChosen.symm

private theorem cvqcPrivate2_targetOriginalCCZForestStart_subset :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    Set.range place ⊆ forestSelectedWires B.place isPreparedLeaf := by
  intro place w hw
  rcases hw with ⟨⟨⟨j,a⟩ | b,u⟩,rfl⟩
  · let e := targetOriginalCCZRootEquiv R hJobs
    obtain ⟨i,rfl⟩ := e.surjective j
    let root := R.rootAt (e i)
    obtain ⟨hStart,hEnd⟩ := targetCCZRootIndex_run_bounds i R hJobs
    obtain ⟨p,⟨hp,_⟩,he⟩ := B.originalCCZBlock_place_in_interval (hJobs.symm.trans root.jobsEq) i hStart hEnd
      ⟨(a,u),rfl⟩
    exact ⟨p,hp,he⟩
  · exact R.cvqcPrivate2_targetOriginalFreshPacketPlacement_prepared hJobs B hRoster hDepth s (b,u)

/-- The original CCZ entry uses every selected post-Four live wire and keeps all other wires in its fixed outside state. -/
theorem targetOriginalCCZForestStart_range {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ reports) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let start := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C 0 member)
    let F := B.fourReplay gates reports hSlots
    Set.range start = forestSelectedWires F.originalWirePlacement isPreparedLeaf := by
  intro place start F
  apply F.originalRosterAfterFourCCZ_range_of_subset_card start _ (R.targetOriginalCCZForestStart_card hJobs member)
  have hSubset := R.cvqcPrivate2_targetOriginalCCZForestStart_subset hJobs B hRoster hDepth s
  rw [R.originalCCZForestPlaceOn_range]
  rintro w ⟨p,_,u,h⟩
  exact hSubset ⟨(p,u),h⟩

/-- The first original CCZ cut carries exactly the normalized post-Four reference, before applying its first high check. -/
theorem targetOriginalCCZForestStart_reference {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ reports) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let S := R.originalCCZForestSlots lam C 0 member
    let roles := @Fintype.card S (R.originalCCZForestSlotsFintype S)
    let start := R.originalCCZForestPlaceOn place S
    let F := B.fourReplay gates reports hSlots
    let L := F.originalRosterAfterFourCCZPlacement
    let A := ambientPacketBasis start
    let ξ (r : AmbientPacketReference start) : ℂ := if r = (fun _ => false) then 1 else 0
    L * nativePacketUniformReference (cvqcPrivate2_StartWords lam C) * Lᴴ =
      (liveReference (RegisterBasis (cvqcPrivate2_V lam C) roles) (amplitudeDensity ξ)).submatrix A A := by
  intro place S roles start F L A ξ
  exact F.originalRosterAfterFourCCZPlacement_frontierReference start
    (R.targetOriginalCCZForestStart_range hJobs member B hRoster hDepth s hSlots)

/-- The first normalized forest charge is exactly the reference mass of the same original ambient operator at the Four cut. -/
theorem targetOriginalCCZForestStart_mass {n gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ reports)
    (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let S := R.originalCCZForestSlots lam C 0 member
    let roles := @Fintype.card S (R.originalCCZForestSlotsFintype S)
    let start := R.originalCCZForestPlaceOn place S
    let F := B.fourReplay gates reports hSlots
    let L := F.originalRosterAfterFourCCZPlacement
    let A := ambientPacketBasis start
    let ξ (r : AmbientPacketReference start) : ℂ := if r = (fun _ => false) then 1 else 0
    refMass (L * nativePacketUniformReference (cvqcPrivate2_StartWords lam C) * Lᴴ) K =
      refMass ((liveReference (RegisterBasis (cvqcPrivate2_V lam C) roles) (amplitudeDensity ξ)).submatrix A A) K := by
  intro place S roles start F L A ξ
  exact congrArg (fun Ω : Matrix (Qubits ambient) (Qubits ambient) ℂ => refMass Ω K)
    (R.targetOriginalCCZForestStart_reference hJobs member B hRoster hDepth s hSlots)

/-- The complete original forest starts with the same blank outside column as the post-Four physical placement. -/
theorem targetOriginalCCZForestStart_blank {gates reports : ℕ}
    (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows (cvqcPrivate2_V lam C) ≤ gates ∧ 3*k.resourceRows (cvqcPrivate2_V lam C) ≤ reports)
    (x : Qubits ambient) :
    let place := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let start := R.originalCCZForestPlaceOn place (R.originalCCZForestSlots lam C 0 member)
    let F := B.fourReplay gates reports hSlots
    F.originalRosterAfterFourCCZBlank x =
      if (ambientPacketBasis start x).2 = (fun _ => false) then 1 else 0 := by
  intro place start F
  exact F.originalRosterAfterFourCCZBlank_frontier start
    (R.targetOriginalCCZForestStart_range hJobs member B hRoster hDepth s hSlots) x

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestTargetView


set_option autoImplicit false
set_option maxHeartbeats 1500000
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
private abbrev cvqcPrivate3_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

variable {Vfy beforeCCZ prior : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
variable {bank context seed retained : Str → Str}
variable {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
variable {lam past : ℕ} {C : TargetCircuit}

private abbrev cvqcPrivate3_Boundary (Vfy beforeCCZ : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (lam : ℕ) (C : TargetCircuit) (past : ℕ) :=
  OriginalCCZBoundaryRealization (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) (Pprep lam C).n lam C Vfy (commonInput lam C)
    (beforeCCZ.rounds (commonInput lam C)) (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) past split tracks

/-- Original Section 10 admission and the protected target view along
all extensions of the actual admitted boundary. -/
structure ProtocolOriginalForestTargetView
    (prior : ClassicalVerifier) (bank retained : Str → Str)
    (A : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C past) : Prop where
  perm : A.layout.perm = flatTrapPermutation A.run.π
  complete : beforeCCZ.rounds (commonInput lam C)+A.run.horizon ≤ prior.rounds (commonInput lam C)
  read : ∀ tr : Transcript, A.prior <+: tr →
    let x := commonInput lam C
    let view := Vfy.view x A.tape tr
    let state := A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) tr
    bank view = tup [wireList (List.ofFn (flatTrapPermutation A.run.π)),tup A.run.roster] ∧
    retained view = encOpt (state.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
    prior.output (prior.view x A.tape tr) = state.map (fun _ => [])

/-- The same original verifier tape and an extended admitted prefix
retain the original callbacks across the next CCZ boundary. -/
theorem ProtocolOriginalForestTargetView.extend
    {later : ℕ} {A : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    {B : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C later}
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hRun : B.run = A.run) (hLayout : B.layout = A.layout)
    (hTape : B.tape = A.tape) (hPrefix : A.prior <+: B.prior) :
    ProtocolOriginalForestTargetView prior bank retained B := by
  refine ⟨?_,?_,?_⟩
  · rw [hRun,hLayout]
    exact h.perm
  · rw [hRun]
    exact h.complete
  · intro tr hTr view state
    have hr := h.read tr (hPrefix.trans hTr)
    change bank (Vfy.view (commonInput lam C) B.tape tr) =
      tup [wireList (List.ofFn (flatTrapPermutation B.run.π)),tup B.run.roster] ∧
      retained (Vfy.view (commonInput lam C) B.tape tr) =
        encOpt ((B.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) tr).map
          (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
      prior.output (prior.view (commonInput lam C) B.tape tr) =
        (B.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) tr).map (fun _ => [])
    rw [hRun,hTape]
    exact hr

/-- An admitted completed Section 10 state gives the actual target
seed and all original runtime inputs, including the decoded zero pads. -/
theorem ProtocolOriginalForestTargetView.initial
    {A : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (τ : Transcript) (hPrefix : A.prior <+: τ) (hLength : τ.length = prior.rounds (commonInput lam C))
    (s : NativeCCZKeyState (cvqcPrivate3_V lam C))
    (hState : A.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) τ = some s) :
    let x := commonInput lam C
    let start := prior.rounds x
    let B := A.layout
    let plans := preparationRosterPlans (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) B.bits B.perm (protocolPreparationJobs lam C) B.tapes
    ∃ initial : RegisterKeys (cvqcPrivate3_V lam C) (cvqcPrivate3_Width lam C),
      (∀ q : Fin (cvqcPrivate3_Width lam C), ∃ L : PreparationLeafPlacement .zero (cvqcPrivate3_V lam C) B.base (Pprep lam C).n B.sourceRounds plans,
        B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
        initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation (cvqcPrivate3_V lam C))
          (L.distillationBank B.keys) 0 (cvqcPrivate3_D lam C) ⟨0,by decide⟩) ∧
      ∀ tr : Transcript, τ <+: tr → let view := Vfy.view x A.tape tr
        (prior.output (prior.view x A.tape (tr.take start))).isSome = true ∧
        A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) tr = some s ∧
        retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation A.run.π)),tup A.run.roster] ∧
        seed view = tup ((targetInitialLiveGeometry (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) lam C).rows B.place initial) := by
  intro x start B plans
  obtain ⟨initial,hSeeds,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed (cvqcPrivate3_V lam C) (cvqcPrivate3_D lam C) B.bits B.base
    (Pprep lam C).n B.sourceRounds lam C Vfy start B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  have hPass : (prior.output (prior.view x A.tape τ)).isSome = true := by
    rw [(h.read τ hPrefix).2.2,hState]
    rfl
  refine ⟨initial,fun q => ?_,?_⟩
  · obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
    exact ⟨L,hBank,hPad⟩
  intro tr hTr view
  have hsLength : τ.length = start := hLength
  have ht : tr.take start = τ := hsLength ▸ (List.prefix_iff_eq_take.mp hTr).symm
  have hS : A.run.stateAt split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) tr = some s := by
    rw [← A.run.stateAt_take_completed split tracks (beforeCCZ.rounds x) (Vfy.msgBound x) start tr h.complete
      (hsLength ▸ hTr.length_le),ht]
    exact hState
  have hAt := h.read tr (hPrefix.trans hTr)
  have hBank : bank view = tup [wireList (List.ofFn B.perm),tup B.roster] := by
    rw [h.perm,A.roster]
    exact hAt.1
  refine ⟨by rwa [ht],hS,?_,hAt.1,hSeeds A.tape tr (hContext Vfy lam C A.tape tr _ _ hBank)⟩
  rw [hAt.2.1,hS]
  rfl

/-- A failed original Section 10 state contributes no accepted
target output along any continuation of its completed raw prefix. -/
theorem ProtocolOriginalForestTargetView.reject
    {A : cvqcPrivate3_Boundary Vfy beforeCCZ Pprep split tracks lam C past}
    (h : ProtocolOriginalForestTargetView prior bank retained A)
    (hPrior : ∀ tr : Transcript,
      let x := commonInput lam C
      (Vfy.output (Vfy.view x A.tape tr)).isSome = true →
      (prior.output (prior.view x A.tape (tr.take (prior.rounds x)))).isSome = true)
    (τ : Transcript) (hPrefix : A.prior <+: τ)
    (hLength : τ.length = prior.rounds (commonInput lam C))
    (hState : A.run.stateAt split tracks (beforeCCZ.rounds (commonInput lam C)) (Vfy.msgBound (commonInput lam C)) τ = none) :
    ∀ tr : Transcript, τ <+: tr → Vfy.output (Vfy.view (commonInput lam C) A.tape tr) = none := by
  intro tr hTr
  have ht : tr.take (prior.rounds (commonInput lam C)) = τ :=
    hLength ▸ (List.prefix_iff_eq_take.mp hTr).symm
  have hMissing := (h.read τ hPrefix).2.2.trans (congrArg (Option.map fun _ => []) hState)
  cases ha : Vfy.output (Vfy.view (commonInput lam C) A.tape tr) with
  | none => rfl
  | some z =>
    have hPass := hPrior tr (by rw [ha]; rfl)
    rw [ht,hMissing] at hPass
    cases hPass

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeTargetShortReply


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup

/-- One target round with an insufficient clipped reply makes every
literal accepted target word vanish, even on a signed input at the
actual grouped source boundary. -/
theorem protocolNativeWeightedTargetCuts_trace_zero_of_shortReply
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str)
    (start : ℕ) (history : Transcript) (weight : Qubits (compiledTargetCircuit lam C).outW.length → ℝ)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let cap := V.msgBound x
    let entry := prior.rounds x
    let count := (targetReadRounds lam C).length
    let width := (compiledTargetCircuit lam C).outW.length
    history.length = start → start ≤ front.rounds x → entry = front.rounds x+1+protocolThroughCCZRounds lam C →
    (¬ ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (entry+j)).outW.length) →
    (protocolNativeWeightedTargetCuts front prior V P lam C tape start history
      (fun s => nativeOutputWord width (some s)) weight * ρ).trace = 0 := by
  intro x μ v cap entry count width hHistory hStart hPrior hShort
  rw [protocolNativeWeightedTargetCuts_trace_nativeOutput]
  refine Finset.sum_eq_zero fun a _ => ?_
  dsimp only
  split
  · refine Finset.sum_eq_zero fun c _ => ?_
    split
    · rename_i hAccepted
      obtain ⟨hLast,B,R,hJobs,hDepth,state,initial,hPerm,hRoster,hOffset,_,hView,_⟩ :=
        protocolNativeWeightedTargetCuts_initializedBank hFront hAuth hLayout hRun hMsg hFrontMsg
          hContext hSeed P lam C tape start history hHistory hStart hPrior a c hAccepted
      refine Finset.sum_eq_zero fun z _ => ?_
      let next (tr : Transcript) := (V.next (V.view x tape tr)).take cap
      let out (tr : Transcript) := V.output (V.view x tape tr)
      let middle := adaptiveResourceHistory P next start (front.rounds x-start) a history
      let last := adaptiveResourceHistory P next (front.rounds x) (entry-front.rounds x) c middle
      let K := adaptivePathKraus P next start (front.rounds x-start) a history
      let J := adaptivePathKraus P next (front.rounds x) (entry-front.rounds x) c middle
      let input := J * (K * ρ * Kᴴ) * Jᴴ
      have hDecode := targetNativeAcceptedOutput_compiled_decode lam C P next out entry count last input z
      have hZero := protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed
        split tracks hRuntime lam C hOut tape last P input z B R hJobs hDepth state initial hPerm hRoster hLast hOffset hView
      rw [if_neg hShort,hDecode] at hZero
      change (_ : ℂ) * nativeAcceptedOutput P next out entry count last input (List.ofFn z) = 0
      rw [hZero,mul_zero]
    · rfl
  · rfl

/-- Short target replies make the original grouped effect zero for
every source log, including the chosen realizing transcript of each
retained record. -/
theorem protocolGroupedSourceEffect_zero_of_shortTargetReply
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (hSuffix : ProtocolNativeSourceSuffixCallbacks S b V suffix offset family)
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (base : Str)
    (weight : Qubits (compiledTargetCircuit lam C).outW.length → ℝ) (log : RSPAttemptLog) :
    let x := commonInput lam C
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    let entry := prior.rounds x
    let count := (targetReadRounds lam C).length
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let decode (s : Str) := nativeOutputWord (compiledTargetCircuit lam C).outW.length (some s)
    entry = front.rounds x+1+protocolThroughCCZRounds lam C → V.rounds x = entry+count →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true) →
    (∀ tape tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take entry))).isSome = true) →
    (¬ ∀ j < count, targetReadPadWidth v lam C j ≤ min (V.msgBound x) (nativePacketProverStep P (entry+j)).outW.length) →
    protocolGroupedSourceEffect S p V x P decode weight later log = 0 := by
  intro x v entry count p N later decode hPrior hTarget hFrontGuard hPriorGuard hShort
  have hTime : front.rounds x ≤ entry := by rw [hPrior]; omega
  have hCut := protocolGroupedSourceEffect_weightedTargetCuts (prior := prior) hFront hSuffix
    P lam C base decode weight log hTime hTarget hFrontGuard hPriorGuard
  change protocolGroupedSourceEffect S p V x P decode weight later log =
    if h : ∃ w, ProtocolSourceLogRealized S p (V.msgBound x) later log w then
      let w := h.choose
      protocolNativeWeightedTargetCuts front prior V P lam C w.1 (2*N) w.2 decode weight
    else 0 at hCut
  rw [hCut]
  split
  · rename_i hReal
    let w := hReal.choose
    have hw := hReal.choose_spec
    have hFrontTime : 2*N ≤ front.rounds x := by
      let plans := protocolRosterPlansFromTape lam C (offset x).length base
      have hPre := (hFront lam C base).2.2.2.2.2.2.1
      change front.rounds x = (2*N+1)+mbqcPlanEdgeRounds plans+
        ((protocolPreparationGeometry lam C).map MBQCDimensions.terminalRounds).sum at hPre
      omega
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro ρ
    rw [Matrix.zero_mul, Matrix.trace_zero]
    exact protocolNativeWeightedTargetCuts_trace_zero_of_shortReply hFront hAuth hLayout hRun hMsg hFrontMsg
      hContext hSeed hRuntime P lam C hOut w.1 (2*N) w.2 weight ρ hw.1 hFrontTime hPrior hShort
  · rfl

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalGeometry


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate5_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate5_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate5_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

private theorem cvqcPrivate5_originalCCZFrontierPackets_complete {d : ℕ} (hDepth : 0 < d) (member : CCZPublicMembers d) :
    originalCCZFrontierPackets member (cczTreeNodeOrder d) [] = Set.range ((cczTreeRoot hDepth).retainedPacket member) := by
  unfold originalCCZFrontierPackets
  rw [cczLiveSources_root hDepth]
  ext p
  change ((∃ a ∈ ({Sum.inr (cczTreeRoot hDepth)} : Finset (MagicSource d)), ∃ r, a.packet member r = p) ∨
    ∃ n ∈ ([] : List (CCZTreeNode d)), ∃ a : CCZNodeAuxPacket, Sum.inr (n,a) = p) ↔ _
  simp only [List.not_mem_nil,false_and,exists_false,or_false,Finset.mem_singleton]
  constructor
  · rintro ⟨_,rfl,r,h⟩
    exact ⟨r,h⟩
  · rintro ⟨r,h⟩
    exact ⟨_,rfl,r,h⟩

variable {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)

theorem originalCCZTreePrefix_complete (j : Fin (cczRootJobIndices R.jobs).length) :
    R.originalCCZTreePrefix R.nodes j = cczTreeNodeOrder depth := by
  let n := cczDistillationNodes depth
  have h : (j.val+1)*n ≤ R.nodes := Nat.mul_le_mul_right n (Nat.succ_le_of_lt j.isLt)
  have hLen : (cczTreeNodeOrder depth).length ≤ R.nodes-j.val*n := by
    rw [cczTreeNodeOrder_length]
    change n ≤ R.nodes-j.val*n
    rw [Nat.add_mul,one_mul] at h
    exact Nat.le_sub_of_add_le (by omega)
  unfold originalCCZTreePrefix
  exact List.take_of_length_le hLen

/-- The terminal forest keeps exactly the original triples and all of the target's unopened packets. -/
theorem originalCCZForestSlots_complete {lam : ℕ} {C : TargetCircuit} (hDepth : 0 < depth)
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers depth)
    (j : Fin (cczRootJobIndices R.jobs).length) (p : CCZTreePacket depth) :
    Sum.inl (j,p) ∈ R.originalCCZForestSlots lam C R.nodes member ↔
      p ∈ Set.range ((cczTreeRoot hDepth).retainedPacket (member j)) := by
  have hPrefix := R.originalCCZTreePrefix_complete j
  have hRest : R.originalCCZTreeRest R.nodes j = [] := by unfold originalCCZTreeRest; rw [hPrefix,List.drop_length]
  change p ∈ originalCCZFrontierPackets (member j) (R.originalCCZTreePrefix R.nodes j) (R.originalCCZTreeRest R.nodes j) ↔ _
  rw [hPrefix,hRest,cvqcPrivate5_originalCCZFrontierPackets_complete hDepth]

variable {ambient lam : ℕ} {C : TargetCircuit}

/-- The original target CCZ read uses the retained triple from the corresponding final forest root. -/
theorem targetOriginalCCZForestTerminal_rootWire
    (R : NativeCCZRun (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) ambient) (B : TargetAcceptedLayout (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate5_Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate5_D lam C) (s : NativeCCZKeyState (cvqcPrivate5_V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate5_D lam C))
    (i : TargetCCZIndex lam C) (q : Fin 3) (u : Fin (3*7^cvqcPrivate5_V lam C)) :
    let root := cczTreeRoot hDepth
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let e := targetOriginalCCZRootEquiv R hJobs
    member (e i) root = cczStateMembers ((e i).val*cczDistillationNodes (cvqcPrivate5_D lam C)) s.verifierState root →
    geom (.inl (e i,root.retainedPacket (member (e i)) q),u) = input.root i (q,u) := by
  intro root input geom e hMember
  let L := R.originalCCZReplayBlock B hJobs (e i)
  let first := (e i).val*cczDistillationNodes (cvqcPrivate5_D lam C)
  let live := cczStateMembers (depth := cvqcPrivate5_D lam C) first s.verifierState
  let retained := s.live (targetCCZRootPlacement L hDepth first s) (targetCCZRootOrigin L hDepth first s B.keyDigits)
  have hChart : input.root i = L.originalNodeDecoderActivePlace root live :=
    (B.selectedDecoderRoot_fromLedger R hJobs hRoster hDepth s (fun _ => ⟨0,0⟩) i retained rfl).1
  have hSelection : root.retainedPacket (member (e i)) q = root.retainedPacket live q := by
    unfold CCZTreeNode.retainedPacket
    rw [hMember]
  change L.place (root.retainedPacket (member (e i)) q,u) = _
  rw [hSelection,← L.originalNodeDecoderActivePlace_at root live q u]
  exact (congrFun hChart (q,u)).symm

/-- The final forest placement is exactly the original loaded target wire set, with all retired forest wires in its exterior. -/
theorem targetOriginalCCZForestTerminal_range
    (R : NativeCCZRun (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) ambient) (B : TargetAcceptedLayout (cvqcPrivate5_V lam C) (cvqcPrivate5_D lam C) ambient lam C)
    (hJobs : R.jobs = cvqcPrivate5_Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate5_D lam C) (s : NativeCCZKeyState (cvqcPrivate5_V lam C))
    (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate5_D lam C)) :
    let root := cczTreeRoot hDepth
    let input := B.selectedPhysicalInput R hJobs hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    (∀ j, member j root = cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate5_D lam C)) s.verifierState root) →
    Set.range final = input.initialWires := by
  intro root input geom final hMember
  let e := targetOriginalCCZRootEquiv R hJobs
  have hRoot (i : TargetCCZIndex lam C) (q : Fin 3) (u : Fin (3*7^cvqcPrivate5_V lam C)) :=
    R.targetOriginalCCZForestTerminal_rootWire B hJobs hRoster hDepth s member i q u (hMember (e i))
  rw [R.originalCCZForestPlaceOn_range]
  ext w
  constructor
  · rintro ⟨⟨j,p⟩|p,hp,u,hw⟩
    · obtain ⟨q,hq⟩ := (R.originalCCZForestSlots_complete hDepth member j p).1 hp
      obtain ⟨i,rfl⟩ := e.surjective j
      subst p
      exact Or.inr (Or.inr (Or.inl ⟨i,(q,u),(hRoot i q u).symm.trans hw⟩))
    · rcases p with (q | ⟨i,b⟩) | ⟨i,b⟩
      · exact Or.inl ⟨(q,u),hw⟩
      · exact Or.inr (Or.inl ⟨i,(finTwoEquiv.symm b,u),hw⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨i,(b,u),hw⟩))
  · rintro (⟨⟨q,u⟩,hw⟩ | ⟨i,⟨b,u⟩,hw⟩ | ⟨i,⟨q,u⟩,hw⟩ | ⟨i,⟨b,u⟩,hw⟩)
    · exact ⟨.inr (.inl (.inl q)),trivial,u,hw⟩
    · refine ⟨.inr (.inl (.inr (i,finTwoEquiv b))),trivial,u,?_⟩
      change input.hadamard i (finTwoEquiv.symm (finTwoEquiv b),u) = w
      rwa [finTwoEquiv.symm_apply_apply]
    · exact ⟨.inl (e i,root.retainedPacket (member (e i)) q),
        (R.originalCCZForestSlots_complete hDepth member _ _).2 ⟨q,rfl⟩,u,(hRoot i q u).trans hw⟩
    · exact ⟨.inr (.inr (i,b)),trivial,u,hw⟩

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalReference


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 11100
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.TriorthogonalCCZ.NativeCCZRun

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection NativeFixedTranscript
open scoped Classical Matrix

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate6_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate6_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate6_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient) (B : TargetAcceptedLayout (cvqcPrivate6_V lam C) (cvqcPrivate6_D lam C) ambient lam C)
variable (hJobs : R.jobs = cvqcPrivate6_Jobs lam C) (hRoster : B.roster = R.roster) (hDepth : 0 < cvqcPrivate6_D lam C) (s : NativeCCZKeyState (cvqcPrivate6_V lam C))
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate6_D lam C))

include hRoster in
/-- The original target selects each completed physical root and each unopened target packet exactly once. -/
theorem targetOriginalCCZForestTerminal_surjective :
    let node := cczTreeRoot hDepth
    (∀ j, member j node = cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate6_D lam C)) s.verifierState node) →
    Function.Surjective (targetPhysicalInitialRead (B.selectedPhysicalInput R hJobs hDepth s)) := by
  intro root hMember
  let e := targetOriginalCCZRootEquiv R hJobs
  let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
  let input := B.selectedPhysicalInput R hJobs hDepth s
  let place (a : TargetOriginalFreshPacket lam C ⊕ (TargetCCZIndex lam C × Fin 3)) : R.OriginalCCZForestSlot lam C :=
    match a with
    | .inl p => .inr p
    | .inr (i,r) => .inl (e i,root.retainedPacket (member (e i)) r)
  have hSlot : Function.Injective place := by
    rintro (a | ⟨i,r⟩) (b | ⟨j,q⟩) he
    · exact congrArg Sum.inl (Sum.inr.inj he)
    · cases he
    · cases he
    · have hs : (e i,root.retainedPacket (member (e i)) r) = (e j,root.retainedPacket (member (e j)) q) := Sum.inl.inj he
      have hi := e.injective (congrArg Prod.fst hs)
      subst j
      have hr := (cczRetainedPacket root (member (e i))).injective (congrArg Prod.snd hs)
      subst q
      rfl
  have hMap (a : (TargetOriginalFreshPacket lam C ⊕ (TargetCCZIndex lam C × Fin 3)) × Fin (3*7^cvqcPrivate6_V lam C)) :
      geom (place a.1,a.2) = input.initialPacketWire a := by
    rcases a with ⟨p | ⟨i,r⟩,u⟩
    · rfl
    · exact R.targetOriginalCCZForestTerminal_rootWire B hJobs hRoster hDepth s member i r u (hMember (e i))
  apply targetPhysicalInitialRead_surjective_of_packetWire
  intro a b h
  have he := geom.injective ((hMap a).trans (h.trans (hMap b).symm))
  have hBit := congrArg Prod.snd he
  exact Prod.ext (hSlot (congrArg Prod.fst he)) hBit

/-- The last complete forest reference becomes the original normalized target reference with the same ambient operator and outside amplitude. -/
theorem targetOriginalCCZForestTerminal_mass {n : ℕ}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hMember : ∀ j,
      member j (cczTreeRoot hDepth) = cczStateMembers (j.val*cczDistillationNodes (cvqcPrivate6_D lam C)) s.verifierState (cczTreeRoot hDepth))
    (K : Matrix (Qubits n) (Qubits ambient) ℂ) :
    let chart := B.selectedPhysicalInput R hJobs hDepth s
    let geom := R.targetOriginalCCZForestPlace B hJobs hRoster hDepth s
    let final := R.originalCCZForestPlaceOn geom (R.originalCCZForestSlots lam C R.nodes member)
    let hRange := R.targetOriginalCCZForestTerminal_range B hJobs hRoster hDepth s member hMember
    ∀ ξ : AmbientPacketReference final → ℂ,
      let η := targetPlacedFrontierOutside chart final hRange ξ
      let Ω := nativePacketUniformReference (targetChronologicalBasis (cvqcPrivate6_V lam C) lam C Unit hOut split tracks 0)
      let E := targetOriginalInitialPlacement chart hOut split tracks η
      let A := ambientPacketBasis final
      refMass Ω (K * E) = refMass ((liveReference _ (amplitudeDensity ξ)).submatrix A A) K := by
  intro chart geom final hRange ξ
  exact targetOriginalInitialPlacement_frontierMass chart final hRange
    (R.targetOriginalCCZForestTerminal_surjective B hJobs hRoster hDepth s member hMember) hOut split tracks ξ K

end

end QSampVerif.TriorthogonalCCZ.NativeCCZRun

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestTerminalPads


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8400
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
  Distillation TriorthogonalCCZ CCZInjection
open scoped Classical

noncomputable section

private abbrev cvqcPrivate7_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate7_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate7_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate7_Magic (v lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C → Fin 3 → Report v × Report v
private abbrev cvqcPrivate7_Packet (lam : ℕ) (C : TargetCircuit) := TargetOriginalFreshPacket lam C ⊕ (TargetCCZIndex lam C × Fin 3)

/-- Read the three original fresh banks from the physical input at the target cut. -/
def TargetPhysicalPadInput.originalFreshBanks {v lam : ℕ} {C : TargetCircuit} (key : TargetPhysicalPadInput v lam C) :
    TargetOriginalFourPadBanks v lam C :=
  ((key.initial,key.hadamard),fun p => (key.ccz p.1).2 p.2)

/-- The target reader's complete input uses each fresh bank and each original retained root key exactly once. -/
def targetOriginalRetainedPadInputEquiv (v lam : ℕ) (C : TargetCircuit) :
    TargetOriginalFourPadBanks v lam C × cvqcPrivate7_Magic v lam C ≃ TargetPhysicalPadInput v lam C where
  toFun p := p.1.targetInput p.2
  invFun key := (key.originalFreshBanks,fun i => (key.ccz i).1)
  left_inv p := by rcases p with ⟨⟨⟨initial,hadamard⟩,aux⟩,magic⟩; rfl
  right_inv key := by cases key; rfl

namespace TriorthogonalCCZ.NativeCCZRun

variable {ambient lam : ℕ} {C : TargetCircuit}
variable (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient)
variable (hJobs : R.jobs = cvqcPrivate7_Jobs lam C) (hDepth : 0 < cvqcPrivate7_D lam C)
variable (member : Fin (cczRootJobIndices R.jobs).length → CCZPublicMembers (cvqcPrivate7_D lam C))

/-- The last forest packet set is indexed by the original target input roles and actual selected root triples. -/
def targetOriginalCCZForestTerminalSlotsEquiv :
    cvqcPrivate7_Packet lam C ≃ {q // q ∈ R.originalCCZForestSlots lam C R.nodes member} := by
  let e := targetOriginalCCZRootEquiv R hJobs
  let root := cczTreeRoot hDepth
  let place (p : cvqcPrivate7_Packet lam C) : R.OriginalCCZForestSlot lam C :=
    match p with
    | .inl a => .inr a
    | .inr (i,r) => .inl (e i,root.retainedPacket (member (e i)) r)
  have hMem (p : cvqcPrivate7_Packet lam C) : place p ∈ R.originalCCZForestSlots lam C R.nodes member := by
    rcases p with a | ⟨i,r⟩
    · trivial
    · exact (R.originalCCZForestSlots_complete hDepth member (e i) _).mpr ⟨r,rfl⟩
  apply Equiv.ofBijective (fun p => ⟨place p,hMem p⟩)
  constructor
  · rintro (a | ⟨i,r⟩) (b | ⟨j,q⟩) he
    · exact congrArg Sum.inl (Sum.inr.inj (congrArg Subtype.val he))
    · cases congrArg Subtype.val he
    · cases congrArg Subtype.val he
    · have he : (e i,root.retainedPacket (member (e i)) r) =
          (e j,root.retainedPacket (member (e j)) q) := Sum.inl.inj (congrArg Subtype.val he)
      have hi := e.injective (congrArg Prod.fst he)
      subst j
      have hr := (cczRetainedPacket root (member (e i))).injective (congrArg Prod.snd he)
      subst q
      rfl
  · rintro ⟨⟨j,a⟩ | p,hm⟩
    · obtain ⟨r,hr⟩ := (R.originalCCZForestSlots_complete hDepth member j a).mp hm
      refine ⟨.inr (e.symm j,r), Subtype.ext ?_⟩
      change Sum.inl (e (e.symm j),root.retainedPacket (member (e (e.symm j))) r) = Sum.inl (j,a)
      rw [e.apply_symm_apply,hr]
    · exact ⟨.inl p,rfl⟩

theorem targetOriginalCCZForestTerminalSlotsEquiv_root (i : TargetCCZIndex lam C) (r : Fin 3) :
    ((R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inr (i,r))).val) =
      .inl (targetOriginalCCZRootEquiv R hJobs i,
        (cczTreeRoot hDepth).retainedPacket (member (targetOriginalCCZRootEquiv R hJobs i)) r) := rfl

theorem targetOriginalCCZForestTerminalSlotsEquiv_fresh (a : TargetOriginalFreshPacket lam C) :
    ((R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inl a)).val) = .inr a := rfl

/-- The exact uniform final forest key is the original physical target key including all fresh supplies. -/
def targetOriginalCCZForestTerminalPadEquiv :
    ((R.originalCCZForestSlots lam C R.nodes member) → Pad (Positions (cvqcPrivate7_V lam C))) ≃ TargetPhysicalPadInput (cvqcPrivate7_V lam C) lam C :=
  let A := Pad (Positions (cvqcPrivate7_V lam C))
  let slots := R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member
  let separate := (Equiv.arrowCongr slots.symm (Equiv.refl A)).trans (Equiv.sumArrowEquivProdArrow _ _ A)
  let magic := ((Equiv.curry (TargetCCZIndex lam C) (Fin 3) A).trans
    (Equiv.piCongrRight fun _ : TargetCCZIndex lam C => Equiv.arrowCongr (Equiv.refl _) (padComponents _).symm))
  (separate.trans ((targetOriginalFreshPacketPadEquiv (cvqcPrivate7_V lam C) lam C).symm.prodCongr magic)).trans
    (targetOriginalRetainedPadInputEquiv (cvqcPrivate7_V lam C) lam C)

theorem targetOriginalCCZForestTerminalPadEquiv_magic
    (p : (R.originalCCZForestSlots lam C R.nodes member) → Pad (Positions (cvqcPrivate7_V lam C)))
    (i : TargetCCZIndex lam C) (r : Fin 3) :
    let key := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member p
    padComponents _ ((key.ccz i).1 r) = p (R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inr (i,r))) := by
  intro key
  exact (padComponents _).apply_symm_apply _

theorem targetOriginalCCZForestTerminalPadEquiv_fresh
    (p : (R.originalCCZForestSlots lam C R.nodes member) → Pad (Positions (cvqcPrivate7_V lam C)))
    (a : TargetOriginalFreshPacket lam C) :
    let key := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member p
    targetOriginalFreshPacketPadEquiv (cvqcPrivate7_V lam C) lam C key.originalFreshBanks a =
      p (R.targetOriginalCCZForestTerminalSlotsEquiv hJobs hDepth member (.inl a)) := by
  intro key
  exact congrFun ((targetOriginalFreshPacketPadEquiv (cvqcPrivate7_V lam C) lam C).apply_symm_apply _) a

/-- Reindex the uniform final original forest key average into the literal target pad law. -/
theorem targetOriginalCCZForestTerminalPad_average {Y : Type*} [AddCommMonoid Y] [Module ℂ Y]
    (read : TargetPhysicalPadInput (cvqcPrivate7_V lam C) lam C → Y) :
    let S := R.originalCCZForestSlots lam C R.nodes member
    let _ : Fintype S := R.originalCCZForestSlotsFintype S
    let E := R.targetOriginalCCZForestTerminalPadEquiv hJobs hDepth member
    (Fintype.card (S → Pad (Positions (cvqcPrivate7_V lam C))) : ℂ)⁻¹ • ∑ p, read (E p) =
      (Fintype.card (TargetPhysicalPadInput (cvqcPrivate7_V lam C) lam C) : ℂ)⁻¹ • ∑ k, read k := by
  intro S _ E
  rw [E.sum_comp,Fintype.card_congr E]

end TriorthogonalCCZ.NativeCCZRun

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPhysicalRetainedReadout


set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 12800
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate8_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate8_Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev cvqcPrivate8_Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev cvqcPrivate8_Density (P : Prover) := Matrix (Qubits P.n) (Qubits P.n) ℂ

/-- The original strict target records and physical callbacks define a single linear downstream reader on the padded boundary. -/
def targetPhysicalRetainedReadout {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : cvqcPrivate8_Orders lam C → Transcript → Str)
    (π : Equiv.Perm (Positions v)) (order : cvqcPrivate8_Orders lam C) (key : TargetPhysicalPadInput v lam C) :
    (cvqcPrivate8_Orders lam C → cvqcPrivate8_Density P) →ₗ[ℂ] (Qubits C.outW.length → ℂ) := by
  let book (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement order
  let selected (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
    targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
  let K (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start (cvqcPrivate8_Count lam C)) :=
    adaptivePathKraus P (next (selected z d)) start (cvqcPrivate8_Count lam C) a past
  let passed (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start (cvqcPrivate8_Count lam C)) :=
    let b := book z d
    let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (key.tape π split tracks b)).1
    (targetNativePauliPath_adaptive π cap b z P (next (selected z d)) start a past).passes 0 (cvqcPrivate8_Count lam C) mask
  let read (ρ : cvqcPrivate8_Orders lam C → cvqcPrivate8_Density P) (z : Qubits C.outW.length) :=
    ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start (cvqcPrivate8_Count lam C),
      if passed z d a then (K z d a * ρ (selected z d) * (K z d a)ᴴ).trace else 0
  refine { toFun := read, map_add' := ?_, map_smul' := ?_ }
  · intro ρ σ
    funext z
    change read (ρ+σ) z = read ρ z + read σ z
    simp only [read,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : passed z d a <;> simp [h,Matrix.mul_add,Matrix.add_mul,Matrix.trace_add]
  · intro c ρ
    funext z
    change read (c • ρ) z = c * read ρ z
    simp only [read,Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
    by_cases h : passed z d a
    · simp only [h,if_true,Pi.smul_apply,Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul,smul_eq_mul]
    · simp only [h,if_false,mul_zero]

/-- The exact guarded target continuation is a positive effect on each original physical input. -/
theorem targetPhysicalRetainedReadout_nonneg {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : cvqcPrivate8_Orders lam C → Transcript → Str)
    (π : Equiv.Perm (Positions v)) (order : cvqcPrivate8_Orders lam C) (key : TargetPhysicalPadInput v lam C)
    (ρ : cvqcPrivate8_Orders lam C → cvqcPrivate8_Density P) (hρ : ∀ s, (ρ s).PosSemidef) (z : Qubits C.outW.length) :
    0 ≤ targetPhysicalRetainedReadout hOut split tracks P cap start past next π order key ρ z := by
  unfold targetPhysicalRetainedReadout
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun a _ => ?_
  let selected := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
  let K := adaptivePathKraus P (next selected) start (cvqcPrivate8_Count lam C) a past
  split
  · exact ((hρ selected).mul_mul_conjTranspose_same K).trace_nonneg
  · exact le_rfl

/-- For a fixed original selected physical clock, only the length of the earlier accepted transcript enters the retained reader. -/
theorem targetPhysicalRetainedReadout_prefix_eq_of_length {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past earlier : Transcript) (hClock : past.length = earlier.length)
    (next : cvqcPrivate8_Orders lam C → ℕ → Str)
    (π : Equiv.Perm (Positions v)) (order : cvqcPrivate8_Orders lam C) (key : TargetPhysicalPadInput v lam C) :
    targetPhysicalRetainedReadout hOut split tracks P cap start past (fun s => next s ∘ List.length) π order key =
      targetPhysicalRetainedReadout hOut split tracks P cap start earlier (fun s => next s ∘ List.length) π order key := by
  apply LinearMap.ext
  intro ρ
  funext z
  unfold targetPhysicalRetainedReadout
  simp only [LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => ?_
  let b := (d.withOutput z).padRefinement order
  let mask := (targetOriginalNativeReadPadTapeEquiv hOut π split tracks b (key.tape π split tracks b)).1
  let selected := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
  exact targetNativeSelectedPath_trace_prefix_congr π cap b z P (next selected) start past earlier hClock a mask (ρ selected)

/-- The literal target guard gives exactly the canonical retained readout of the same input density and full raw suffix. -/
theorem protocolNativeLiteralTargetReadout_physicalRetained
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (past : Transcript)
    (P : Prover) (ρ : cvqcPrivate8_Density P) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := cvqcPrivate8_Count lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tr : Transcript) := V.output (V.view x tape tr)
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let key := B.selectedPadInput R hJobs hDepth state initial
      let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
      let cb (sel : cvqcPrivate8_Orders lam C) (tr : Transcript) := (chart.command split tracks sel gates reports (tr.length-start)).take cap
      let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → past.length = start → offset x = unary (offset x).length →
      (∀ tr, past <+: tr → let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
        R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) →
      ∀ z : Qubits C.outW.length,
        nativeAcceptedOutput P next output start count past ρ (List.ofFn z) =
          if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start past cb R.π order key (fun _ => ρ) z else 0 := by
  intro x μ v depth ambient gates reports cap start count next output B R hJobs hDepth state initial chart key order cb hasWidth
    hPerm hRoster hPast hOffset hActual z
  have h := protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut tape past P ρ z B R hJobs hDepth state initial hPerm hRoster hPast hOffset hActual
  rw [← targetNativeAcceptedOutput_compiled_decode lam C P next output start count past ρ z]
  exact h

/-- The canonical clean readout has the compiled target law with a first-high remainder. The input uses the same placed matrix at each selected physical continuation. -/
theorem targetPhysicalRetainedReadout_weightedOrderCleanMass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : cvqcPrivate8_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate8_Count lam C ≤ P.steps.length)
    (G : cvqcPrivate8_Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (cvqcPrivate8_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (budget : ℝ)
    (hBudget : (Fintype.card (cvqcPrivate8_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s) ≤ budget)
    (w : cvqcPrivate8_Orders lam C → Equiv.Perm (Positions v) → ℝ) (hw : ∀ o π, 0 ≤ w o π) (hWeight : ∀ o π, w o π ≤ 1) :
    let Secrets := TargetPhysicalSecrets v lam C
    let column (k : Secrets) (sel : cvqcPrivate8_Orders lam C) := G sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
    let born (k : Secrets) (z : Qubits C.outW.length) :=
      (targetPhysicalRetainedReadout hOut split tracks P cap start past next k.1 k.2.1 k.2.2
        (fun sel => (w k.2.1 k.1 : ℂ) • amplitudeDensity (column k sel)) z).re
    let uniform (z : Qubits C.outW.length) := ∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * born k z
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro Secrets column born uniform
  let unweighted (k : Secrets) (z : Qubits C.outW.length) :=
    (targetPhysicalRetainedReadout hOut split tracks P cap start past next k.1 k.2.1 k.2.2
      (fun sel => amplitudeDensity (column k sel)) z).re
  let one : targetGatePastBasis v lam C Unit 0 → ℂ := fun _ => 1
  have hOne : nativePlainMass one ≤ 1 := by
    change nativePlainMass (fun _ : Unit => (1 : ℂ)) ≤ 1
    simp [nativePlainMass]
  obtain ⟨q,hq,high,hHigh,hMass⟩ := targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedOrderMean hOut split tracks cap P
    next start past unweighted hLen G aux one hOne budget hBudget w hw hWeight (by
      intro k z _
      change (∑ d : TargetStrictGateTape lam C, ∑ a : Path P start (cvqcPrivate8_Count lam C), (_ : ℂ)).re = _
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      let b := (d.withOutput z).padRefinement k.2.1
      let sel := targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let K := adaptivePathKraus P (next sel) start (cvqcPrivate8_Count lam C) a past
      let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
      let passed := (targetNativePauliPath_adaptive k.1 cap b z P (next sel) start a past).passes 0 (cvqcPrivate8_Count lam C) mask
      let χ := G sel *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks b (1 : Matrix Unit Unit ℂ) (fun _ : Unit => 1)
      change ((if passed then (K * amplitudeDensity (column k sel) * Kᴴ).trace else 0) : ℂ).re =
        if passed then bornWeight (adaptivePath P (next sel) start (cvqcPrivate8_Count lam C) a past χ).2 else 0
      have hOrder (i : TargetCCZIndex lam C) : (record.padRefinement k.2.1).order i.val = b.order i.val :=
        funext fun j => (record.padRefinement_order k.2.1 i j).trans ((d.withOutput z).padRefinement_order k.2.1 i j).symm
      have hCol : column k sel = χ := congrArg (G sel *ᵥ ·)
        (k.2.2.initialColumn_eq_of_cczOrders hOut k.1 split tracks _ b hOrder (1 : Matrix Unit Unit ℂ) (fun _ : Unit => 1))
      by_cases h : passed
      · rw [if_pos h,if_pos h,hCol]
        exact adaptivePathKraus_trace_dyad P (next sel) start (cvqcPrivate8_Count lam C) a past _
      · rw [if_neg h,if_neg h,Complex.zero_re])
  refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hMass⟩
  have hBorn (k : Secrets) : born k z = w k.2.1 k.1 * unweighted k z := by
    simp only [born,unweighted,← Pi.smul_def,map_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  refine (targetPhysicalSecrets_uniform_sum (fun k => born k z)).trans ?_
  simp_rw [hBorn]
  simp only [← Finset.mul_sum,mul_left_comm ((Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹)]
  exact (hHigh z).2

theorem targetPhysicalRetainedReadout_weightedCleanMass {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : Transcript) (next : cvqcPrivate8_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate8_Count lam C ≤ P.steps.length)
    (G : cvqcPrivate8_Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : Fin (cvqcPrivate8_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (budget : ℝ)
    (hBudget : (Fintype.card (cvqcPrivate8_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G s) ≤ budget)
    (w : Equiv.Perm (Positions v) → ℝ) (hw : ∀ π, 0 ≤ w π) (hWeight : ∀ π, w π ≤ 1) :
    let Secrets := TargetPhysicalSecrets v lam C
    let column (k : Secrets) (sel : cvqcPrivate8_Orders lam C) := G sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1)
    let born (k : Secrets) (z : Qubits C.outW.length) :=
      (targetPhysicalRetainedReadout hOut split tracks P cap start past next k.1 k.2.1 k.2.2
        (fun sel => (w k.1 : ℂ) • amplitudeDensity (column k sel)) z).re
    let uniform (z : Qubits C.outW.length) := ∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * born k z
    ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget :=
  targetPhysicalRetainedReadout_weightedOrderCleanMass hOut split tracks P cap start past next hLen G aux record budget hBudget
    (fun _ π => w π) (fun _ π => hw π) (fun _ π => hWeight π)


end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPhysicalRetainedCentered


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 12700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate9_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate9_Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev cvqcPrivate9_Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- Combine the exact positive clean rows and both original exceptional histograms on the compiled output alphabet. -/
theorem targetPositiveReadouts_withExceptions {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (clean : I → Qubits C.outW.length → ℂ) (hCleanPos : ∀ i z, 0 ≤ clean i z)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass)
    (hClean : ∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : Qubits C.outW.length → ℝ,
      (∀ z, 0 ≤ high z ∧ (clean i z).re = q*compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
      (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget i) :
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * clean i (route z)) +
       (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro compiled route Y
  choose q hq high hDecomp hHigh using hClean
  let target (z : Qubits C.outW.length) := compiledTargetLaw lam C (some (List.ofFn z))
  let coeff := ∑ i, weight i * q i
  let tail (z : Qubits C.outW.length) := ∑ i, weight i * high i z
  let auth (z : Qubits C.outW.length) := tail z + early z
  let decay := (2/3 : ℝ)^(3^v)
  have hLaw (z : Qubits compiled.outW.length) : compiled.outputDist z = target (route z) := by
    let e : Qubits C.outW.length ≃ Qubits compiled.outW.length :=
      Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    exact (congrArg compiled.outputDist (e.apply_symm_apply z).symm).trans
      (compiledTarget_outputDist_atWord lam C (e.symm z))
  have hReal (i : I) (z : Qubits C.outW.length) : clean i z = ((q i * target z + high i z : ℝ) : ℂ) := by
    apply Complex.ext
    · exact (hDecomp i z).2
    · exact (Complex.nonneg_iff.mp (hCleanPos i z)).2.symm
  have hPure (z : Qubits C.outW.length) : (∑ i, (weight i : ℂ) * clean i z) = ((coeff * target z + tail z : ℝ) : ℂ) := by
    simp only [hReal,coeff,tail,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_sum,Finset.sum_mul,mul_add,← mul_assoc,
      Finset.sum_add_distrib]
  have hY : Y = (fun z => ((coeff * target z + prep z + auth z : ℝ) : ℂ)) ∘ route := by
    funext z
    change (∑ i, (weight i : ℂ) * clean i (route z)) + (prep (route z) : ℂ) + (early (route z) : ℂ) = _
    rw [hPure]
    simp only [Function.comp_apply,Complex.ofReal_add,auth]
    ring
  have hTail : (∑ z, tail z) ≤ decay * mass := by
    calc
      _ = ∑ i, weight i * (∑ z, high i z) := by
        simp only [tail,Finset.mul_sum]
        exact Finset.sum_comm
      _ ≤ ∑ i, weight i * (decay * budget i) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hHigh i) (hWeight i)
      _ = decay * (∑ i, weight i * budget i) := by simp only [mul_left_comm (weight _),← Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left hBudget (by positivity)
  have hAuthPos (z : Qubits C.outW.length) : 0 ≤ auth z :=
    add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hWeight i) (hDecomp i z).1) (hEarlyPos z)
  have hAuth : (∑ z, auth z) ≤ ((M : ℝ)*decay)*mass := by
    have hChecksR : (checks : ℝ)+1 ≤ M := by exact_mod_cast hChecks
    calc
      _ = (∑ z, tail z)+(∑ z, early z) := by simp only [auth,Finset.sum_add_distrib]
      _ ≤ decay*mass + (checks : ℝ)*decay*mass := add_le_add hTail hEarly
      _ = ((checks : ℝ)+1)*decay*mass := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hChecksR (by positivity)) hMass
  rw [hY,show (fun z => (compiled.outputDist z : ℂ)) = (fun z => (target z : ℂ)) ∘ route from
    funext (fun z => congrArg Complex.ofReal (hLaw z)),centerAccepted_comp_equiv]
  exact factorizableNative_positive_bound J M (3^v) h mass coeff target (fun z => coeff*target z) prep auth
    (fun z => compiledTargetLaw_nonneg lam C (some (List.ofFn z))) (targetNativeCompiledReadout_sum lam C)
    (fun _ => rfl) hPrepPos hAuthPos hPrep hAuth

/-- Average the canonical physical target reader on the actual full target pad and order tapes after clean preparation. -/
theorem targetPhysicalRetainedReadout_centered_orderWeight {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : I → Transcript) (next : I → cvqcPrivate9_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate9_Count lam C ≤ P.steps.length)
    (G : I → cvqcPrivate9_Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : I → Fin (cvqcPrivate9_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (w : I → cvqcPrivate9_Orders lam C → Equiv.Perm (Positions v) → ℝ) (hw : ∀ i o π, 0 ≤ w i o π) (hW : ∀ i o π, w i o π ≤ 1)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (hLocal : ∀ i, (Fintype.card (cvqcPrivate9_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G i s) ≤ budget i)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (i : I) (k : Secrets) (sel : cvqcPrivate9_Orders lam C) := (w i k.2.1 k.1 : ℂ) • amplitudeDensity (G i sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let clean (i : I) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
      targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i) k.1 k.2.1 k.2.2 (density i k) z
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * clean i (route z)) +
       (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro Secrets secret density clean compiled route Y
  have hDensity (i : I) (k : Secrets) (s : cvqcPrivate9_Orders lam C) : (density i k s).PosSemidef :=
    (Matrix.posSemidef_vecMulVec_self_star _).smul (Complex.nonneg_iff.mpr ⟨hw i k.2.1 k.1,rfl⟩)
  have hPos (i : I) (z : Qubits C.outW.length) : 0 ≤ clean i z := by
    unfold clean
    apply Finset.sum_nonneg
    intro k _
    have hSecret : 0 ≤ secret := inv_nonneg.mpr (Nat.cast_nonneg _)
    exact mul_nonneg (Complex.nonneg_iff.mpr ⟨hSecret,rfl⟩)
      (targetPhysicalRetainedReadout_nonneg hOut split tracks P cap start (past i) (next i) k.1 k.2.1 k.2.2 (density i k) (hDensity i k) z)
  apply targetPositiveReadouts_withExceptions weight hWeight clean hPos J checks M h budget mass hMass hChecks hBudget
    prep early hPrepPos hEarlyPos hPrep hEarly
  intro i
  obtain ⟨q,hq,high,hHigh,hDone⟩ := targetPhysicalRetainedReadout_weightedOrderCleanMass hOut split tracks P cap start
    (past i) (next i) hLen (G i) (aux i) record (budget i) (hLocal i) (w i) (hw i) (hW i)
  refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hDone⟩
  simpa only [clean,density,secret,Complex.re_sum,Complex.re_ofReal_mul] using (hHigh z).2

theorem targetPhysicalRetainedReadout_centered {I : Type*} [Fintype I] {v lam : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (P : Prover) (cap start : ℕ) (past : I → Transcript) (next : I → cvqcPrivate9_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate9_Count lam C ≤ P.steps.length)
    (G : I → cvqcPrivate9_Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : I → Fin (cvqcPrivate9_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (w : I → Equiv.Perm (Positions v) → ℝ) (hw : ∀ i π, 0 ≤ w i π) (hW : ∀ i π, w i π ≤ 1)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (hLocal : ∀ i, (Fintype.card (cvqcPrivate9_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G i s) ≤ budget i)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (i : I) (k : Secrets) (sel : cvqcPrivate9_Orders lam C) := (w i k.1 : ℂ) • amplitudeDensity (G i sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let clean (i : I) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
      targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i) k.1 k.2.1 k.2.2 (density i k) z
    let compiled := compiledTargetCircuit lam C
    let route : Qubits compiled.outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    let Y (z : Qubits compiled.outW.length) := (∑ i, (weight i : ℂ) * clean i (route z)) +
       (prep (route z) : ℂ) + (early (route z) : ℂ)
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass :=
  targetPhysicalRetainedReadout_centered_orderWeight hOut split tracks P cap start past next hLen G aux record weight hWeight
    (fun i _ π => w i π) (fun i _ π => hw i π) (fun i _ π => hW i π) J checks M h budget mass
    hMass hChecks hBudget hLocal prep early hPrepPos hEarlyPos hPrep hEarly


end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestCentered


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
  Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript
open HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate10_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate10_Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev cvqcPrivate10_Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev cvqcPrivate10_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate10_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C

/-- A forest first-high charge reserves one factor per actual chronological CCZ node. -/
theorem TriorthogonalCCZ.NativeCCZRun.originalCCZForest_checkCap {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate10_V lam C) (cvqcPrivate10_D lam C) ambient) (hJobs : R.jobs = protocolPreparationJobs lam C)
    (hOut : 0 < C.outW.length) :
    R.nodes+1 ≤ protocolNativeCheckedBitCap lam C := by
  have hRounds : R.horizon = protocolCCZDistillationRounds lam C := by
    unfold NativeCCZRun.horizon NativeCCZRun.nodes protocolCCZDistillationRounds
    rw [hJobs,cczRootJobIndices_length,Nat.mul_assoc]
  have hNodes : R.nodes ≤ R.horizon :=
    Nat.le_mul_of_pos_right R.nodes (by decide : 0 < cczDistillationNodeRounds)
  have hThrough : R.horizon ≤ protocolThroughCCZRounds lam C := by
    rw [hRounds,protocolThroughCCZRounds]
    exact Nat.le_add_left _ _
  have hWidth : 0 < protocolFourReportSlots lam C := by unfold protocolFourReportSlots; positivity
  exact (Nat.add_le_add_right
    (hNodes.trans (hThrough.trans (Nat.le_mul_of_pos_right _ hWidth))) 1).trans
    (protocolNativeCheckedBitCap_coversPreparation lam C hOut)

/-- Sum the actual accepted early output over the first-high chronological cut and the visible histories. -/
theorem originalCCZChronologicalAcceptedHigh_le {A O : Type*} [Fintype A] [Fintype O]
    (steps distance : ℕ) (budget : (j : ℕ) → (Fin j → A) → ℝ)
    (high : (j : ℕ) → (Fin j → A) → O → ℝ)
    (hBudget : ∀ j (p : Fin j → A), (∑ a, budget (j+1) (Fin.snoc p a)) ≤ budget j p)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^distance*budget j p) :
    (∑ z, ∑ j ∈ Finset.range steps, ∑ p, high j p z) ≤
      (steps : ℝ)*(2/3 : ℝ)^distance*budget 0 Fin.elim0 := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
  exact originalCCZChronologicalHigh_le steps ((2/3 : ℝ)^distance) (by positivity)
    budget (fun j p => ∑ z, high j p z) hBudget hHigh

/-- Sum the original clean CCZ refinement weights at a fixed visible history before applying the common target effect. -/
theorem originalCCZSurvivingWeight_sumRead {A H Code D O : Type*} [Fintype H]
    [AddCommMonoid D] [Module ℂ D] [AddCommMonoid O] [Module ℂ O]
    (initial : Code → H → ℝ)
    (refineAt : (j : ℕ) → (Fin j → A) → A → Code → H → H → ℝ)
    (k : ℕ) (p : Fin k → A) (c : Code) (read : D →ₗ[ℂ] O) (ρ : D) :
    (∑ a, (originalCCZSurvivingWeight initial refineAt k p c a : ℂ) • read ρ) =
      read (((∑ a, originalCCZSurvivingWeight initial refineAt k p c a : ℝ) : ℂ) • ρ) := by
  rw [map_smul,Complex.ofReal_sum,Finset.sum_smul]

/-- Center the actual clean target continuation of the original CCZ forest. The visible operator and
the original target reader are shared across the surviving clear refinements. -/
theorem targetPhysicalRetainedReadout_centered_of_originalForest {I H : Type*} [Fintype I] [Fintype H]
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start : ℕ)
    (past : I → Transcript) (next : I → cvqcPrivate10_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate10_Count lam C ≤ P.steps.length)
    (G : I → cvqcPrivate10_Orders lam C → Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : I → Fin (cvqcPrivate10_Last lam C) → UseAuxiliaryPads (Pad (Positions v))) (record : TargetStrictDecodedTape lam C)
    (weight : I → ℝ) (hWeight : ∀ i, 0 ≤ weight i)
    (W : I → cvqcPrivate10_Orders lam C → Equiv.Perm (Positions v) → H → ℝ) (hW : ∀ i o π a, 0 ≤ W i o π a)
    (hSurvive : ∀ i o π, ∑ a, W i o π a ≤ 1)
    (J checks M : ℕ) (h : ℝ) (budget : I → ℝ) (mass : ℝ)
    (hMass : 0 ≤ mass) (hChecks : checks+1 ≤ M) (hBudget : ∑ i, weight i * budget i ≤ mass)
    (hLocal : ∀ i, (Fintype.card (cvqcPrivate10_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G i s) ≤ budget i)
    (prep early : Qubits C.outW.length → ℝ) (hPrepPos : ∀ z, 0 ≤ prep z) (hEarlyPos : ∀ z, 0 ≤ early z)
    (hPrep : ∑ z, prep z ≤ (2*J*Real.exp (-h/16))*mass)
    (hEarly : ∑ z, early z ≤ (checks : ℝ)*(2/3 : ℝ)^(3^v)*mass)
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (i : I) (k : Secrets) (sel : cvqcPrivate10_Orders lam C) := amplitudeDensity (G i sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (i : I) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i)
        k.1 k.2.1 k.2.2 (density i k) z
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z = (∑ i, (weight i : ℂ) * ∑ k : Secrets, (secret : ℂ) *
      ∑ a, (W i k.2.1 k.1 a : ℂ) * retained i k (route z)) + (prep (route z) : ℂ) + (early (route z) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError J M (3^v) h*mass := by
  intro Secrets secret density retained route hY
  let w (i : I) (o : cvqcPrivate10_Orders lam C) (π : Equiv.Perm (Positions v)) := ∑ a, W i o π a
  have hw (i : I) (o : cvqcPrivate10_Orders lam C) (π : Equiv.Perm (Positions v)) : 0 ≤ w i o π :=
    Finset.sum_nonneg fun a _ => hW i o π a
  have hCentered := targetPhysicalRetainedReadout_centered_orderWeight hOut split tracks P cap start past next hLen G aux record
    weight hWeight w hw hSurvive J checks M h budget mass hMass hChecks hBudget hLocal
    prep early hPrepPos hEarlyPos hPrep hEarly
  let clean (i : I) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
    targetPhysicalRetainedReadout hOut split tracks P cap start (past i) (next i)
      k.1 k.2.1 k.2.2 ((w i k.2.1 k.1 : ℂ) • density i k) z
  have he (i : I) (z : Qubits C.outW.length) : clean i z =
      ∑ k : Secrets, (secret : ℂ) * ∑ a, (W i k.2.1 k.1 a : ℂ) * retained i k z := by
    refine Finset.sum_congr rfl fun k _ => congrArg ((secret : ℂ) * ·) ?_
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,w,Complex.ofReal_sum,Finset.sum_mul,retained]
  have hOutput : Y = fun z => (∑ i, (weight i : ℂ) * clean i (route z)) +
      (prep (route z) : ℂ) + (early (route z) : ℂ) := by
    funext z
    simp only [he]
    exact hY z
  rw [hOutput]
  exact hCentered

/-- The original first-high CCZ output and all final clean refinements use one incoming normalized reference budget. -/
theorem targetPhysicalRetainedReadout_centered_of_chronologicalForest {A H : Type*} [Fintype A] [Fintype H]
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : (Fin steps → A) → Transcript) (next : (Fin steps → A) → cvqcPrivate10_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate10_Count lam C ≤ P.steps.length)
    (G : (Fin steps → A) → cvqcPrivate10_Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : (Fin steps → A) → Fin (cvqcPrivate10_Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (initial : (cvqcPrivate10_Orders lam C × Equiv.Perm (Positions v)) → H → ℝ)
    (refineAt : (j : ℕ) → (Fin j → A) → A → (cvqcPrivate10_Orders lam C × Equiv.Perm (Positions v)) → H → H → ℝ)
    (hInitial : ∀ k, (∀ a, 0 ≤ initial k a) ∧ ∑ a, initial k a ≤ 1)
    (hStep : ∀ j p a k b, (∀ t, 0 ≤ refineAt j p a k b t) ∧ ∑ t, refineAt j p a k b t ≤ 1)
    (budget : (j : ℕ) → (Fin j → A) → ℝ)
    (high : (j : ℕ) → (Fin j → A) → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : Fin j → A), (∑ a, budget (j+1) (Fin.snoc p a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (cvqcPrivate10_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 Fin.elim0)
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : Fin steps → A) (k : Secrets) (sel : cvqcPrivate10_Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : Fin steps → A) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let W (p : Fin steps → A) (o : cvqcPrivate10_Orders lam C) (π : Equiv.Perm (Positions v)) :=
      originalCCZSurvivingWeight initial refineAt steps p (o,π)
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 Fin.elim0) := by
  intro Secrets secret density retained W route hY
  let early (z : Qubits C.outW.length) := ∑ j ∈ Finset.range steps, ∑ p, high j p z
  have hEarlyPos (z : Qubits C.outW.length) : 0 ≤ early z :=
    Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun p _ => hHighPos j (Finset.mem_range.mp hj) p z
  have hEarly := originalCCZChronologicalAcceptedHigh_le steps (3^v) budget high hBudget hHigh
  have hW (p : Fin steps → A) (o : cvqcPrivate10_Orders lam C) (π : Equiv.Perm (Positions v)) :=
    originalCCZSurvivingWeight_subprobability initial refineAt hInitial hStep steps p (o,π)
  have hTerminal : (∑ p, (1 : ℝ)*budget steps p) ≤ budget 0 Fin.elim0 := by
    simpa only [one_mul] using joint_outer_history_budget budget hBudget steps
  have hPrep : (∑ _ : Qubits C.outW.length, (0 : ℝ)) ≤
      (2*(0 : ℝ)*Real.exp (-h/16))*budget 0 Fin.elim0 := by simp
  refine targetPhysicalRetainedReadout_centered_of_originalForest hOut split tracks P cap start past next hLen G aux record
    (fun _ => 1) (fun _ => zero_le_one) W (fun p o π => (hW p o π).1) (fun p o π => (hW p o π).2)
    0 steps M h (budget steps) (budget 0 Fin.elim0) hMass hChecks hTerminal hLocal (fun _ => 0) early
    (fun _ => le_rfl) hEarlyPos (by simpa only [Nat.cast_zero] using hPrep) hEarly Y ?_
  intro z
  simpa only [Complex.ofReal_one,one_mul,Complex.ofReal_zero,add_zero] using hY z

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalDependentForestCentered


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 12000
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode
  Distillation TriorthogonalCCZ CCZInjection NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

noncomputable section

private abbrev cvqcPrivate11_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate11_Count (lam : ℕ) (C : TargetCircuit) := (targetReadRounds lam C).length
private abbrev cvqcPrivate11_Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool
private abbrev cvqcPrivate11_Visible (A : ℕ → Type) := OriginalCCZVisiblePrefix A

section
variable {A : ℕ → Type} [∀ k, Fintype (A k)]

/-- Each dependent chronological reply clock draws from the budget of
its exact preceding ciphertext prefix. -/
theorem originalCCZDependent_budget_le
    (budget : (j : ℕ) → cvqcPrivate11_Visible A j → ℝ)
    (hBudget : ∀ j (p : cvqcPrivate11_Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p) (k : ℕ) :
    (∑ p : cvqcPrivate11_Visible A k, budget k p) ≤ budget 0 () := by
  induction k with
  | zero => rw [Fintype.sum_unique]
  | succ k ih =>
    have hProd : (∑ p : cvqcPrivate11_Visible A (k+1), budget (k+1) p) =
        ∑ p : cvqcPrivate11_Visible A k, ∑ a : A k, budget (k+1) (p,a) :=
      Fintype.sum_prod_type (fun p : cvqcPrivate11_Visible A k × A k => budget (k+1) p)
    rw [hProd]
    exact (Finset.sum_le_sum fun p _ => hBudget k p).trans ih

/-- Add the accepted first-high masses on the exact dependent visible
reply chronology, with one charge at each original node. -/
theorem originalCCZDependentAcceptedHigh_le {O : Type*} [Fintype O]
    (steps distance : ℕ) (budget : (j : ℕ) → cvqcPrivate11_Visible A j → ℝ)
    (high : (j : ℕ) → cvqcPrivate11_Visible A j → O → ℝ)
    (hBudget : ∀ j (p : cvqcPrivate11_Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^distance*budget j p) :
    (∑ z, ∑ j ∈ Finset.range steps, ∑ p, high j p z) ≤
      (steps : ℝ)*(2/3 : ℝ)^distance*budget 0 () := by
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset O))]
  calc
    _ ≤ ∑ _ ∈ Finset.range steps, (2/3 : ℝ)^distance * budget 0 () := by
      refine Finset.sum_le_sum fun j hj => ?_
      calc
        _ ≤ ∑ p, (2/3 : ℝ)^distance * budget j p :=
          Finset.sum_le_sum fun p _ => hHigh j (Finset.mem_range.mp hj) p
        _ ≤ _ := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (originalCCZDependent_budget_le budget hBudget j) (by positivity)
    _ = _ := by simp [nsmul_eq_mul,mul_assoc]

/-- Center the original forest output on its exact reply clocks and
the conditional probabilities of its actual clear refinements. -/
theorem targetPhysicalRetainedReadout_centered_of_dependentWeights
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : cvqcPrivate11_Visible A steps → Transcript) (next : cvqcPrivate11_Visible A steps → cvqcPrivate11_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate11_Count lam C ≤ P.steps.length)
    (G : cvqcPrivate11_Visible A steps → cvqcPrivate11_Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : cvqcPrivate11_Visible A steps → Fin (cvqcPrivate11_Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (H : cvqcPrivate11_Orders lam C → Equiv.Perm (Positions v) → cvqcPrivate11_Visible A steps → Type*)
    [∀ o π p, Fintype (H o π p)]
    (W : (p : cvqcPrivate11_Visible A steps) → (o : cvqcPrivate11_Orders lam C) → (π : Equiv.Perm (Positions v)) → H o π p → ℝ)
    (hW : ∀ p o π, (∀ a, 0 ≤ W p o π a) ∧ ∑ a, W p o π a ≤ 1)
    (budget : (j : ℕ) → cvqcPrivate11_Visible A j → ℝ)
    (high : (j : ℕ) → cvqcPrivate11_Visible A j → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : cvqcPrivate11_Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (cvqcPrivate11_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 ())
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : cvqcPrivate11_Visible A steps) (k : Secrets) (sel : cvqcPrivate11_Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : cvqcPrivate11_Visible A steps) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 ()) := by
  intro Secrets secret density retained route hY
  let early (z : Qubits C.outW.length) := ∑ j ∈ Finset.range steps, ∑ p, high j p z
  let w (p : cvqcPrivate11_Visible A steps) (o : cvqcPrivate11_Orders lam C) (π : Equiv.Perm (Positions v)) := ∑ a, W p o π a
  have hw (p : cvqcPrivate11_Visible A steps) (o : cvqcPrivate11_Orders lam C) (π : Equiv.Perm (Positions v)) : 0 ≤ w p o π :=
    Finset.sum_nonneg fun a _ => (hW p o π).1 a
  have hEarlyPos (z : Qubits C.outW.length) : 0 ≤ early z :=
    Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun p _ => hHighPos j (Finset.mem_range.mp hj) p z
  have hEarly := originalCCZDependentAcceptedHigh_le steps (3^v) budget high hBudget hHigh
  have hTerminal : (∑ p : cvqcPrivate11_Visible A steps, (1 : ℝ)*budget steps p) ≤ budget 0 () := by
    simpa only [one_mul] using originalCCZDependent_budget_le budget hBudget steps
  have hPrep : (∑ _ : Qubits C.outW.length, (0 : ℝ)) ≤
      (2*(0 : ℝ)*Real.exp (-h/16))*budget 0 () := by simp
  have hCentered := targetPhysicalRetainedReadout_centered_orderWeight hOut split tracks P cap start past next hLen G aux record
    (fun _ => 1) (fun _ => zero_le_one) w hw (fun p o π => (hW p o π).2)
    0 steps M h (budget steps) (budget 0 ()) hMass hChecks hTerminal hLocal (fun _ => 0) early
    (fun _ => le_rfl) hEarlyPos (by simpa only [Nat.cast_zero] using hPrep) hEarly
  let clean (p : cvqcPrivate11_Visible A steps) (z : Qubits C.outW.length) := ∑ k : Secrets, (secret : ℂ) *
    targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
      k.1 k.2.1 k.2.2 ((w p k.2.1 k.1 : ℂ) • density p k) z
  have he (p : cvqcPrivate11_Visible A steps) (z : Qubits C.outW.length) : clean p z =
      ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k z := by
    refine Finset.sum_congr rfl fun k _ => congrArg ((secret : ℂ) * ·) ?_
    rw [map_smul]
    simp only [Pi.smul_apply,smul_eq_mul,w,Complex.ofReal_sum,Finset.sum_mul,retained]
  have hOutput : Y = fun z => (∑ p, (1 : ℂ)*clean p (route z)) +
      ((0 : ℝ) : ℂ) + (early (route z) : ℂ) := by
    funext z
    simp only [one_mul,Complex.ofReal_zero,add_zero,he]
    exact hY z
  rw [hOutput]
  exact hCentered


/-- Compose one common hidden refinement alphabet through each original
chronological physical reply path before using the strict target test. -/
theorem targetPhysicalRetainedReadout_centered_of_dependentForest
    {H : (k : ℕ) → cvqcPrivate11_Visible A k → Type*} [∀ k p, Fintype (H k p)]
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : cvqcPrivate11_Visible A steps → Transcript) (next : cvqcPrivate11_Visible A steps → cvqcPrivate11_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate11_Count lam C ≤ P.steps.length)
    (G : cvqcPrivate11_Visible A steps → cvqcPrivate11_Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : cvqcPrivate11_Visible A steps → Fin (cvqcPrivate11_Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (initial : (cvqcPrivate11_Orders lam C × Equiv.Perm (Positions v)) → H 0 () → ℝ)
    (refineAt : (j : ℕ) → (p : cvqcPrivate11_Visible A j) → (a : A j) → (cvqcPrivate11_Orders lam C × Equiv.Perm (Positions v)) →
      H j p → H (j+1) (p,a) → ℝ)
    (hInitial : ∀ k, (∀ a, 0 ≤ initial k a) ∧ ∑ a, initial k a ≤ 1)
    (hStep : ∀ j p a k b, (∀ t, 0 ≤ refineAt j p a k b t) ∧ ∑ t, refineAt j p a k b t ≤ 1)
    (budget : (j : ℕ) → cvqcPrivate11_Visible A j → ℝ)
    (high : (j : ℕ) → cvqcPrivate11_Visible A j → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : cvqcPrivate11_Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (cvqcPrivate11_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 ())
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : cvqcPrivate11_Visible A steps) (k : Secrets) (sel : cvqcPrivate11_Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : cvqcPrivate11_Visible A steps) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let W (p : cvqcPrivate11_Visible A steps) (o : cvqcPrivate11_Orders lam C) (π : Equiv.Perm (Positions v)) :=
      originalCCZDependentWeight initial refineAt steps p (o,π)
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 ()) := by
  intro Secrets secret density retained W route hY
  apply targetPhysicalRetainedReadout_centered_of_dependentWeights hOut split tracks P cap start steps past next hLen G aux record
    (fun _ _ p => H steps p) W _ budget high hHighPos hHigh hBudget hLocal M h hChecks hMass Y _
  · intro p o π
    exact originalCCZDependentWeight_subprobability initial refineAt (fun k => (hInitial k).1) (fun k => (hInitial k).2)
      (fun j p a k b => (hStep j p a k b).1) (fun j p a k b => (hStep j p a k b).2) steps p (o,π)
  · exact hY


/-- The original clear refinement cells may depend on the private code
and physical target order as well as on the visible reply prefix. -/
theorem targetPhysicalRetainedReadout_centered_of_codeDependentForest
    {v lam : ℕ} {C : TargetCircuit} (hOut : C.outW.Nodup) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (P : Prover) (cap start steps : ℕ)
    (past : cvqcPrivate11_Visible A steps → Transcript) (next : cvqcPrivate11_Visible A steps → cvqcPrivate11_Orders lam C → Transcript → Str)
    (hLen : start+cvqcPrivate11_Count lam C ≤ P.steps.length)
    (G : cvqcPrivate11_Visible A steps → cvqcPrivate11_Orders lam C →
      Matrix (Qubits P.n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (aux : cvqcPrivate11_Visible A steps → Fin (cvqcPrivate11_Last lam C) → UseAuxiliaryPads (Pad (Positions v)))
    (record : TargetStrictDecodedTape lam C)
    (H : cvqcPrivate11_Orders lam C → Equiv.Perm (Positions v) → (k : ℕ) → cvqcPrivate11_Visible A k → Type*)
    [∀ o π k p, Fintype (H o π k p)]
    (initial : (o : cvqcPrivate11_Orders lam C) → (π : Equiv.Perm (Positions v)) → H o π 0 () → ℝ)
    (refineAt : (o : cvqcPrivate11_Orders lam C) → (π : Equiv.Perm (Positions v)) →
      (j : ℕ) → (p : cvqcPrivate11_Visible A j) → (a : A j) → H o π j p → H o π (j+1) (p,a) → ℝ)
    (hInitial : ∀ o π, (∀ a, 0 ≤ initial o π a) ∧ ∑ a, initial o π a ≤ 1)
    (hStep : ∀ o π j p a b, (∀ t, 0 ≤ refineAt o π j p a b t) ∧ ∑ t, refineAt o π j p a b t ≤ 1)
    (budget : (j : ℕ) → cvqcPrivate11_Visible A j → ℝ)
    (high : (j : ℕ) → cvqcPrivate11_Visible A j → Qubits C.outW.length → ℝ)
    (hHighPos : ∀ j < steps, ∀ p z, 0 ≤ high j p z)
    (hHigh : ∀ j < steps, ∀ p, (∑ z, high j p z) ≤ (2/3 : ℝ)^(3^v)*budget j p)
    (hBudget : ∀ j (p : cvqcPrivate11_Visible A j), (∑ a, budget (j+1) (p,a)) ≤ budget j p)
    (hLocal : ∀ p, (Fintype.card (cvqcPrivate11_Orders lam C) : ℝ)⁻¹ * ∑ s,
      refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G p s) ≤ budget steps p)
    (M : ℕ) (h : ℝ) (hChecks : steps+1 ≤ M) (hMass : 0 ≤ budget 0 ())
    (Y : Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :
    let Secrets := TargetPhysicalSecrets v lam C
    let secret : ℝ := (Fintype.card Secrets : ℝ)⁻¹
    let density (p : cvqcPrivate11_Visible A steps) (k : Secrets) (sel : cvqcPrivate11_Orders lam C) := amplitudeDensity (G p sel *ᵥ
      k.2.2.initialCipherColumn hOut k.1 split tracks (record.padRefinement k.2.1) 1 (fun _ : Unit => 1))
    let retained (p : cvqcPrivate11_Visible A steps) (k : Secrets) (z : Qubits C.outW.length) :=
      targetPhysicalRetainedReadout hOut split tracks P cap start (past p) (next p)
        k.1 k.2.1 k.2.2 (density p k) z
    let W (p : cvqcPrivate11_Visible A steps) (o : cvqcPrivate11_Orders lam C) (π : Equiv.Perm (Positions v)) :=
      originalCCZDependentWeight (fun _ : Unit => initial o π) (fun j q a _ => refineAt o π j q a) steps p ()
    let route : Qubits (compiledTargetCircuit lam C).outW.length ≃ Qubits C.outW.length :=
      (Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))).symm
    (∀ z, Y z =
      (∑ p, ∑ k : Secrets, (secret : ℂ) * ∑ a, (W p k.2.1 k.1 a : ℂ) * retained p k (route z)) +
        ((∑ j ∈ Finset.range steps, ∑ p, high j p (route z) : ℝ) : ℂ)) →
    acceptedL1 (centerAccepted (fun z => ((compiledTargetCircuit lam C).outputDist z : ℂ)) Y) ≤
      2*nativeFactorizableError 0 M (3^v) h*(budget 0 ()) := by
  intro Secrets secret density retained W route hY
  apply targetPhysicalRetainedReadout_centered_of_dependentWeights hOut split tracks P cap start steps past next hLen G aux record
    (fun o π p => H o π steps p) W _ budget high hHighPos hHigh hBudget hLocal M h hChecks hMass Y _
  · intro p o π
    exact originalCCZDependentWeight_subprobability (fun _ : Unit => initial o π) (fun j q a _ => refineAt o π j q a)
      (fun _ => (hInitial o π).1) (fun _ => (hInitial o π).2)
      (fun j q a _ b => (hStep o π j q a b).1) (fun j q a _ b => (hStep o π j q a b).2) steps p ()
  · exact hY

end

end
end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetOriginalForestPadTransport


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 12700
set_option cleanup.letToHave false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ CCZInjection
open HNTest.NativeMeasurement.FourRosterReplay
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate12_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate12_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate12_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate12_RootIndex (jobs : List PreparationTreeKind) := Fin (cczRootJobIndices jobs).length
private abbrev cvqcPrivate12_Graph (lam : ℕ) (C : TargetCircuit) :=
  OriginalRosterCCZRows (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) (cvqcPrivate12_Jobs lam C) → ZMod 2 × ZMod 2
private abbrev cvqcPrivate12_Internal (lam : ℕ) (C : TargetCircuit) :=
  TargetOriginalFourInternalPackets (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) lam C → Report (cvqcPrivate12_V lam C) × Report (cvqcPrivate12_V lam C)

variable {ambient lam : ℕ} {C : TargetCircuit}
    (R T : NativeCCZRun (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) ambient)
    (hR : R.jobs = cvqcPrivate12_Jobs lam C) (hT : T.jobs = cvqcPrivate12_Jobs lam C)

private def cvqcPrivate12_rootIndex (Q : NativeCCZRun (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) ambient) (hQ : Q.jobs = cvqcPrivate12_Jobs lam C) :
    cvqcPrivate12_RootIndex (cvqcPrivate12_Jobs lam C) ≃ cvqcPrivate12_RootIndex Q.jobs :=
  finCongr (congrArg (fun jobs => (cczRootJobIndices jobs).length) hQ.symm)

private def cvqcPrivate12_ledgerIndex (Q : NativeCCZRun (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) ambient) (hQ : Q.jobs = cvqcPrivate12_Jobs lam C) :
    TargetCCZIndex lam C ≃ cvqcPrivate12_RootIndex Q.jobs :=
  (targetCCZRootIndexEquiv lam C).trans (cvqcPrivate12_rootIndex Q hQ)

private theorem cvqcPrivate12_targetOriginalInternalCCZPacketIndex_sameJobs (i : TargetCCZIndex lam C)
    (node : CCZTreeNode (cvqcPrivate12_D lam C)) (p : CCZNodeAuxPacket) :
    targetOriginalInternalCCZPacketIndex R hR i node p = targetOriginalInternalCCZPacketIndex T hT i node p := by
  let r := targetOriginalInternalCCZOtherPacket R hR i node p
  let t := targetOriginalInternalCCZOtherPacket T hT i node p
  have hJob : targetOriginalInternalCCZJob R hR i node p = targetOriginalInternalCCZJob T hT i node p :=
    Fin.ext ((targetOriginalInternalCCZJob_val R hR i node p).trans (targetOriginalInternalCCZJob_val T hT i node p).symm)
  have hOrigin : originalRosterJobIndex (cvqcPrivate12_Jobs lam C) r.1.val = originalRosterJobIndex (cvqcPrivate12_Jobs lam C) t.1.val :=
    (targetOriginalInternalCCZOtherPacket_job R hR i node p).trans
      (hJob.trans (targetOriginalInternalCCZOtherPacket_job T hT i node p).symm)
  have hIndex : r.1 = t.1 :=
    Subtype.ext ((originalRosterJobEquiv (cvqcPrivate12_Jobs lam C)).injective (Subtype.ext hOrigin))
  have hRow : r.2.val = t.2.val :=
    (targetOriginalInternalCCZOtherPacket_row R hR i node p).trans (targetOriginalInternalCCZOtherPacket_row T hT i node p).symm
  have hWidth := congrArg (fun a : TargetOriginalFourOtherJob (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) lam C =>
    (cvqcPrivate12_Jobs lam C)[originalRosterJobIndex (cvqcPrivate12_Jobs lam C) a.val].logicalWires) hIndex
  exact Subtype.ext (Sigma.ext hIndex ((Fin.heq_ext_iff hWidth).mpr hRow))

private theorem cvqcPrivate12_ledgerKey_eq_atIndex (Q : NativeCCZRun (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) ambient) (hQ : Q.jobs = cvqcPrivate12_Jobs lam C)
    (keys : cvqcPrivate12_Internal lam C) (i : TargetCCZIndex lam C) (node : CCZTreeNode (cvqcPrivate12_D lam C)) (p : CCZNodeAuxPacket) :
    targetOriginalCCZLedgerPadEquiv Q hQ keys (cvqcPrivate12_ledgerIndex Q hQ i) node p =
      targetOriginalInternalCCZPadEquiv Q hQ keys i node p := by
  change targetOriginalInternalCCZPadEquiv Q hQ keys ((cvqcPrivate12_ledgerIndex Q hQ).symm (cvqcPrivate12_ledgerIndex Q hQ i)) node p = _
  rw [Equiv.symm_apply_apply]

/-- Any two actual original controllers with the same compiled job
list place the same retained graph and Four key words at the same named
physical forest packets. The statement includes all unopened target pads. -/
theorem targetOriginalForestPhysicalPadEquiv_of_jobs
    (graph : cvqcPrivate12_Graph lam C) (root : TargetOriginalFourRootPads (cvqcPrivate12_V lam C) lam C)
    (slot : R.OriginalCCZForestSlot lam C) :
    let K := targetOriginalForestPhysicalPadEquiv R (targetOriginalForestPadBanks R hR (graph,root))
    let L := targetOriginalForestPhysicalPadEquiv T (targetOriginalForestPadBanks T hT (graph,root))
    L (R.originalCCZForestSlotTransport T (hR.trans hT.symm) slot) = K slot := by
  intro K L
  let j := R.originalCCZRootIndexEquiv T (hR.trans hT.symm)
  let B := targetOriginalFourPadBanksEquiv (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) lam C root
  rcases slot with ⟨a,l|n⟩|s
  · obtain ⟨i,rfl⟩ := (cvqcPrivate12_rootIndex R hR).surjective a
    have ht : j (cvqcPrivate12_rootIndex R hR i) = cvqcPrivate12_rootIndex T hT i := Fin.ext rfl
    change (T.originalGraphCCZLeafKeyEquiv hT) graph (j (cvqcPrivate12_rootIndex R hR i)) l.1 l.2 =
      (R.originalGraphCCZLeafKeyEquiv hR) graph (cvqcPrivate12_rootIndex R hR i) l.1 l.2
    rw [ht]
    have hAt (Q : NativeCCZRun (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) ambient) (hQ : Q.jobs = cvqcPrivate12_Jobs lam C) :
        (Q.originalGraphCCZLeafKeyEquiv hQ) graph (cvqcPrivate12_rootIndex Q hQ i) l.1 l.2 =
          (originalCCZRosterGraphLeafKeys (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) (cvqcPrivate12_Jobs lam C)) graph i l.1 l.2 := by
      change (originalCCZRosterGraphLeafKeys (cvqcPrivate12_V lam C) (cvqcPrivate12_D lam C) (cvqcPrivate12_Jobs lam C)) graph
        ((cvqcPrivate12_rootIndex Q hQ).symm (cvqcPrivate12_rootIndex Q hQ i)) l.1 l.2 = _
      rw [Equiv.symm_apply_apply]
    exact (hAt T hT).trans (hAt R hR).symm
  · obtain ⟨i,rfl⟩ := (cvqcPrivate12_ledgerIndex R hR).surjective a
    have ht : j (cvqcPrivate12_ledgerIndex R hR i) = cvqcPrivate12_ledgerIndex T hT i := Fin.ext rfl
    change targetOriginalCCZLedgerPadEquiv T hT B.2 (j (cvqcPrivate12_ledgerIndex R hR i)) n.1 n.2 =
      targetOriginalCCZLedgerPadEquiv R hR B.2 (cvqcPrivate12_ledgerIndex R hR i) n.1 n.2
    rw [ht,cvqcPrivate12_ledgerKey_eq_atIndex,cvqcPrivate12_ledgerKey_eq_atIndex,targetOriginalInternalCCZPadEquiv_apply,targetOriginalInternalCCZPadEquiv_apply,
      cvqcPrivate12_targetOriginalInternalCCZPacketIndex_sameJobs R T hR hT]
  · rfl

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalForestCenteredRead


set_option autoImplicit false
set_option maxHeartbeats 360000
set_option cleanup.letToHave false

namespace QSampVerif

open TriorthogonalCCZ
open scoped Classical

noncomputable section

/-- The original stopped CCZ mass and the exact terminal target law
are charged against the single incoming visible physical reference.
The terminal contribution may already have been averaged over a hidden
order history and the remaining original target keys. -/
theorem originalCCZForestAccepted_centered {A : ℕ → Type} [∀ k, Fintype (A k)] {O : Type*} [Fintype O]
    (steps distance M : ℕ) (h : ℝ) (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (budget : (k : ℕ) → OriginalCCZVisiblePrefix A k → ℝ)
    (stopped : (k : ℕ) → OriginalCCZVisiblePrefix A k → O → ℝ)
    (terminal : OriginalCCZVisiblePrefix A steps → O → ℝ)
    (hStep : ∀ k (p : OriginalCCZVisiblePrefix A k), (∑ a, budget (k+1) (p,a)) ≤ budget k p)
    (hHighPos : ∀ k < steps, ∀ p o, 0 ≤ stopped k p o)
    (hHigh : ∀ k < steps, ∀ p, (∑ o, stopped k p o) ≤ (2/3 : ℝ)^distance * budget k p)
    (hTerminal : ∀ p, ∃ q : ℝ, 0 ≤ q ∧ ∃ high : O → ℝ,
      (∀ o, 0 ≤ high o ∧ terminal p o = q * target o + high o) ∧
      (∑ o, high o) ≤ (2/3 : ℝ)^distance * budget steps p)
    (hChecks : steps+1 ≤ M) (hBudget : 0 ≤ budget 0 ()) (Y : O → ℂ)
    (hRead : ∀ o, Y o = ((∑ k ∈ Finset.range steps, ∑ p, stopped k p o) + (∑ p, terminal p o) : ℝ)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤
      2 * nativeFactorizableError 0 M distance h * budget 0 () := by
  choose q hq residual hLaw hResidual using hTerminal
  let first (o : O) := ∑ k ∈ Finset.range steps, ∑ p, stopped k p o
  let final (o : O) := ∑ p, residual p o
  let mass := ∑ p, q p
  have hFirst (o : O) : 0 ≤ first o := Finset.sum_nonneg fun k hk =>
    Finset.sum_nonneg fun p _ => hHighPos k (Finset.mem_range.mp hk) p o
  have hFinal (o : O) : 0 ≤ final o := Finset.sum_nonneg fun p _ => (hLaw p o).1
  have hFirstSum := originalCCZDependentAcceptedHigh_le steps distance budget stopped hStep hHigh
  have hFinalSum : (∑ o, final o) ≤ (2/3 : ℝ)^distance * budget 0 () := by
    unfold final
    rw [Finset.sum_comm]
    calc
      _ ≤ ∑ p, (2/3 : ℝ)^distance * budget steps p := Finset.sum_le_sum fun p _ => hResidual p
      _ = (2/3 : ℝ)^distance * ∑ p, budget steps p := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (originalCCZDependent_budget_le budget hStep steps) (by positivity)
  have hTotal (o : O) : Y o = ((mass * target o + (first o + final o) : ℝ) : ℂ) := by
    rw [hRead]
    apply congrArg Complex.ofReal
    change first o + (∑ p, terminal p o) = _
    simp only [(hLaw _ o).2,Finset.sum_add_distrib,← Finset.sum_mul,mass,final]
    ring
  rw [funext hTotal]
  refine (centeredAccepted_le_bad_mass target (fun o => first o + final o) mass hTarget hNorm
    (fun o => add_nonneg (hFirst o) (hFinal o))).trans ?_
  simp only [Finset.sum_add_distrib]
  calc
    _ ≤ 2 * ((steps : ℝ) * (2/3 : ℝ)^distance * budget 0 () + (2/3 : ℝ)^distance * budget 0 ()) := by
      gcongr
    _ = 2 * ((steps : ℝ)+1) * (2/3 : ℝ)^distance * budget 0 () := by ring
    _ ≤ _ := by
      simp only [nativeFactorizableError,Nat.cast_zero,mul_zero,zero_mul,zero_add]
      have hs : (steps : ℝ)+1 ≤ M := by exact_mod_cast hChecks
      calc
        _ ≤ 2*(M : ℝ)*(2/3 : ℝ)^distance * budget 0 () := by gcongr
        _ = _ := by ring

end

end QSampVerif

end


