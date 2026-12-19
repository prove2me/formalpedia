-- Prove2me | Definitions.hex_05.hex_a4.Def_CVQC_Protocol_72fbdd92c0
-- name    : CVQC_Protocol_72fbdd92c0
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:29:31.853825+00:00
-- url     : https://prove2.me/theorems/05a407fb-0346-587f-9da7-59738f0fbfd0
-- title:
--   Literal Target Readout
-- statement:
--   - **Literal Target Readout.** Once the original private target inputs have been recovered from the accepted Section 10 transcript, the literal verifier and the selected physical target readout give the same histogram on every signed matrix.
--   - **Original Four CCZ Start Reference.** The original live wire placement fills the post-Four chart when its exact packet bank has the same dimension.
--   - **Preparation Tail Sections.** The post-source tape contains the independent graph pad and sweep mask words, followed by the actual permutation and private run tapes.
--   - **Selected Terminal Effect.** A complete comparison of original accepting suffixes gives the same guarded linear readout on every signed prepared state.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolNativeLiteralTargetReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeLiteralTargetReadout.lean), [Lem_QSampVerif_ProtocolOriginalFourCCZStartReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalFourCCZStartReference.lean), [Lem_QSampVerif_ProtocolNativePreparationTailSections](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativePreparationTailSections.lean), [Lem_QSampVerif_ProtocolSelectedTerminalEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolSelectedTerminalEffect.lean), [Lem_QSampVerif_ProtocolNativeLiteralTargetMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeLiteralTargetMass.lean), [Lem_QSampVerif_ProtocolNativeLiteralTargetCleanRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeLiteralTargetCleanRows.lean), [Lem_QSampVerif_ProtocolOriginalForestTargetOrderTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalForestTargetOrderTape.lean), [Lem_QSampVerif_ProtocolOriginalGraphFaultGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalGraphFaultGeometry.lean), [Lem_QSampVerif_ProtocolHonestStrictCCZ](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolHonestStrictCCZ.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeLiteralTargetReadout.lean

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

import Definitions.hex_cb.hex_20.Def_CVQC_TargetCircuit_f2563ab7f8
import Definitions.hex_fd.hex_9e.Def_CVQC_TargetCircuit_4f37e8d6ba
import Definitions.hex_bd.hex_6e.Def_CVQC_TargetCircuit_01288f33c6
import Definitions.hex_5f.hex_62.Def_CVQC_Protocol_6b1b2e9dd7
import Definitions.hex_fb.hex_77.Def_CVQC_CCZ_5a6ec44e83
import Definitions.hex_34.hex_3a.Def_CVQC_GraphState_6142690a28
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_04.hex_26.Def_CVQC_Protocol_61dfe53b40
import Definitions.hex_e5.hex_7c.Def_CVQC_TargetCircuit_bc821ddf8b
import Definitions.hex_70.hex_91.Def_CVQC_TargetCircuit_ad354713d8
import Definitions.hex_11.hex_d2.Def_CVQC_TargetCircuit_dfeff27f3d
import Definitions.hex_55.hex_6a.Def_CVQC_TargetCircuit_2fc56cd748
import Definitions.hex_fc.hex_ec.Def_CVQC_CCZ_ce819a4c4d
import Definitions.hex_ce.hex_ab.Def_CVQC_GraphState_078557653b
import Definitions.hex_73.hex_61.Def_CVQC_Protocol_e5b9b94fd9
import Definitions.hex_b8.hex_e8.Def_CVQC_CCZ_e9c3939da9
import Definitions.hex_08.hex_f4.Def_CVQC_CCZ_d8cd2bf7af
import Definitions.hex_ff.hex_02.Def_CVQC_TargetCircuit_829aa77e30
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_04.hex_91.Def_CVQC_CCZ_4356b4ed06


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetReadout


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 15500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open CCZInjection NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

/-- Once the original private target inputs have been recovered from the
accepted Section 10 transcript, the literal verifier and the selected
physical target readout give the same histogram on every signed matrix. -/
theorem protocolNativeLiteralTargetReadout_guardedPaths
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str) (past : Transcript)
    (P : Prover) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take cap
    let output (tr : Transcript) := V.output (V.view x tape tr)
    let width := (compiledTargetCircuit lam C).outW.length
    let e := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
      (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
      let place := B.selectedPhysicalInput R hJobs hDepth state
      let pads := B.selectedPadInput R hJobs hDepth state initial
      let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
      let selected (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz order
      let callback (sel : (TargetCCZIndex lam C × Fin 3) → Bool) (tr : Transcript) :=
        (place.command split tracks sel gates reports (tr.length-start)).take cap
      let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → past.length = start → offset x = unary (offset x).length →
      (∀ tr, past <+: tr → let view := V.view x tape tr
        (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
        R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
        retained view = encOpt (some state.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) →
      (nativeAcceptedOutput P next (fun tr => nativeOutputWord width (output tr)) start count past ρ (e z)) =
        if hasWidth then ∑ d : TargetStrictGateTape lam C, ∑ a : Path P start count,
          let cb := callback (selected d)
          let b := (d.withOutput z).padRefinement order
          let mask := (targetOriginalNativeReadPadTapeEquiv hOut R.π split tracks b (pads.tape R.π split tracks b)).1
          let K := adaptivePathKraus P cb start count a past
          if (targetNativePauliPath_adaptive R.π cap b z P cb start a past).passes 0 count mask then
            (K * ρ * Kᴴ).trace
          else 0
        else 0 := by
  obtain ⟨roots,prepare,feedback,bounds,hStep,cStep,hFeedback,command,send,sendContext,hadamard,ccz,terminal,capacity,
    hHadamard,hHStep,hRoots,hPrepare,hCCZ,hCStep,hCommand,hSendContext,hSend,hWrap,hSendH,hSendZ,hBounds,hCapacity,
    hCallbacks,hAbsent⟩ := hRuntime
  intro x μ v depth ambient gates reports cap start count next output width e B R hJobs hDepth state initial
    place pads order selected callback hasWidth hPerm hRoster hPast hOffset hView
  let live := targetLiteralLive context retained seed hStep cStep V lam C tape
  let n := (compiledTargetWord lam C).length
  let complete (tr : Transcript) := targetCompletedLogicalGates lam C (tr.length-start)
  let fits (tr : Transcript) :=
    let view := V.view x tape tr
    let advance (tag : Bool) (payload table : Str) := targetVerifierOption ((if tag then cStep else hStep) (tup [payload,table]))
    let instructions := targetLiveCompiledInstructions lam C (complete tr) (tup [context view,retained view])
    ∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some (seed view)))).length ≤ capacity view
  have hFit (tr : Transcript) (hExt : past <+: tr) : fits tr := by
    obtain ⟨_,hState,hRetained,hBank,_⟩ := hView tr hExt
    have hCap := hCapacity lam C tape tr _ _ hBank
    have hClock : start ≤ tr.length := hPast.symm.trans_le hExt.length_le
    change fits tr
    dsimp only [fits]
    rw [hCap]
    exact (targetActualTypedReplay_layout hContext hSeed hHadamard hHStep hRoots hPrepare split tracks hCCZ hCStep
      V lam C tape tr ambient (beforeCCZ.rounds x) (offset x).length gates reports B R state hPerm hRoster.symm
      hJobs hDepth hState hRetained hBank hOffset (hBounds lam C) hClock).2.1
  have hDispatch (tr : Transcript) (hExt : past <+: tr) (r : Fin count) (hLen : start+r.val = tr.length)
      (table : Str) (hTable : live tr (targetCompletedLogicalGates lam C r.val) = some table) :
      V.next (V.view x tape tr) = TargetReadRound.dispatch hadamard ccz terminal (targetReadRounds lam C)[r]
        (tup [V.view x tape tr,table]) := by
    have he : complete tr = targetCompletedLogicalGates lam C r.val := by
      dsimp only [complete]
      rw [← hLen,Nat.add_sub_cancel_left]
    have h := (hCallbacks lam C tape tr (hView tr hExt).1 (hFit tr hExt)).1 r hLen
    change V.next (V.view x tape tr) = ((live tr (complete tr)).map fun s => _).getD [] at h
    rw [he,hTable,Option.map_some,Option.getD_some] at h
    exact h
  have hOutput (tr : Transcript) (hExt : past <+: tr) (hLen : tr.length = start+count) :
      TargetFinalOutputOnLiveTable (ambient := ambient) V lam C start tape tr R.π (live tr n) := by
    have hComplete : complete tr = n := by
      dsimp only [complete,n]
      apply targetCompletedLogicalGates_after
      rw [hLen,Nat.add_sub_cancel_left]
    constructor
    · intro hNone
      have hNone' : live tr (complete tr) = none := (congrArg (live tr) hComplete).trans hNone
      exact hAbsent lam C tape tr (hFit tr hExt) hNone'
    · intro rows wires keys hLive hSome hRows
      have hTerm : protocolTargetTerminalStart start lam C+(targetTerminalWires lam C).length ≤ tr.length := by
        rw [hLen,show count = (targetReadRounds lam C).length from rfl,targetReadRounds_length_eq]
        change start+targetReadGateStart lam C n+(targetTerminalWires lam C).length ≤ _
        rw [Nat.add_assoc]
      have hSome' : live tr (complete tr) = some (tup rows) := (congrArg (live tr) hComplete).trans hSome
      have h := (hCallbacks lam C tape tr (hView tr hExt).1 (hFit tr hExt)).2 R.roster R.π rows wires keys hLive hTerm
        hSome' (hView tr hExt).2.2.2.1 hRows
      refine h.trans ?_
      unfold targetTerminalDecodeFromTranscript
      congr 1
      apply congrArg List.ofFn
      funext i
      rw [List.getD_eq_getElem _ _ (by have := i.isLt; omega)]
  have hAt (tr : Transcript) (hExt : past <+: tr) := (hView tr hExt).2
  have slots := protocolTargetSlots_fit lam C
  have hGuards := targetActualNativePath_guards hContext hSendContext hSeed hRoots hPrepare split tracks
    hHadamard hHStep hCCZ hCStep hCommand hSend hSendH hSendZ hWrap V lam C hOut tape past ambient
    (beforeCCZ.rounds x) (offset x).length gates reports start P (0 : QState P.n) z B R hJobs hDepth state initial
    hPerm hRoster.symm hPast hAt hOffset (hBounds lam C) slots.1 slots.2 hDispatch hOutput
  exact protocolNativeTargetOutput_guardedPaths hOut R.π split tracks cap order pads P next output callback start past ρ z hGuards

/-- Each retained original preparation path supplies the public chart and
initial target keys for the same continuation used by the signed cuts. -/
theorem protocolNativeWeightedTargetCuts_initializedBank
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
    (P : Prover) (lam : ℕ) (C : TargetCircuit) (tape : Str) (start : ℕ) (history : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let frontCount := front.rounds x-start
    let resourceCount := prior.rounds x-front.rounds x
    history.length = start → start ≤ front.rounds x → prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    ∀ (a : Path P start frontCount) (c : Path P (front.rounds x) resourceCount),
      let first := adaptiveResourceHistory P next start frontCount a history
      let last := adaptiveResourceHistory P next (front.rounds x) resourceCount c first
      (prior.output (prior.view x tape last)).isSome = true →
      last.length = prior.rounds x ∧
      ∃ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
        (_hJobs : R.jobs = protocolPreparationJobs lam C) (_hDepth : 0 < depth) (state : NativeCCZKeyState v)
        (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
        B.perm = flatTrapPermutation R.π ∧ B.roster = R.roster ∧ offset x = unary (offset x).length ∧
        R.orders = protocolDistillationOrderTable lam C (offset x).length tape ∧
        (∀ tr, last <+: tr → let view := V.view x tape tr
          (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true ∧
          R.stateAt split tracks (beforeCCZ.rounds x) (V.msgBound x) tr = some state ∧
          retained view = encOpt (some state.verifierState.code) ∧
          bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
          seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial)) ∧
        let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
          (protocolRosterPlansFromTape lam C (offset x).length tape)
        B.MatchesFourData (protocolCoinPrecision μ) (physicalBase x).length
          (2*rspAttemptCount p.calibration p.modes.length p.defect+1)
          (protocolPrivatePermutation lam C (offset x).length tape)
          (protocolPreparationRunTapes lam C (offset x).length tape)
          (protocolCCZRecordedKeys S V lam C (offset x).length tape last p) := by
  intro x μ v depth ambient next frontCount resourceCount hHistory hStart hPrior a c first last hAccepted
  have hFrontTime : front.rounds x ≤ prior.rounds x := by rw [hPrior]; omega
  have hFirst : first.length = front.rounds x := by
    rw [adaptiveResourceHistory_length,hHistory]
    exact Nat.add_sub_of_le hStart
  have hLast : last.length = prior.rounds x := by
    rw [adaptiveResourceHistory_length,hFirst]
    exact Nat.add_sub_of_le hFrontTime
  obtain ⟨B,R,hJobs,hDepth,state,initial,_,_,hPerm,hRoster,hOff,_,_,hAt,_,_,_,_,hOrder,hData⟩ :=
    targetInitializedBank_fromAccepted_original hFront hAuth hLayout hRun hMsg hFrontMsg hContext hSeed
      lam C tape last hPrior hLast hAccepted
  exact ⟨hLast,B,R,hJobs,hDepth,state,initial,hPerm,hRoster,hOff,hOrder,hAt,hData⟩

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalFourCCZStartReference


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9600
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode TriorthogonalCCZ CCZInjection NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

private def cvqcPrivate2_blankReferenceBasisEquiv {X A S : Type*} (E : X ≃ A × S) (blank : S) :
    A ≃ {x : X // (E x).2 = blank} where
  toFun a := ⟨E.symm (a,blank),congrArg Prod.snd (E.apply_symm_apply _)⟩
  invFun x := (E x.val).1
  left_inv a := congrArg Prod.fst (E.apply_symm_apply (a,blank))
  right_inv x := Subtype.ext (E.injective ((E.apply_symm_apply _).trans (Prod.ext rfl x.2.symm)))

private theorem cvqcPrivate2_originalBlankReference_congr {X A B S T : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [DecidableEq S] [DecidableEq T]
    (E : X ≃ A × S) (F : X ≃ B × T) (s : S) (t : T)
    (hBlank : ∀ x, (E x).2 = s ↔ (F x).2 = t) :
    (liveReference A (amplitudeDensity (fun z : S => if z = s then 1 else 0))).submatrix E E =
      (liveReference B (amplitudeDensity (fun z : T => if z = t then 1 else 0))).submatrix F F := by
  let e := (cvqcPrivate2_blankReferenceBasisEquiv E s).trans ((Equiv.subtypeEquivRight hBlank).trans (cvqcPrivate2_blankReferenceBasisEquiv F t).symm)
  have hCard := Fintype.card_congr e
  ext x y
  simp only [liveReference,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,
    Matrix.vecMulVec_apply,amplitudeDensity,Pi.star_apply,hCard]
  by_cases hx : (E x).2 = s
  · by_cases hy : (E y).2 = s
    · have hx' := (hBlank x).mp hx
      have hy' := (hBlank y).mp hy
      have hE : (E x).1 = (E y).1 ↔ x = y :=
        ⟨fun h => E.injective (Prod.ext h (hx.trans hy.symm)),congrArg (Prod.fst ∘ E)⟩
      have hF : (F x).1 = (F y).1 ↔ x = y :=
        ⟨fun h => F.injective (Prod.ext h (hx'.trans hy'.symm)),congrArg (Prod.fst ∘ F)⟩
      simp only [hx,hy,hx',hy',hE,hF,if_true,star_one,mul_one]
    · have hy' := mt (hBlank y).mpr hy
      simp only [hy,hy',if_false,star_zero,mul_zero]
  · have hx' := mt (hBlank x).mpr hx
    simp only [hx,hx',if_false,zero_mul,mul_zero]

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

private theorem cvqcPrivate2_afterFourCCZ_blank (x : Qubits ambient) :
    (R.originalRosterAfterFourCCZBasis x).2 = (fun _ => false) ↔
      ∀ w ∉ forestSelectedWires R.originalWirePlacement isPreparedLeaf, x w = false := by
  constructor
  · intro h w hw
    let outside := R.originalRosterAfterFourCCZOutsideIndex w hw
    have hValue := (R.originalRosterAfterFourCCZBasis_outside x outside).symm.trans (congrFun h outside)
    rw [R.originalRosterAfterFourCCZOutsideIndex_val] at hValue
    exact hValue
  · intro h
    funext w
    rw [R.originalRosterAfterFourCCZBasis_outside]
    exact h _ (R.originalRosterAfterFourCCZOutside_disjoint w)

private theorem cvqcPrivate2_packetBasis_blank {roles : ℕ} (p : Fin roles × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    (ambientPacketBasis p x).2 = (fun _ => false) ↔ ∀ w ∉ Set.range p, x w = false := by
  constructor
  · intro h w hw
    exact (ambientPacketBasis_unused p x ⟨w,hw⟩).symm.trans (congrFun h ⟨w,hw⟩)
  · intro h
    funext w
    rw [ambientPacketBasis_unused]
    exact h w.val w.2

/-- The original live wire placement fills the post-Four chart when its exact packet bank has the same dimension. -/
theorem originalRosterAfterFourCCZ_range_of_subset_card {roles : ℕ}
    (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hSubset : Set.range p ⊆ forestSelectedWires R.originalWirePlacement isPreparedLeaf)
    (hCard : Fintype.card (OriginalRosterAfterFourCCZWords v d jobs) = Fintype.card (RegisterBasis v roles)) :
    Set.range p = forestSelectedWires R.originalWirePlacement isPreparedLeaf := by
  let W := forestSelectedWires R.originalWirePlacement isPreparedLeaf
  let L := {x : Qubits ambient // ∀ w ∉ Set.range p, x w = false}
  let U := {x : Qubits ambient // ∀ w ∉ W, x w = false}
  let E : OriginalRosterAfterFourCCZWords v d jobs ≃ U :=
    (cvqcPrivate2_blankReferenceBasisEquiv R.originalRosterAfterFourCCZBasis (fun _ => false)).trans
      (Equiv.subtypeEquivRight (R.cvqcPrivate2_afterFourCCZ_blank))
  let F : RegisterBasis v roles ≃ L :=
    (cvqcPrivate2_blankReferenceBasisEquiv (ambientPacketBasis p) (fun _ => false)).trans
      (Equiv.subtypeEquivRight (cvqcPrivate2_packetBasis_blank p))
  let combine (x : L) : U := ⟨x.val,fun w hw => x.2 w (fun h => hw (hSubset h))⟩
  have hCount : Fintype.card L = Fintype.card U :=
    (Fintype.card_congr F).symm.trans (hCard.symm.trans (Fintype.card_congr E))
  have hInject : Function.Injective combine := fun _ _ h => Subtype.ext (congrArg (fun z : U => z.val) h)
  have hSurj := ((Fintype.bijective_iff_injective_and_card combine).mpr ⟨hInject,hCount⟩).2
  apply Set.Subset.antisymm hSubset
  intro w hw
  by_contra hMissing
  let word : Qubits ambient := fun j => decide (j = w)
  let x : U := ⟨word,fun j hj => decide_eq_false (fun he => hj (he.symm ▸ hw))⟩
  obtain ⟨y,he⟩ := hSurj x
  have hFalse := y.2 w hMissing
  have hSame := congrFun (congrArg Subtype.val he) w
  change y.val w = decide (w = w) at hSame
  rw [hFalse] at hSame
  simp at hSame

/-- The initial normalized original forest reference is the same reference installed by the Four output chart.
The unused physical coordinates use their original fixed blank word. -/
theorem originalRosterAfterFourCCZPlacement_frontierReference {roles : ℕ}
    (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hRange : Set.range p = forestSelectedWires R.originalWirePlacement isPreparedLeaf) :
    let L := R.originalRosterAfterFourCCZPlacement
    let A := ambientPacketBasis p
    let ξ (r : AmbientPacketReference p) : ℂ := if r = (fun _ => false) then 1 else 0
    L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d jobs) * Lᴴ =
      (liveReference (RegisterBasis v roles) (amplitudeDensity ξ)).submatrix A A := by
  intro L A ξ
  let E := R.originalRosterAfterFourCCZBasis
  let X := OriginalRosterAfterFourCCZWords v d jobs
  let ζ (r : R.OriginalRosterAfterFourCCZOutside) : ℂ := if r = (fun _ => false) then 1 else 0
  have hBlank (x : Qubits ambient) : (E x).2 = (fun _ => false) ↔ (A x).2 = (fun _ => false) := by
    rw [show E = R.originalRosterAfterFourCCZBasis from rfl,show A = ambientPacketBasis p from rfl,
      R.cvqcPrivate2_afterFourCCZ_blank,cvqcPrivate2_packetBasis_blank,hRange]
  have hL : L = targetPlacedReferenceOperator (Prod.fst ∘ E) (ζ ∘ Prod.snd ∘ E) := by
    ext x z
    change R.originalRosterAfterFourCCZPlacement x z = _
    rw [R.originalRosterAfterFourCCZPlacement_entry]
    simp only [targetPlacedReferenceOperator,Matrix.of_apply,Function.comp_apply,ζ,E]
  have hMatrix := targetPlacedReference_uniformDensity (Prod.fst ∘ E) (Prod.snd ∘ E) ζ
  change targetPlacedReferenceOperator (Prod.fst ∘ E) (ζ ∘ Prod.snd ∘ E) *
    nativePacketUniformReference X * (targetPlacedReferenceOperator (Prod.fst ∘ E) (ζ ∘ Prod.snd ∘ E))ᴴ =
      (liveReference X (amplitudeDensity ζ)).submatrix E E at hMatrix
  rw [hL,hMatrix]
  exact cvqcPrivate2_originalBlankReference_congr E A (fun _ => false) (fun _ => false) hBlank

/-- The original carried outside column is the same fixed blank word in the initial physical forest coordinates. -/
theorem originalRosterAfterFourCCZBlank_frontier {roles : ℕ} (p : Fin roles × Fin (3*7^v) ↪ Fin ambient)
    (hRange : Set.range p = forestSelectedWires R.originalWirePlacement isPreparedLeaf) (x : Qubits ambient) :
    R.originalRosterAfterFourCCZBlank x =
      if (ambientPacketBasis p x).2 = (fun _ => false) then 1 else 0 := by
  unfold originalRosterAfterFourCCZBlank
  apply if_congr _ rfl rfl
  rw [R.cvqcPrivate2_afterFourCCZ_blank,cvqcPrivate2_packetBasis_blank,hRange]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativePreparationTailSections


set_option autoImplicit false
set_option maxRecDepth 10200
set_option maxHeartbeats 3700000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript
open scoped Classical

/-- The post-source tape contains the independent graph pad and sweep
mask words, followed by the actual permutation and private run tapes. -/
def protocolNativePreparationTailSections (vertices width : ℕ) :
    Qubits (4*vertices+vertices+width) ≃ Qubits (4*vertices) × Qubits vertices × Qubits width :=
  (qubitsAppendEquiv (4*vertices+vertices) width).trans
    (((qubitsAppendEquiv (4*vertices) vertices).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

theorem protocolNativePreparationTailSections_word (vertices width : ℕ)
    (key : Qubits (4*vertices)) (mask : Qubits vertices) (rest : Qubits width) :
    List.ofFn ((protocolNativePreparationTailSections vertices width).symm (key,mask,rest)) =
      List.ofFn key++List.ofFn mask++List.ofFn rest := by
  change List.ofFn (Fin.append (Fin.append key mask) rest) = _
  rw [List.ofFn_fin_append,List.ofFn_fin_append]

/-- The uniform original tail average is the product average over
those same three literal intervals. -/
theorem protocolNativePreparationTailSections_average (vertices width : ℕ) (pay : Str → ℝ) :
    ((2 : ℝ)^(4*vertices+vertices+width))⁻¹ *
      (∑ tape : Qubits (4*vertices+vertices+width), pay (List.ofFn tape)) =
    ((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ * ((2 : ℝ)^width)⁻¹ *
      ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ prep : Qubits width,
        pay (List.ofFn key++List.ofFn mask++List.ofFn prep) := by
  let e := protocolNativePreparationTailSections vertices width
  let F (p : Qubits (4*vertices) × Qubits vertices × Qubits width) := pay (List.ofFn (e.symm p))
  have hSum : (∑ t : Qubits (4*vertices+vertices+width), pay (List.ofFn t)) =
      ∑ p : Qubits (4*vertices) × Qubits vertices × Qubits width, F p := by
    exact (e.symm.sum_comp (fun t => pay (List.ofFn t))).symm
  rw [hSum,Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,F,protocolNativePreparationTailSections_word,e,pow_add,mul_inv_rev]
  ring

/-- Under the typed tail split, these are the very same pad and mask
bits recovered by the literal original verifier. -/
theorem protocolNativePreparationTailSections_fields
    (vertices : ℕ) (widths : List ℕ) (earlier : Str)
    (key : Qubits (4*vertices)) (mask : Qubits vertices) (rest : Qubits widths.sum) :
    let tail := List.ofFn ((protocolNativePreparationTailSections vertices widths.sum).symm (key,mask,rest))
    let tape := earlier++tail
    mbqcKeyTape tape earlier.length vertices = List.ofFn key ∧
      mbqcMaskTape tape earlier.length vertices = List.ofFn mask ∧
      indexedTapeSegments (earlier.length+4*vertices+vertices) widths tape =
        List.ofFn (fun i => List.ofFn (indexedTapeSeeds widths rest i)) := by
  intro tail tape
  let q := List.ofFn key
  let m := List.ofFn mask
  let r := List.ofFn rest
  have hTape : tape = ((earlier++q)++m)++r := by
    unfold tape tail q m r
    rw [protocolNativePreparationTailSections_word,← List.append_assoc,← List.append_assoc]
  have hField (past : Str) {n : ℕ} (word : Qubits n) (future : Str) (i : Fin n) :
      (past++List.ofFn word++future).getD (past.length+i.val) false = word i := by
    have hi : past.length+i.val < (past++List.ofFn word).length := by
      rw [List.length_append,List.length_ofFn]
      omega
    have ht : past.length+i.val < (past++List.ofFn word++future).length :=
      hi.trans_le (by simp only [List.length_append]; exact Nat.le_add_right ..)
    have hj : past.length+i.val-past.length < (List.ofFn word).length := by
      rw [Nat.add_sub_cancel_left,List.length_ofFn]
      exact i.isLt
    rw [List.getD_eq_getElem _ _ ht,List.getElem_append_left hi,List.getElem_append_right (by omega),List.getElem_ofFn]
    exact congrArg word (Fin.ext (Nat.add_sub_cancel_left _ _))
  refine ⟨?_,?_,?_⟩
  · unfold mbqcKeyTape
    apply congrArg List.ofFn
    funext i
    rw [hTape,List.append_assoc (earlier++q) m r]
    exact hField earlier key (m++r) i
  · unfold mbqcMaskTape
    apply congrArg List.ofFn
    funext i
    have hLen : (earlier++q).length = earlier.length+4*vertices := by simp [q]
    rw [hTape,← hLen]
    exact hField (earlier++q) mask r i
  · have hLen : ((earlier++q)++m).length = earlier.length+4*vertices+vertices := by
      simp only [q,m,List.length_append,List.length_ofFn]
    rw [hTape,← hLen]
    exact indexedTapeSegments_eq_seedWords widths rest ((earlier++q)++m)

/-- The actual verifier coin width is the sum of the original source
interval, the two graph intervals, and the roster's independent
private preparation intervals. -/
theorem protocolNativePreparationTailWidth_eq {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCoin : V.coinLen = front.coinLen) (lam : ℕ) (C : TargetCircuit) :
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    V.coinLen (commonInput lam C) - protocolNativeSourceCoinWidth S b lam C =
      4*vertices+vertices+(protocolPreparationCoinWidths lam C).sum := by
  intro vertices
  let x := commonInput lam C
  let plans := protocolRosterPlansFromTape lam C (offset x).length []
  let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
  have hGeo := protocolRosterPlansFromTape_geometry lam C (offset x).length []
  have hCount := (protocolPreparationPublicSetup_sameSizes (family lam C) b lam C (suffix x).length plans hGeo).2
  have hSource : protocolNativeSourceCoinWidth S b lam C =
      rspAttemptCount p.calibration p.modes.length p.defect * rspAttemptCoinWidth S p.security p.depth p.bits := by
    unfold protocolNativeSourceCoinWidth
    rw [hCount]
    rfl
  have hVertices : mbqcPlanVertices plans = vertices :=
    congrArg (fun ds => (ds.map MBQCDimensions.vertices).sum) hGeo
  have hLen : V.coinLen x = rspFrontPreparationOffset S p plans+(protocolPreparationCoinWidths lam C).sum := by
    rw [hCoin]
    exact (hFront lam C []).2.2.2.2.2.2.2.1
  change V.coinLen x - protocolNativeSourceCoinWidth S b lam C = _
  rw [hLen,rspFrontPreparationOffset,← hSource,hVertices]
  omega

/-- The actual common signed output averages over separate graph pad,
sweep mask, and private roster intervals. -/
theorem protocolNativePristineSourceReadout_tailSections {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hCoin : V.coinLen = front.coinLen) (lam : ℕ) (C : TargetCircuit) (P : Prover) (reference : Question 9)
    (width : ℕ) (o : Qubits width) :
    let vertices := ((protocolPreparationGeometry lam C).map MBQCDimensions.vertices).sum
    let rest := (protocolPreparationCoinWidths lam C).sum
    let value (tape : Str) := protocolNativePristineSourceTailValue S b V suffix offset family lam C P reference
      width tape (fun i => if i = o then 1 else 0)
    protocolNativePristineSourceReadout S b V suffix offset family lam C P reference width o =
      (((2 : ℝ)^(4*vertices))⁻¹ * ((2 : ℝ)^vertices)⁻¹ * ((2 : ℝ)^rest)⁻¹ *
        ∑ key : Qubits (4*vertices), ∑ mask : Qubits vertices, ∑ prep : Qubits rest,
          value (List.ofFn key++List.ofFn mask++List.ofFn prep) : ℝ) := by
  intro vertices rest value
  let ave (n : ℕ) := ((2 : ℝ)^n)⁻¹ * ∑ tape : Qubits n, value (List.ofFn tape)
  have hWidth : V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C = 4*vertices+vertices+rest :=
    protocolNativePreparationTailWidth_eq hFront hCoin lam C
  change (ave (V.coinLen (commonInput lam C)-protocolNativeSourceCoinWidth S b lam C) : ℂ) = _
  exact congrArg Complex.ofReal ((congrArg ave hWidth).trans
    (protocolNativePreparationTailSections_average vertices rest value))

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolSelectedTerminalEffect


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ

/-- A complete comparison of original accepting suffixes gives the
same guarded linear readout on every signed prepared state. -/
theorem protocolNativeTargetCutOutput_congr_accepting_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (front prior V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (leftTape rightTape : Str) (left right : Transcript) (start : ℕ) (decode : Str → Option O) :
    let x := commonInput lam C
    let after := V.rounds x-start
    left.length = start → right.length = start →
    start ≤ front.rounds x → front.rounds x ≤ prior.rounds x →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    (∀ tape ∈ [leftTape,rightTape], ∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ tape ∈ [leftTape,rightTape], ∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (∀ tail : Transcript, tail.length = after →
      V.output (V.view x leftTape (left++tail)) = V.output (V.view x rightTape (right++tail))) →
    (∀ tail : Transcript, tail.length < after →
      (∃ extra : Transcript, (tail++extra).length = after ∧ (V.output (V.view x leftTape (left++tail++extra))).isSome = true) →
      V.next (V.view x leftTape (left++tail)) = V.next (V.view x rightTape (right++tail))) →
    protocolNativeTargetCutOutput front prior V P lam C leftTape start left decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape start right decode := by
  intro x after hLeft hRight hStart hFront hTime hAcceptFront hAcceptPrior hOut hNext
  classical
  apply LinearMap.ext
  intro ρ
  funext o
  let weight (i : O) : ℝ := if i = o then 1 else 0
  have hEffect (tape : Str) (tr : Transcript) (ht : tape ∈ [leftTape,rightTape]) (hr : tr.length = start) :=
    protocolNativeWeightedTargetCuts_eq_literal front prior V P lam C tape start tr decode weight
      hr hStart hFront hTime (hAcceptFront tape ht) (hAcceptPrior tape ht)
  let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
  have hCommon : nativeAcceptedWeightedEffect P (next leftTape) (out leftTape) start after left weight =
      nativeAcceptedWeightedEffect P (next rightTape) (out rightTape) start after right weight := by
    apply nativeAcceptedWeightedEffect_congr_accepting_suffix
    · intro tail hLen hCan
      obtain ⟨extra,hExtra,hPass⟩ := hCan
      have hRawPass : (V.output (V.view x leftTape (left++tail++extra))).isSome = true := by
        unfold out at hPass
        cases he : V.output (V.view x leftTape (left++tail++extra)) with
        | none =>
          rw [he,Option.bind_none,Option.isSome_none] at hPass
          exact hPass
        | some _ => rfl
      exact congrArg (List.take (V.msgBound x)) (hNext tail hLen ⟨extra,hExtra,hRawPass⟩)
    · intro tail hLen
      exact congrArg (fun word : Option Str => word.bind decode) (hOut tail hLen)
  change (protocolNativeWeightedTargetCuts front prior V P lam C leftTape start left decode weight * ρ).trace =
    (protocolNativeWeightedTargetCuts front prior V P lam C rightTape start right decode weight * ρ).trace
  rw [← hEffect leftTape left (by simp) hLeft,← hEffect rightTape right (by simp) hRight]
  exact congrArg (fun M : Matrix (Qubits P.n) (Qubits P.n) ℂ => (M * ρ).trace) hCommon

/-- Keeping just the original selected terminal pads and later private
controls fixes the original guarded continuation on arbitrary density. -/
theorem protocolNativeTargetCutOutput_of_selectedTerminalKeys {O : Type*} [Fintype O] [DecidableEq O]
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hRun : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourGadgetSuffixQuotient front beforeCCZ offset bank)
    (hCCZ : ProtocolCCZSuffixQuotient front beforeCCZ prior offset bank retained)
    (hTarget : ProtocolTargetSuffixQuotient beforeCCZ prior V offset bank retained)
    (hMsg : V.msgBound = prior.msgBound) (hFrontMsg : V.msgBound = front.msgBound)
    (hClocks : ∀ lam C, let x := commonInput lam C
      prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C ∧
      V.rounds x = front.rounds x+1+protocolThroughTargetRounds lam C)
    (hNextPrior : ∀ lam C tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true)
    (P : Prover) (decode : Str → Option O)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) :
    let x := commonInput lam C
    let prep := front.rounds x
    let boundary := (offset x).length
    let plans := protocolRosterPlansFromTape lam C boundary leftTape
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length plans
    let copies := mbqcVerifierCopies 0 0 (2*rspAttemptCount p.calibration p.modes.length p.defect+1) plans
    let jobs := protocolPreparationJobs lam C
    let reveals := protocolPreparationRevealRows lam C boundary leftTape
    let v := Nat.clog 3 ((protocolScale lam C.encode.length)^3)
    left.length = prep → right.length = prep →
    (front.output (front.view x leftTape left)).isSome = true →
    (front.output (front.view x rightTape right)).isSome = true →
    leftTape.drop boundary = rightTape.drop boundary →
    PreparationSelectedTerminalKeysEq v jobs reveals copies
      (protocolCCZRecordedKeys S V lam C boundary leftTape left p)
      (protocolCCZRecordedKeys S V lam C boundary rightTape right p) →
    protocolNativeTargetCutOutput front prior V P lam C leftTape prep left decode =
      protocolNativeTargetCutOutput front prior V P lam C rightTape prep right decode := by
  intro x prep boundary plans p copies jobs reveals v hLeft hRight hPassL hPassR hTape hPads
  have hClock := hClocks lam C
  change prior.rounds x = prep+1+protocolThroughCCZRounds lam C ∧
    V.rounds x = prep+1+protocolThroughTargetRounds lam C at hClock
  have hPrior : prep ≤ prior.rounds x := by rw [hClock.1]; omega
  have hTime : V.rounds x = prior.rounds x+(targetReadRounds lam C).length := by
    simp only [hClock.1,hClock.2,protocolThroughTargetRounds,Nat.add_assoc]
  have hAcceptFront (tape : Str) (τ : Transcript)
      (hAccept : (V.output (V.view x tape τ)).isSome = true) :
      (front.output (front.view x tape (τ.take prep))).isSome = true := by
    cases hOut : front.output (front.view x tape (τ.take prep)) with
    | some _ => rfl
    | none =>
      have hReject := hRun.1 lam C tape (τ.take (prior.rounds x))
      change front.output (front.view x tape ((τ.take (prior.rounds x)).take prep)) = none →
        prior.output (prior.view x tape (τ.take (prior.rounds x))) = none at hReject
      rw [List.take_take,Nat.min_eq_left hPrior] at hReject
      have hPass := hAcceptPrior lam C tape τ hAccept
      change (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true at hPass
      rw [hReject hOut] at hPass
      cases hPass
  obtain ⟨hOut,hNext⟩ := protocolSelectedTerminal_suffix_callbacks hFront hAuth hLayout hRun hFour hCCZ hTarget
    hMsg hFrontMsg hClocks hNextPrior hAcceptPrior lam C leftTape rightTape left right
    hLeft hRight hPassL hPassR hTape hPads
  exact protocolNativeTargetCutOutput_congr_accepting_suffix front prior V P lam C leftTape rightTape left right prep decode
    hLeft hRight le_rfl hPrior hTime (fun tape _ => hAcceptFront tape) (fun tape _ => hAcceptPrior lam C tape) hOut hNext

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetMass


set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option maxRecDepth 18100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout TrapCode TriorthogonalCCZ CCZInjection Distillation
open NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

/-- A common ciphertext operator and a single realization of the
initial dyad supply the identical dyad for every later strict output
refinement using the same original order. -/
theorem targetPhysicalInitialRefinement_fixedDyad {v lam n : ℕ} {C : TargetCircuit}
    (hOut : C.outW.Nodup) (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4)
    (tracks : Fin 4 ≃ Bool × Fin 2) (order : (TargetCCZIndex lam C × Fin 3) → Bool)
    (key : TargetPhysicalPadInput v lam C)
    (G : Matrix (Qubits n) (targetChronologicalBasis v lam C Unit hOut split tracks 0) ℂ)
    (ξ : Unit → ℂ) (input : QState n) (initial current : TargetStrictDecodedTape lam C)
    (hInput : amplitudeDensity input = amplitudeDensity
      (G *ᵥ key.initialCipherColumn hOut π split tracks (initial.padRefinement order) 1 ξ)) :
    amplitudeDensity input = amplitudeDensity
      (G *ᵥ key.initialCipherColumn hOut π split tracks (current.padRefinement order) 1 ξ) := by
  have hOrder (i : TargetCCZIndex lam C) :
      (initial.padRefinement order).order i.val = (current.padRefinement order).order i.val :=
    funext fun g => (initial.padRefinement_order order i g).trans (current.padRefinement_order order i g).symm
  exact hInput.trans (congrArg (fun x => amplitudeDensity (G *ᵥ x))
    (key.initialColumn_eq_of_cczOrders hOut π split tracks (initial.padRefinement order)
      (current.padRefinement order) hOrder 1 ξ))

/-- On an original positive factored row, the literal accepted target
histogram has the normalized compiled component and the original
first-high remainder. Actual accepted charts may carry different tapes
and earlier raw replies at the same clock. The weight of clean
preparation may depend on the hidden permutation. -/
theorem protocolNativeLiteralTargetMass_decompose_weightedMean
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (common : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n) (G : Orders → Matrix (Qubits P.n) (B 0) ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v)))
      (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (budget : ℝ),
      ∀ (w : Equiv.Perm (Positions v) → ℝ), (∀ π, 0 ≤ w π) → (∀ π, w π ≤ 1) →
      let next (o : Orders) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let placed (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 ξ
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (Matrix.vecMulVec (input k) (star (input k))) (List.ofFn z)).re
      nativePlainMass ξ ≤ 1 →
      ((Fintype.card Orders : ℝ)⁻¹ * (∑ o, refMass (nativePacketUniformReference (B 0)) (G o)) ≤ budget) →
      (∀ k, w k.1 ≠ 0 → input k ≠ 0 → (past k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape k)) i.2) = k.2.1 ∧
          ∀ tr, past k <+: tr →
            let view := V.view x (tape k) tr
            (prior.output (prior.view x (tape k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ k z d a, w k.1 ≠ 0 → guard k z d a →
        Matrix.vecMulVec (input k) (star (input k)) = Matrix.vecMulVec (placed k z d) (star (placed k z d))) →
      let uniform (z : Qubits C.outW.length) :=
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card Orders : ℝ)⁻¹ * ∑ o : Orders,
          ∑ π : Equiv.Perm (Positions v), w π * ((Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
            ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z))
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count B Orders Secrets hCommon hCount hWidth
    chart tape past input G aux ξ budget w hw hWeight next book selected placed guard born hξ hBudget hCharts hInput uniform
  have hLen : start+count ≤ P.steps.length := targetNativeReadClock_complete_of_reportWidth P start cap hCount hWidth
  refine targetPhysicalAcceptedMass_decompose_of_guardedBorn_weightedMean hOut split tracks cap P next start common born hLen
    G aux ξ hξ budget hBudget w hw hWeight ?_
  intro k z hPositive
  by_cases hZero : input k = 0
  · let ρ := Matrix.vecMulVec (input k) (star (input k))
    have hρ : ρ = 0 := by
      unfold ρ
      rw [hZero]
      ext i j
      simp only [Matrix.vecMulVec_apply,Pi.zero_apply,zero_mul,Matrix.zero_apply]
    have hBorn : born k z = 0 := by
      unfold born
      change (nativeAcceptedOutput P _ _ start count (past k) ρ (List.ofFn z)).re = 0
      rw [hρ,map_zero,Pi.zero_apply,Complex.zero_re]
    rw [hBorn]
    symm
    refine Finset.sum_eq_zero fun d _ => Finset.sum_eq_zero fun a _ => ?_
    change (if guard k z d a then bornWeight (adaptivePath P (next (selected k z d)) start count a common (placed k z d)).2 else 0) = 0
    by_cases h : guard k z d a
    · rw [if_pos h]
      have hPlaced := (hInput k z d a hPositive h).symm.trans hρ
      have hTrace := adaptivePathKraus_trace_dyad P (next (selected k z d)) start count a common (placed k z d)
      dsimp only at hTrace
      rw [hPlaced,Matrix.mul_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re] at hTrace
      exact hTrace.symm
    · exact if_neg h
  obtain ⟨hPast,hOffset,L,R,hJobs,hDepth,state,initial,hPerm,hRoster,hπ,hPlace,hPads,hOrder,hView⟩ := hCharts k hPositive hZero
  let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
  let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
  let ρ := Matrix.vecMulVec (input k) (star (input k))
  have hExact := protocolNativeLiteralTargetReadout_guardedPaths V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut (tape k) (past k) P ρ z L R hJobs hDepth state initial hPerm hRoster hPast hOffset hView
  have hDecode := targetNativeAcceptedOutput_compiled_decode lam C P send answer start count (past k) ρ z
  change (nativeAcceptedOutput P send answer start count (past k) ρ (List.ofFn z)).re = _
  rw [← hDecode,hExact]
  dsimp only
  rw [if_pos hWidth,hPlace,hPads,hOrder,hπ,Complex.re_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let b := book k z d
  let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
  let cb₀ (len : ℕ) := (chart.command split tracks (selected k z d) gates reports (len-start)).take cap
  let cb : Transcript → Str := cb₀ ∘ List.length
  let K := adaptivePathKraus P cb start count a common
  have hReplace := targetNativeSelectedPath_trace_prefix_congr k.1 cap b z P cb₀ start (past k) common
    (hPast.trans hCommon.symm) a mask ρ
  change ((if (targetNativePauliPath_adaptive k.1 cap b z P cb start a (past k)).passes 0 count mask then
      let A := adaptivePathKraus P cb start count a (past k)
      (A * ρ * Aᴴ).trace else 0) : ℂ).re = _
  rw [hReplace]
  change ((if guard k z d a then (K * ρ * Kᴴ).trace else 0) : ℂ).re =
    if guard k z d a then bornWeight (adaptivePath P cb start count a common (placed k z d)).2 else 0
  by_cases h : guard k z d a
  · rw [if_pos h,if_pos h]
    have hρ : ρ = Matrix.vecMulVec (placed k z d) (star (placed k z d)) := hInput k z d a hPositive h
    rw [hρ]
    exact adaptivePathKraus_trace_dyad P cb start count a common (placed k z d)
  · rw [if_neg h,if_neg h,Complex.zero_re]

theorem protocolNativeLiteralTargetMass_decompose_mean
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (common : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n) (G : Orders → Matrix (Qubits P.n) (B 0) ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v)))
      (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (budget : ℝ),
      let next (o : Orders) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let placed (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 ξ
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (Matrix.vecMulVec (input k) (star (input k))) (List.ofFn z)).re
      nativePlainMass ξ ≤ 1 →
      ((Fintype.card Orders : ℝ)⁻¹ * (∑ o, refMass (nativePacketUniformReference (B 0)) (G o)) ≤ budget) →
      (∀ k, input k ≠ 0 → (past k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape k)) i.2) = k.2.1 ∧
          ∀ tr, past k <+: tr →
            let view := V.view x (tape k) tr
            (prior.output (prior.view x (tape k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ k z d a, guard k z d a →
        Matrix.vecMulVec (input k) (star (input k)) = Matrix.vecMulVec (placed k z d) (star (placed k z d))) →
      let uniform (z : Qubits C.outW.length) :=
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card Orders : ℝ)⁻¹ * ∑ o : Orders,
          ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
            ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z)
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count B Orders Secrets hCommon hCount hWidth
    chart tape past input G aux ξ budget
  simpa only [one_mul,ne_eq,one_ne_zero,not_false_eq_true,true_implies] using
    protocolNativeLiteralTargetMass_decompose_weightedMean V beforeCCZ prior Pprep hContext hSeed split tracks
      hRuntime lam C hOut P common hCommon hCount hWidth chart tape past input G aux ξ budget
      (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)

theorem protocolNativeLiteralTargetMass_decompose
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (common : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let B := targetChronologicalBasis v lam C Unit hOut split tracks
    let Orders := (TargetCCZIndex lam C × Fin 3) → Bool
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n) (G : Orders → Matrix (Qubits P.n) (B 0) ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v)))
      (ξ : targetGatePastBasis v lam C Unit 0 → ℂ) (budget : ℝ),
      let next (o : Orders) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let placed (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 ξ
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (Matrix.vecMulVec (input k) (star (input k))) (List.ofFn z)).re
      nativePlainMass ξ ≤ 1 →
      (∀ o, refMass (nativePacketUniformReference (B 0)) (G o) ≤ budget) →
      (∀ k, input k ≠ 0 → (past k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape k)) i.2) = k.2.1 ∧
          ∀ tr, past k <+: tr →
            let view := V.view x (tape k) tr
            (prior.output (prior.view x (tape k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ k z d a, guard k z d a →
        Matrix.vecMulVec (input k) (star (input k)) = Matrix.vecMulVec (placed k z d) (star (placed k z d))) →
      let uniform (z : Qubits C.outW.length) :=
        (Fintype.card (Equiv.Perm (Positions v)) : ℝ)⁻¹ * ((Fintype.card Orders : ℝ)⁻¹ * ∑ o : Orders,
          ∑ π : Equiv.Perm (Positions v), (Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹ *
            ∑ p : TargetPhysicalPadInput v lam C, born (π,o,p) z)
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z : Qubits C.outW.length, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count B Orders Secrets hCommon hCount hWidth
    chart tape past input G aux ξ budget next book selected placed guard born hξ hBudget
  exact protocolNativeLiteralTargetMass_decompose_mean V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut P common hCommon hCount hWidth chart tape past input G aux ξ budget hξ
    (targetCCZPhysicalSelectorMean_le _ budget hBudget)


end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeLiteralTargetCleanRows


set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout
open TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix

attribute [local irreducible] protocolScale

private abbrev cvqcPrivate6_Selectors (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The clean original rows with the same physical initial placement
have a literal accepted output law. Its first-high error uses the
normalized padded mass of the original earlier ciphertext operators.
The clean preparation weights may depend on the original trap permutation. -/
theorem protocolNativeLiteralTargetMass_decompose_weightedCleanPlaced
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (common : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n)
      (K : cvqcPrivate6_Selectors lam C → Matrix (Qubits P.n) (Qubits ambient) ℂ)
      (η : cvqcPrivate6_Selectors lam C → TargetInitialOutside chart → ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v))),
      ∀ (w : Equiv.Perm (Positions v) → ℝ), (∀ π, 0 ≤ w π) → (∀ π, w π ≤ 1) →
      let next (o : cvqcPrivate6_Selectors lam C) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let E (o : cvqcPrivate6_Selectors lam C) := targetOriginalInitialPlacement chart hOut split tracks (η o)
      let G (o : cvqcPrivate6_Selectors lam C) := K o * E o
      let budget := (Fintype.card (cvqcPrivate6_Selectors lam C) : ℝ)⁻¹ * ∑ o,
        refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G o)
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (((w k.1 : ℂ) • amplitudeDensity (input k))) (List.ofFn z)).re
      (∀ k, w k.1 ≠ 0 → input k ≠ 0 → (past k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape k)) i.2) = k.2.1 ∧
          ∀ tr, past k <+: tr →
            let view := V.view x (tape k) tr
            (prior.output (prior.view x (tape k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ k z d a, w k.1 ≠ 0 → guard k z d a →
        ∃ φ : QState ambient,
          amplitudeDensity (input k) = amplitudeDensity (K (selected k z d) *ᵥ φ) ∧
          φ = E (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 (fun _ : Unit => 1)) →
      let uniform (z : Qubits C.outW.length) := ∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * born k z
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count Secrets hCommon hCount hWidth
    chart tape past input K η aux w hw hWeight next book selected E G budget guard born hCharts hRow uniform
  let one : targetGatePastBasis v lam C Unit 0 → ℂ := fun _ => 1
  have hNorm : nativePlainMass one ≤ 1 := by
    simp [one,nativePlainMass,targetGatePastBasis]
  have hRow' (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count)
      (hPositive : w k.1 ≠ 0) (h : guard k z d a) :
      amplitudeDensity (input k) = amplitudeDensity
        (G (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 one) := by
    obtain ⟨φ,hInput,hφ⟩ := hRow k z d a hPositive h
    exact hInput.trans (congrArg amplitudeDensity ((congrArg (K (selected k z d) *ᵥ ·) hφ).trans
      (Matrix.mulVec_mulVec _ _ _)))
  obtain ⟨q,hq,high,hHigh,hBudget⟩ := protocolNativeLiteralTargetMass_decompose_weightedMean V beforeCCZ prior Pprep
    hContext hSeed split tracks hRuntime lam C hOut P common hCommon hCount hWidth chart tape past input G aux one budget
    w hw hWeight hNorm le_rfl hCharts hRow'
  refine ⟨q,hq,high,fun z => ⟨(hHigh z).1,?_⟩,hBudget⟩
  have hBorn (k : Secrets) : born k z = w k.1 *
      (nativeAcceptedOutput P (fun tr => (V.next (V.view x (tape k) tr)).take cap)
        (fun tr => V.output (V.view x (tape k) tr)) start count (past k) (amplitudeDensity (input k))
        (List.ofFn z)).re := by
    unfold born
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul]
  refine (targetPhysicalSecrets_uniform_sum (fun k => born k z)).trans ?_
  have hLaw := (hHigh z).2
  simp_rw [hBorn]
  simp only [← Finset.mul_sum,mul_left_comm ((Fintype.card (TargetPhysicalPadInput v lam C) : ℝ)⁻¹)]
  exact hLaw

theorem protocolNativeLiteralTargetMass_decompose_cleanPlaced
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover) (common : Transcript) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let Secrets := TargetPhysicalSecrets v lam C
    common.length = start → 0 < count →
    (∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length) →
    ∀ (chart : TargetSelectedPhysicalInput v lam C ambient) (tape : Secrets → Str) (past : Secrets → Transcript)
      (input : Secrets → QState P.n)
      (K : cvqcPrivate6_Selectors lam C → Matrix (Qubits P.n) (Qubits ambient) ℂ)
      (η : cvqcPrivate6_Selectors lam C → TargetInitialOutside chart → ℂ)
      (_aux : Fin (compiledTargetWord lam C).length → UseAuxiliaryPads (Pad (Positions v))),
      let next (o : cvqcPrivate6_Selectors lam C) (tr : Transcript) := (chart.command split tracks o gates reports (tr.length-start)).take cap
      let book (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) := (d.withOutput z).padRefinement k.2.1
      let selected (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) :=
        targetCCZOrderSelectorsEquiv lam C ((d.withOutput z).padRefinement (fun _ => false)).ccz k.2.1
      let E (o : cvqcPrivate6_Selectors lam C) := targetOriginalInitialPlacement chart hOut split tracks (η o)
      let G (o : cvqcPrivate6_Selectors lam C) := K o * E o
      let budget := (Fintype.card (cvqcPrivate6_Selectors lam C) : ℝ)⁻¹ * ∑ o,
        refMass (nativePacketUniformReference (targetChronologicalBasis v lam C Unit hOut split tracks 0)) (G o)
      let guard (k : Secrets) (z : Qubits C.outW.length) (d : TargetStrictGateTape lam C) (a : Path P start count) :=
        let b := book k z d
        let mask := (targetOriginalNativeReadPadTapeEquiv hOut k.1 split tracks b (k.2.2.tape k.1 split tracks b)).1
        (targetNativePauliPath_adaptive k.1 cap b z P (next (selected k z d)) start a common).passes 0 count mask
      let born (k : Secrets) (z : Qubits C.outW.length) :=
        let send (tr : Transcript) := (V.next (V.view x (tape k) tr)).take cap
        let answer (tr : Transcript) := V.output (V.view x (tape k) tr)
        (nativeAcceptedOutput P send answer start count (past k) (amplitudeDensity (input k)) (List.ofFn z)).re
      (∀ k, input k ≠ 0 → (past k).length = start ∧ offset x = unary (offset x).length ∧
        ∃ (L : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
          (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v)
          (initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C))),
          L.perm = flatTrapPermutation R.π ∧ L.roster = R.roster ∧ R.π = k.1 ∧
          L.selectedPhysicalInput R hJobs hDepth state = chart ∧ L.selectedPadInput R hJobs hDepth state initial = k.2.2 ∧
          (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
            (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length (tape k)) i.2) = k.2.1 ∧
          ∀ tr, past k <+: tr →
            let view := V.view x (tape k) tr
            (prior.output (prior.view x (tape k) (tr.take start))).isSome = true ∧
            R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
            retained view = encOpt (some state.verifierState.code) ∧
            bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
            seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place initial)) →
      (∀ k z d a, guard k z d a →
        ∃ φ : QState ambient,
          amplitudeDensity (input k) = amplitudeDensity (K (selected k z d) *ᵥ φ) ∧
          φ = E (selected k z d) *ᵥ k.2.2.initialCipherColumn hOut k.1 split tracks (book k z d) 1 (fun _ : Unit => 1)) →
      let uniform (z : Qubits C.outW.length) := ∑ k : Secrets, (Fintype.card Secrets : ℝ)⁻¹ * born k z
      ∃ coeff : ℝ, 0 ≤ coeff ∧ ∃ high : Qubits C.outW.length → ℝ,
        (∀ z, 0 ≤ high z ∧ uniform z = coeff * compiledTargetLaw lam C (some (List.ofFn z)) + high z) ∧
        (∑ z, high z) ≤ (2/3 : ℝ)^(3^v)*budget := by
  intro x μ v depth ambient gates reports cap start count Secrets hCommon hCount hWidth
    chart tape past input K η aux
  simpa only [Complex.ofReal_one,one_smul,ne_eq,one_ne_zero,not_false_eq_true,true_implies] using
    protocolNativeLiteralTargetMass_decompose_weightedCleanPlaced V beforeCCZ prior Pprep hContext hSeed split tracks
      hRuntime lam C hOut P common hCommon hCount hWidth chart tape past input K η aux
      (fun _ => 1) (fun _ => by norm_num) (fun _ => le_rfl)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalForestTargetOrderTape


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 11900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation TriorthogonalCCZ
open CCZGlobalPreparationLayout
open scoped Classical

noncomputable section

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate7_D (lam : ℕ) (C : TargetCircuit) := TargetOriginalTreeDepth lam C
private abbrev cvqcPrivate7_V (lam : ℕ) (C : TargetCircuit) := TargetOriginalCodeLevel lam C
private abbrev cvqcPrivate7_Jobs (lam : ℕ) (C : TargetCircuit) := protocolPreparationJobs lam C
private abbrev cvqcPrivate7_N (lam : ℕ) (C : TargetCircuit) := (protocolPreparationCoinWidths lam C).sum
private abbrev cvqcPrivate7_TargetControl (lam : ℕ) (C : TargetCircuit) := TargetCCZIndex lam C × Fin 3

/-- The original ordered gadget positions inside all nodes of all compiled CCZ instructions. -/
abbrev OriginalForestOrderControl (lam : ℕ) (C : TargetCircuit) :=
  TargetCCZIndex lam C × (CCZTreeNode (cvqcPrivate7_D lam C) × Fin 14 × Fin 3)

private def cvqcPrivate7_originalForestControlJob (lam : ℕ) (C : TargetCircuit) (a : OriginalForestOrderControl lam C) : ℕ :=
  cczUseControlJob (cczNodeRosterBase (targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length)
    (cczTreeNodeOrdinal a.2.1).val) a.2.2.1 a.2.2.2

private theorem cvqcPrivate7_originalForestControlJob_interval {lam : ℕ} {C : TargetCircuit} (a : OriginalForestOrderControl lam C) :
    targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length ≤ cvqcPrivate7_originalForestControlJob lam C a ∧
    targetCCZRosterInterval a.1 (cvqcPrivate7_originalForestControlJob lam C a) := by
  let n := cczDistillationNodes (cvqcPrivate7_D lam C)
  let r : Fin 42 := (finProdFinEquiv : Fin 14 × Fin 3 ≃ Fin 42) (a.2.2.1,a.2.2.2)
  have hNode : (cczTreeNodeOrdinal a.2.1).val < n := (cczTreeNodeOrdinal a.2.1).isLt
  have hRow : r.val < 42 := r.isLt
  have hEnd : targetInstructionRosterBase lam C (a.1.val.val+1) =
      targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*n := targetOriginalInternalCCZInterval_end a.1
  unfold targetCCZRosterInterval cvqcPrivate7_originalForestControlJob cczUseControlJob cczNodeRosterBase
  rw [hEnd,CCZPreparedAuxPacket.cczDistillationNodeJobs_length]
  change _ ≤ targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal a.2.1).val+229+r.val ∧
    targetInstructionRosterBase lam C a.1.val.val ≤ targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+
      271*(cczTreeNodeOrdinal a.2.1).val+229+r.val ∧
    targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal a.2.1).val+229+r.val <
      targetInstructionRosterBase lam C a.1.val.val+cczEvaluationJobs.length+271*n
  omega

/-- The earlier Section 10 private control bits are precisely the original internal gadget job order cells. -/
def originalForestCCZOrderJob (lam : ℕ) (C : TargetCircuit) : OriginalForestOrderControl lam C ↪ Fin (cvqcPrivate7_Jobs lam C).length where
  toFun a := ⟨cvqcPrivate7_originalForestControlJob lam C a,(cvqcPrivate7_originalForestControlJob_interval a).2.2.trans_le (by
    rw [← targetInstructionRosterBase_end]
    exact targetInstructionRosterBase_mono lam C a.1.val.isLt)⟩
  inj' := by
    rintro ⟨i,n,k,g⟩ ⟨j,m,l,h⟩ he
    have hPos := congrArg Fin.val he
    change cvqcPrivate7_originalForestControlJob lam C (i,n,k,g) = cvqcPrivate7_originalForestControlJob lam C (j,m,l,h) at hPos
    have hI : i = j := targetCCZRosterInterval_unique i j _ (cvqcPrivate7_originalForestControlJob_interval (i,n,k,g)).2
      (hPos.symm ▸ (cvqcPrivate7_originalForestControlJob_interval (j,m,l,h)).2)
    subst j
    let e : Fin 14 × Fin 3 ≃ Fin 42 := finProdFinEquiv
    have hL := (e (k,g)).isLt
    have hR := (e (l,h)).isLt
    unfold cvqcPrivate7_originalForestControlJob cczUseControlJob cczNodeRosterBase at hPos
    rw [CCZPreparedAuxPacket.cczDistillationNodeJobs_length] at hPos
    change targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal n).val+229+(e (k,g)).val =
      targetInstructionRosterBase lam C i.val.val+cczEvaluationJobs.length+271*(cczTreeNodeOrdinal m).val+229+(e (l,h)).val at hPos
    have hn : (cczTreeNodeOrdinal n).val = (cczTreeNodeOrdinal m).val := by omega
    have hSlot : (e (k,g)).val = (e (l,h)).val := by omega
    exact Prod.ext rfl (Prod.ext (cczTreeNodeOrdinal_injective (cvqcPrivate7_D lam C) (Fin.ext hn)) (e.injective (Fin.ext hSlot)))

theorem originalForestCCZOrderJob_ne_target (lam : ℕ) (C : TargetCircuit) (a : OriginalForestOrderControl lam C)
    (p : cvqcPrivate7_TargetControl lam C) : originalForestCCZOrderJob lam C a ≠ targetCCZOrderJob lam C p := by
  intro h
  have he : cvqcPrivate7_originalForestControlJob lam C a = targetInstructionRosterBase lam C p.1.val.val+(5+p.2.val) := congrArg Fin.val h
  obtain ⟨hEarly,hA⟩ := cvqcPrivate7_originalForestControlJob_interval a
  have hI := targetCCZRosterInterval_unique a.1 p.1 _ hA (he.symm ▸ targetCCZOrder_inInterval p.1 p.2)
  have hLen : cczEvaluationJobs.length = 14 := rfl
  have hg := p.2.isLt
  rw [hI,hLen,he] at hEarly
  omega

private def cvqcPrivate7_originalForestTargetOrderJobs (lam : ℕ) (C : TargetCircuit) :
    (OriginalForestOrderControl lam C ⊕ cvqcPrivate7_TargetControl lam C) ↪ Fin (cvqcPrivate7_Jobs lam C).length where
  toFun := Sum.elim (originalForestCCZOrderJob lam C) (targetCCZOrderJob lam C)
  inj' := by
    rintro (a | p) (c | q) h
    · exact congrArg Sum.inl ((originalForestCCZOrderJob lam C).injective h)
    · exact (originalForestCCZOrderJob_ne_target lam C a q h).elim
    · exact (originalForestCCZOrderJob_ne_target lam C c p h.symm).elim
    · exact congrArg Sum.inr ((targetCCZOrderJob lam C).injective h)

private def cvqcPrivate7_originalForestTargetOrderAddresses (lam : ℕ) (C : TargetCircuit) :
    (OriginalForestOrderControl lam C ⊕ cvqcPrivate7_TargetControl lam C) ↪ Fin (cvqcPrivate7_N lam C) :=
  (cvqcPrivate7_originalForestTargetOrderJobs lam C).trans (protocolPreparationOrderAddress lam C)

private def cvqcPrivate7_separateOrderFields {A B J : Type*} (e : A ⊕ B ↪ J) :
    (J → Bool) ≃ (A → Bool) × (B → Bool) × ({j : J // j ∉ Set.range e} → Bool) :=
  let p := ((Equiv.ofInjective e e.injective).sumCongr (Equiv.refl _)).trans (Equiv.sumCompl fun j => j ∈ Set.range e)
  ((Equiv.arrowCongr p.symm (Equiv.refl Bool)).trans (Equiv.sumArrowEquivProdArrow _ _ _)).trans
    (((Equiv.sumArrowEquivProdArrow _ _ Bool).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))

abbrev OriginalForestTargetOrderRest (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (cvqcPrivate7_N lam C) // j ∉ Set.range (cvqcPrivate7_originalForestTargetOrderAddresses lam C)}

/-- Independently release the original Section 10 and target gadget orders, carrying all other private preparation bits. -/
def originalForestTargetOrderTapeEquiv (lam : ℕ) (C : TargetCircuit) : Qubits (cvqcPrivate7_N lam C) ≃
    (OriginalForestOrderControl lam C → Bool) × (cvqcPrivate7_TargetControl lam C → Bool) × (OriginalForestTargetOrderRest lam C → Bool) :=
  cvqcPrivate7_separateOrderFields (cvqcPrivate7_originalForestTargetOrderAddresses lam C)

abbrev OriginalForestTargetOrderOtherJobs (lam : ℕ) (C : TargetCircuit) :=
  {j : Fin (cvqcPrivate7_Jobs lam C).length // j ∉ Set.range (cvqcPrivate7_originalForestTargetOrderJobs lam C)}

/-- The same disjoint order words in the decoded exact preparation experiment. -/
def originalForestTargetDecodedOrderFields (lam : ℕ) (C : TargetCircuit) : (Fin (cvqcPrivate7_Jobs lam C).length → Bool) ≃
    (OriginalForestOrderControl lam C → Bool) × (cvqcPrivate7_TargetControl lam C → Bool) × (OriginalForestTargetOrderOtherJobs lam C → Bool) :=
  cvqcPrivate7_separateOrderFields (cvqcPrivate7_originalForestTargetOrderJobs lam C)

theorem originalForestTargetDecodedOrderFields_reads (lam : ℕ) (C : TargetCircuit)
    (order : Fin (cvqcPrivate7_Jobs lam C).length → Bool) :
    (∀ a, (originalForestTargetDecodedOrderFields lam C order).1 a = order (originalForestCCZOrderJob lam C a)) ∧
    ∀ t, (originalForestTargetDecodedOrderFields lam C order).2.1 t = order (targetCCZOrderJob lam C t) :=
  ⟨fun _ => rfl,fun _ => rfl⟩

/-- Reassembling a changed internal order field changes only the
original preparation jobs addressed by those changed internal bits. -/
theorem originalForestTargetDecodedOrderFields_eq_at (lam : ℕ) (C : TargetCircuit)
    (l r : OriginalForestOrderControl lam C → Bool) (target : cvqcPrivate7_TargetControl lam C → Bool)
    (other : OriginalForestTargetOrderOtherJobs lam C → Bool) (j : Fin (cvqcPrivate7_Jobs lam C).length)
    (h : ∀ a, originalForestCCZOrderJob lam C a = j → l a = r a) :
    (originalForestTargetDecodedOrderFields lam C).symm (l,target,other) j =
      (originalForestTargetDecodedOrderFields lam C).symm (r,target,other) j := by
  let E := originalForestTargetDecodedOrderFields lam C
  let left := E.symm (l,target,other)
  let right := E.symm (r,target,other)
  by_cases hj : j ∈ Set.range (cvqcPrivate7_originalForestTargetOrderJobs lam C)
  · obtain ⟨a,rfl⟩ := hj
    rcases a with a | a
    · have hL := (originalForestTargetDecodedOrderFields_reads lam C left).1 a
      have hR := (originalForestTargetDecodedOrderFields_reads lam C right).1 a
      change (E left).1 a = left (originalForestCCZOrderJob lam C a) at hL
      change (E right).1 a = right (originalForestCCZOrderJob lam C a) at hR
      have hl : E left = (l,target,other) := E.apply_symm_apply _
      have hr : E right = (r,target,other) := E.apply_symm_apply _
      rw [hl] at hL
      rw [hr] at hR
      exact hL.symm.trans ((h a rfl).trans hR)
    · have hL := (originalForestTargetDecodedOrderFields_reads lam C left).2 a
      have hR := (originalForestTargetDecodedOrderFields_reads lam C right).2 a
      change (E left).2.1 a = left (targetCCZOrderJob lam C a) at hL
      change (E right).2.1 a = right (targetCCZOrderJob lam C a) at hR
      have hl : E left = (l,target,other) := E.apply_symm_apply _
      have hr : E right = (r,target,other) := E.apply_symm_apply _
      rw [hl] at hL
      rw [hr] at hR
      exact hL.symm.trans hR
  · have hL : (E left).2.2 ⟨j,hj⟩ = left j := rfl
    have hR : (E right).2.2 ⟨j,hj⟩ = right j := rfl
    have hl : E left = (l,target,other) := E.apply_symm_apply _
    have hr : E right = (r,target,other) := E.apply_symm_apply _
    rw [hl] at hL
    rw [hr] at hR
    exact hL.symm.trans hR

/-- Both separated order words are read by the original verifier on the canonical exact-rank encoding. -/
theorem originalForestTargetDecodedOrderFields_encoded_read (lam : ℕ) (C : TargetCircuit) (pre : Str) :
    let slots := protocolPreparationCoinSlots lam C
    let bits := HNTest.NativeMeasurement.protocolCoinPrecision (protocolScale lam C.encode.length)
    ∀ (exactBits : PreparationExactCoins slots) (π : PreparationPermutations slots),
      let raw := pre++List.ofFn (encodePreparationCoins slots bits exactBits π)
      let orders := protocolDistillationOrderTable lam C pre.length raw
      let E := originalForestTargetDecodedOrderFields lam C (protocolPreparationExactCoinFields lam C exactBits).2.1
      (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = E.1 a) ∧
      ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = E.2.1 (i,g) := by
  intro slots bits exactBits π raw orders E
  let exactOrder := (protocolPreparationExactCoinFields lam C exactBits).2.1
  have hAt (j : Fin (cvqcPrivate7_Jobs lam C).length) : orders.getD j.val false = exactOrder j := by
    have he := protocolPreparationExactCoinFields_order lam C pre (encodePreparationCoins slots bits exactBits π) j
    rw [decodePreparationCoins_encode] at he
    exact he
  exact ⟨fun a => hAt (originalForestCCZOrderJob lam C a),fun i g => hAt (targetCCZOrderJob lam C (i,g))⟩

private theorem cvqcPrivate7_word_at {n : ℕ} (pre : Str) (seed : Qubits n) (i : Fin n) :
    (pre++List.ofFn seed).getD (pre.length+i.val) false = seed i := by
  rw [List.getD_append_right _ _ _ _ (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rw [List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact i.isLt),List.getElem_ofFn]

/-- The first two projections use the literal original private order table, with the same job offsets. -/
theorem originalForestTargetOrderTapeEquiv_recorded (lam : ℕ) (C : TargetCircuit) (pre : Str) (seed : Qubits (cvqcPrivate7_N lam C)) :
    let E := originalForestTargetOrderTapeEquiv lam C seed
    let orders := protocolDistillationOrderTable lam C pre.length (pre++List.ofFn seed)
    (∀ a, orders.getD (originalForestCCZOrderJob lam C a).val false = E.1 a) ∧
    ∀ i g, targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) orders g = E.2.1 (i,g) := by
  intro E orders
  refine ⟨fun a => ?_,fun i g => ?_⟩
  · exact (protocolDistillationOrderTable_atAddress lam C pre.length (pre++List.ofFn seed) (originalForestCCZOrderJob lam C a)).trans
      (cvqcPrivate7_word_at pre seed (protocolPreparationOrderAddress lam C (originalForestCCZOrderJob lam C a)))
  · exact (targetCCZSecretOrder_atAddress lam C pre.length (pre++List.ofFn seed) i g).trans
      (cvqcPrivate7_word_at pre seed (targetCCZOrderAddress lam C (i,g)))

/-- The native ledger uses exactly the first component of the joint original order tape at each recorded node. -/
theorem originalForestCCZOrderJob_native {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate7_Jobs lam C)
    (a : TargetCCZIndex lam C) (n : CCZTreeNode (cvqcPrivate7_D lam C)) (i : Fin 14) (g : Fin 3) :
    cczUseControlJob (firstNodeJob (R.rootAt (targetOriginalCCZRootEquiv R hJobs a)).before n) i g =
      (originalForestCCZOrderJob lam C (a,n,i,g)).val := by
  let e := targetOriginalCCZRootEquiv R hJobs
  have hBase : (R.rootAt (e a)).before.length = targetInstructionRosterBase lam C a.val.val := targetCCZRootIndex_base a R hJobs
  show cczUseControlJob (cczNodeRosterBase ((R.rootAt (e a)).before.length+cczEvaluationJobs.length) (cczTreeNodeOrdinal n).val) i g = _
  rw [hBase]
  rfl

theorem originalForestTargetOrderTapeEquiv_native {ambient lam : ℕ} {C : TargetCircuit}
    (R : NativeCCZRun (cvqcPrivate7_V lam C) (cvqcPrivate7_D lam C) ambient) (hJobs : R.jobs = cvqcPrivate7_Jobs lam C)
    (pre : Str) (seed : Qubits (cvqcPrivate7_N lam C))
    (hOrders : R.orders = protocolDistillationOrderTable lam C pre.length (pre++List.ofFn seed))
    (j : Fin (cczRootJobIndices R.jobs).length) (n : CCZTreeNode (cvqcPrivate7_D lam C)) (i : Fin 14) (g : Fin 3) :
    R.originalCCZForestOrder j n i g =
      (originalForestTargetOrderTapeEquiv lam C seed).1 ((targetOriginalCCZRootEquiv R hJobs).symm j,n,i,g) := by
  let e := targetOriginalCCZRootEquiv R hJobs
  obtain ⟨a,rfl⟩ := e.surjective j
  change R.orders.getD (cczUseControlJob (firstNodeJob (R.rootAt (e a)).before n) i g) false = _
  rw [hOrders,e.symm_apply_apply]
  rw [originalForestCCZOrderJob_native R hJobs a n i g]
  exact (originalForestTargetOrderTapeEquiv_recorded lam C pre seed).1 (a,n,i,g)

private theorem cvqcPrivate7_uniformOrderFields {T A B F Y : Type} [Fintype T] [Fintype A] [Fintype B] [Fintype F]
    [AddCommMonoid Y] [Module ℂ Y] (E : T ≃ A × B × F) (read : A → B → F → Y) :
    (Fintype.card T : ℂ)⁻¹ • (∑ p : T, read (E p).1 (E p).2.1 (E p).2.2) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card B : ℂ)⁻¹ • ∑ b : B,
        (Fintype.card F : ℂ)⁻¹ • ∑ f : F, read a b f := by
  let outcome (p : A × B × F) := read p.1 p.2.1 p.2.2
  change (Fintype.card (T) : ℂ)⁻¹ • (∑ p : T, outcome (E p)) = _
  rw [E.sum_comp outcome,Fintype.card_congr E,Fintype.sum_prod_type,Fintype.card_prod,Fintype.card_prod]
  simp only [outcome,Nat.cast_mul,mul_inv_rev]
  rw [show (Fintype.card F : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹ * (Fintype.card A : ℂ)⁻¹ =
      (Fintype.card A : ℂ)⁻¹ * ((Fintype.card B : ℂ)⁻¹ * (Fintype.card F : ℂ)⁻¹) from by ac_rfl,
    ← smul_smul,Finset.smul_sum]
  refine congrArg ((_ : ℂ) • ·) (Finset.sum_congr rfl fun a _ => ?_)
  rw [Fintype.sum_prod_type,← smul_smul,Finset.smul_sum]

/-- The contiguous uniform tape gives the independent original node orders and target orders under any finite linear readout. -/
theorem originalForestTargetOrderTapeEquiv_average {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (lam : ℕ) (C : TargetCircuit) :
    let A := OriginalForestOrderControl lam C → Bool
    let B := cvqcPrivate7_TargetControl lam C → Bool
    let F := OriginalForestTargetOrderRest lam C → Bool
    let E := originalForestTargetOrderTapeEquiv lam C
    ∀ (read : A → B → F → Y),
      (Fintype.card (Qubits (cvqcPrivate7_N lam C)) : ℂ)⁻¹ • (∑ p : Qubits (cvqcPrivate7_N lam C), read (E p).1 (E p).2.1 (E p).2.2) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card B : ℂ)⁻¹ • ∑ b : B,
        (Fintype.card F : ℂ)⁻¹ • ∑ f : F, read a b f := by
  intro A B F E read
  exact cvqcPrivate7_uniformOrderFields E read

/-- The same mean separates the actual original node orders and target orders in the exact decoded coin table. -/
theorem originalForestTargetDecodedOrderFields_average {Y : Type} [AddCommMonoid Y] [Module ℂ Y]
    (lam : ℕ) (C : TargetCircuit) :
    let T := Fin (cvqcPrivate7_Jobs lam C).length → Bool
    let A := OriginalForestOrderControl lam C → Bool
    let B := cvqcPrivate7_TargetControl lam C → Bool
    let F := OriginalForestTargetOrderOtherJobs lam C → Bool
    let E := originalForestTargetDecodedOrderFields lam C
    ∀ (read : A → B → F → Y),
      (Fintype.card T : ℂ)⁻¹ • (∑ p : T, read (E p).1 (E p).2.1 (E p).2.2) =
      (Fintype.card A : ℂ)⁻¹ • ∑ a : A, (Fintype.card B : ℂ)⁻¹ • ∑ b : B,
        (Fintype.card F : ℂ)⁻¹ • ∑ f : F, read a b f := by
  intro T A B F E read
  exact cvqcPrivate7_uniformOrderFields E read

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalGraphFaultGeometry


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 11000

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical

noncomputable section

private abbrev cvqcPrivate8_Plans (v d bits : ℕ) (π : Equiv.Perm (Fin (3*7^v))) (jobs : List PreparationTreeKind) (tapes : List Str) :=
  preparationRosterPlans v d bits π jobs tapes
private abbrev cvqcPrivate8_Pauli (p : List MBQCCopyPlan) :=
  ∀ j, NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j) × NativeMeasuredWord (mbqcOriginalRosterGraphWidth p j)

variable {v d bits base ambient sourceRounds sourceRounds' gates reports : ℕ}
  {π π' : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys tapes' keys' : List Str}
  (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)
  (R' : FourRosterReplay v d bits base ambient sourceRounds' gates reports π' jobs tapes' keys')

/-- The same disclosed ordered selections identify the same original
physical copy for every retained leaf across private code and order tapes. -/
theorem originalRosterLeafCopyEmbedding_of_selection
    (hSelect : ∀ j, (R.originalRosterJobLeaves j).selected = (R'.originalRosterJobLeaves j).selected)
    (hGeo : (cvqcPrivate8_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate8_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (a : PreparationRosterLeaf d jobs) :
    mbqcOriginalRosterGeometryCopies hGeo (R.originalRosterLeafCopyEmbedding a) =
      R'.originalRosterLeafCopyEmbedding a := by
  let j := a.1
  let L := R.originalRosterJobLeaves j
  let L' := R'.originalRosterJobLeaves j
  let i := R.originalRosterSelectedIndex j a.2
  let i' := R'.originalRosterSelectedIndex j a.2
  have hFirst : L.first = L'.first :=
    (preparationRevealCopyOffset_eq v d bits π jobs tapes R.rows j.val).trans
      (preparationRevealCopyOffset_eq v d bits π' jobs tapes' R'.rows j.val).symm
  apply Fin.ext
  change L.first+L.selected[i] = L'.first+L'.selected[i']
  rw [hFirst]
  have hGet (s s' : List ℕ) (hs : s = s') (i : Fin s.length) (i' : Fin s'.length) (h : i.val = i'.val) :
      s[i] = s'[i'] := by
    subst s'
    obtain rfl := Fin.ext h
    rfl
  exact congrArg (L'.first + ·) (hGet L.selected L'.selected (hSelect j) i i' rfl)

/-- At a fixed code permutation, the selected original CCZ leaf carries
the same real graph plan for every private preparation order tape. -/
theorem originalRosterCCZLeafCopy_plan_of_code
    (hCode : π = π') (a : PreparationRosterLeaf d jobs) (hKind : jobs[a.1] = .ccz) :
    (cvqcPrivate8_Plans v d bits π jobs tapes).get (R.originalRosterLeafCopyEmbedding a) =
      (cvqcPrivate8_Plans v d bits π' jobs tapes').get (R'.originalRosterLeafCopyEmbedding a) := by
  subst π'
  let order := (preparationRunTapeFromWord jobs[a.1] d bits (tapes.get ⟨a.1.val,R.rows ▸ a.1.isLt⟩)).order
  let order' := (preparationRunTapeFromWord jobs[a.1] d bits (tapes'.get ⟨a.1.val,R'.rows ▸ a.1.isLt⟩)).order
  have hLocal (kind : PreparationTreeKind) (h : kind = .ccz) (left right : Bool) :
      fixedGateSlotCopyPlan (kind.preparationSlots v π left) none =
      fixedGateSlotCopyPlan (kind.preparationSlots v π right) none := by
    subst kind
    rfl
  exact (R.originalRosterLeafCopy_plan a).trans
    ((hLocal jobs[a.1] hKind order order').trans (R'.originalRosterLeafCopy_plan a).symm)

/-- A retained leaf is marked faulty by the same public graph record
throughout any private code and target-order fiber of its disclosure. -/
theorem originalRosterGraphRecordBad_geometry {K : ℕ}
    (hGeo : (cvqcPrivate8_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate8_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (hCopy : ∀ a, mbqcOriginalRosterGeometryCopies hGeo (R.originalRosterLeafCopyEmbedding a) =
      R'.originalRosterLeafCopyEmbedding a)
    (marks : Finset (Fin K)) (q : cvqcPrivate8_Pauli (cvqcPrivate8_Plans v d bits π jobs tapes)) :
    R.originalRosterGraphRecordBad marks q =
      R'.originalRosterGraphRecordBad marks (mbqcOriginalRosterGeometryPauli hGeo q) := by
  ext a
  simp only [originalRosterGraphRecordBad,Finset.mem_filter,Finset.mem_univ,true_and]
  let plans' := cvqcPrivate8_Plans v d bits π' jobs tapes'
  let badAt (i : Fin plans'.length) : Prop :=
    i ∈ mbqcTouchedCopies plans' marks ∨ ∃ j, mbqcOriginalRosterSiteFlip plans'
      (mbqcOriginalRosterGeometryPauli hGeo q) i j = true
  let i := R.originalRosterLeafCopyEmbedding a
  change _ ↔ badAt (R'.originalRosterLeafCopyEmbedding a)
  rw [← hCopy a]
  unfold badAt
  refine or_congr (mbqcTouchedCopies_geometry hGeo marks i).symm ?_
  let e := mbqcOriginalRosterGeometrySite hGeo i
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨e j,(mbqcOriginalRosterGeometry_siteFlip hGeo q i j).symm.trans hj⟩
  · rintro ⟨j,hj⟩
    obtain ⟨k,rfl⟩ := e.surjective j
    exact ⟨k,(mbqcOriginalRosterGeometry_siteFlip hGeo q i k).trans hj⟩

/-- The actual CCZ fault table in root and leaf order is common to
all private code and target-order refinements of the disclosed graph record. -/
theorem originalRosterGraphCCZFault_of_selection {K : ℕ}
    (hSelect : ∀ j, (R.originalRosterJobLeaves j).selected = (R'.originalRosterJobLeaves j).selected)
    (marks : Finset (Fin K)) (q : cvqcPrivate8_Pauli (cvqcPrivate8_Plans v d bits π jobs tapes)) :
    let hGeo := (preparationRosterPlans_geometry v d bits π jobs tapes R.rows).trans
      (preparationRosterPlans_geometry v d bits π' jobs tapes' R'.rows).symm
    R.originalRosterGraphCCZFault marks q =
      R'.originalRosterGraphCCZFault marks (mbqcOriginalRosterGeometryPauli hGeo q) := by
  intro hGeo
  have h := R.originalRosterGraphRecordBad_geometry R' hGeo
    (R.originalRosterLeafCopyEmbedding_of_selection R' hSelect hGeo) marks q
  funext i l
  unfold originalRosterGraphCCZFault
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,h]

/-- The physical real copies that feed the original CCZ leaves. -/
def originalRosterGraphCCZCopies : Set (Fin (cvqcPrivate8_Plans v d bits π jobs tapes).length) :=
  R.originalRosterLeafCopyEmbedding '' {a : PreparationRosterLeaf d jobs | jobs[a.1] = .ccz}

theorem originalRosterGraphCCZCopies_geometry
    (hSelect : ∀ j, (R.originalRosterJobLeaves j).selected = (R'.originalRosterJobLeaves j).selected)
    (h : (cvqcPrivate8_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate8_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (i : Fin (cvqcPrivate8_Plans v d bits π jobs tapes).length) :
    i ∈ R.originalRosterGraphCCZCopies ↔ mbqcOriginalRosterGeometryCopies h i ∈ R'.originalRosterGraphCCZCopies := by
  let E := mbqcOriginalRosterGeometryCopies h
  constructor
  · rintro ⟨leaf,hKind,rfl⟩
    exact ⟨leaf,hKind,(R.originalRosterLeafCopyEmbedding_of_selection R' hSelect h leaf).symm⟩
  · rintro ⟨leaf,hKind,hLeaf⟩
    exact ⟨leaf,hKind,E.injective ((R.originalRosterLeafCopyEmbedding_of_selection R' hSelect h leaf).trans hLeaf)⟩

/-- Every retained CCZ copy is a real copy with a plan determined by
the fixed code and its original disclosed position. -/
theorem originalRosterGraphCCZCopies_plan
    (hCode : π = π')
    (hSelect : ∀ j, (R.originalRosterJobLeaves j).selected = (R'.originalRosterJobLeaves j).selected)
    (h : (cvqcPrivate8_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate8_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (i : Fin (cvqcPrivate8_Plans v d bits π jobs tapes).length) (hi : i ∈ R.originalRosterGraphCCZCopies) :
    (cvqcPrivate8_Plans v d bits π jobs tapes)[i].shape.trapColor = none ∧
      (cvqcPrivate8_Plans v d bits π jobs tapes)[i] = (cvqcPrivate8_Plans v d bits π' jobs tapes')[mbqcOriginalRosterGeometryCopies h i] := by
  obtain ⟨leaf,hKind,rfl⟩ := hi
  have hCopy := R.originalRosterLeafCopyEmbedding_of_selection R' hSelect h leaf
  refine ⟨(congrArg (fun p : MBQCCopyPlan => p.shape.trapColor) (R.originalRosterLeafCopy_plan leaf)).trans rfl,?_⟩
  exact (R.originalRosterCCZLeafCopy_plan_of_code R' hCode leaf hKind).trans
    (congrArg (fun j : Fin (cvqcPrivate8_Plans v d bits π' jobs tapes').length => (cvqcPrivate8_Plans v d bits π' jobs tapes')[j]) hCopy.symm)

/-- Transporting the graph Pauli record and disclosed rows preserves
the original Four exceptional-copy ledger. -/
theorem originalRosterGraphFourFault_of_selection {K : ℕ}
    (hSelect : ∀ j, (R.originalRosterJobLeaves j).selected = (R'.originalRosterJobLeaves j).selected)
    (h : (cvqcPrivate8_Plans v d bits π jobs tapes).map MBQCCopyPlan.dimensions =
      (cvqcPrivate8_Plans v d bits π' jobs tapes').map MBQCCopyPlan.dimensions)
    (marks : Finset (Fin K)) (q : cvqcPrivate8_Pauli (cvqcPrivate8_Plans v d bits π jobs tapes)) :
    R.originalRosterGraphFourFault marks q =
      R'.originalRosterGraphFourFault marks (mbqcOriginalRosterGeometryPauli h q) := by
  have hBad := R.originalRosterGraphRecordBad_geometry R' h
    (R.originalRosterLeafCopyEmbedding_of_selection R' hSelect h) marks q
  funext i l
  unfold originalRosterGraphFourFault
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,hBad]

end

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolHonestStrictCCZ


set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open QSampVerif.NativeEvalProgram TriorthogonalCCZ TrapCode CCZInjection Distillation RealCompilerLayout
open TriorthogonalCCZ.CCZGlobalPreparationLayout
open scoped Classical

attribute [local irreducible] protocolScale Fintype.equivFin

/-- The original verifier's honest CCZ distillation and target
evaluation have their compiled sampling law after each strict Four path. -/
theorem protocolOriginalCCZHonestTail_of_strictForest {S : QFHEScheme} {b : ℕ}
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource} {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    {decode : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (hActor : ProtocolTargetHonestContinuationSpec M V beforeCCZ prior Pprep offset bank retained seed split tracks)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n), decode (evalProgram n g r E h) = rawEvalProgram n g r E h)
    (hFit : ProtocolSharedEvalFits V Pprep)
    (lam : ℕ) (C : TargetCircuit)
    (hPrep : (Pprep lam C).steps.length = front.rounds (commonInput lam C))
    (hClock : prior.rounds (commonInput lam C) = front.rounds (commonInput lam C)+1+protocolThroughCCZRounds lam C)
    (hNext : ∀ tape q, let x := commonInput lam C
      q.length < prior.rounds x → V.next (V.view x tape q) = prior.next (prior.view x tape q)) :
    ProtocolOriginalCCZHonestTail (V := V) (beforeCCZ := beforeCCZ) hFront physicalBase Pprep M lam C := by
  classical
  intro referenceTape x μ v depth bits boundary plans p N w start base jobs gates reports P short long bounds Q work shortWork
    tape past hTape hPast hPass F hg ref four tr carried ψ out decorated initial hTime hFour hPrefix _hWords hCarry sample
  let count := protocolCCZDistillationRounds lam C
  have hBegin : tr.length = beforeCCZ.rounds x := hTime.trans (hCCZ.2.2.2.1 lam C).symm
  have hDone : prior.rounds x = beforeCCZ.rounds x+count := by
    rw [hCCZ.2.2.2.1 lam C,hClock,protocolThroughCCZRounds]
    simp only [count,Nat.add_assoc]
  have hPastCut : front.rounds x ≤ past.length := by rw [hPast]; exact Nat.le_succ _
  have hPlans : protocolRosterPlansFromTape lam C boundary tape = plans :=
    protocolRosterPlansFromTape_eq_of_drop lam C w boundary tape referenceTape
      (hFront.sourceCoins_le_preparationOffset lam C referenceTape) hTape
  obtain ⟨R,hJobs,hHorizon,hOrders,hPerm,hRoster,hReplay⟩ := protocolOriginalCCZController_fromFour hFront hAuth hLayout
    hCCZ hCap hFrontCap lam C tape referenceTape past tr hDone (hNext tape)
    hPast hPass hPrefix hBegin hFour hPlans F
  let ambient := P.n
  let canonical : TargetAcceptedLayout v depth ambient lam C := F.targetAcceptedLayout (lam := lam) (C := C)
  obtain ⟨B,hB⟩ : ∃ B : TargetAcceptedLayout v depth ambient lam C, B = canonical := ⟨canonical,rfl⟩
  have hPermB : B.perm = flatTrapPermutation R.π := hB.symm ▸ hPerm
  have hRosterB : B.roster = R.roster := hB.symm ▸ hRoster
  let roots := Fin (cczRootJobIndices R.jobs).length
  let aux := R.originalCCZForestAux B hJobs
  let order := R.originalCCZForestOrder
  let leaf := R.originalCCZForestLeaf B hJobs
  let A := roots → CCZTreeNode depth → OriginalNodeRecords v
  let valid (raw : A) := R.OriginalForestReportsStrict split tracks aux order leaf raw
  let weight (raw : A) := R.originalForestReportWeight split tracks aux order leaf raw * bornWeight decorated
  have hOrderBank : R.orders = FourRosterReplay.secrets B.tapes := by
    rw [hB]
    exact hOrders
  have hGates : 195*(3*7^v) ≤ gates := (protocolCCZStaticSlots_fit lam C).1
  have hSyn : 36*(3*7^v) ≤ reports := (protocolCCZStaticSlots_fit lam C).2
  have hUse (s : Fin 10) : (cczUseReadWord s).length*(3*7^v) ≤ reports := by
    have hFitRead : (cczUseReadWord s).length ≤ 36 := (cczUseReadWord_bound s).trans (by decide)
    exact (Nat.mul_le_mul_right _ hFitRead).trans hSyn
  have hBell : 2*(3*7^v) ≤ reports := (Nat.mul_le_mul_right _ (by decide : 2 ≤ 36)).trans hSyn
  let embedding := R.literalRenderForestReports (NativeCCZRun.originalNodeReportEmbedding hUse hSyn hBell)
  let e : Fin R.horizon ≃ Fin count := finCongr hHorizon
  let render : A ↪ (Fin count → Qubits reports) := embedding.trans (Equiv.arrowCongr e (Equiv.refl _)).toEmbedding
  have hData : B.MatchesFourData bits base start (protocolPrivatePermutation lam C boundary tape)
      (protocolPreparationRunTapes lam C boundary tape) (protocolCCZRecordedKeys S V lam C boundary tape past p) :=
    B.matchesFourData_of_eq F hB
  obtain ⟨history,hHistory,hProduct⟩ := targetOriginalFour_decorated_output B F hData four hg ref
  have hController (q : Transcript) (hq : tr <+: q) :
      prior.output (prior.view x tape q) = (R.stateAt split tracks tr.length (V.msgBound x) q).map (fun _ => []) ∧
      ∀ h : q.length-tr.length < R.horizon, V.next (V.view x tape q) =
        ((R.stateAt split tracks tr.length (V.msgBound x) q).map
          (R.command split tracks (q.length-tr.length) gates reports h)).getD [] := by
    rw [hBegin]
    exact (hReplay q hq).2.2
  let _ : Fintype (OriginalNodeRecords v) := Fintype.ofFinite _
  let _ : Fintype A := Pi.instFintype
  apply runFrom_originalCCZThenTarget_byEmbeddedReports M (front := front) Pprep hActor hDecoder lam C tape tr
    hPrep hClock hTime decorated carried render valid weight hCarry _ _ sample
  · intro raw hValid
    obtain ⟨member,model,trace,record,hRaw,hChildren,hMatch,hInitial,hFinal,hAdvance,hCommands,hFold⟩ :=
      R.originalCCZStrictWord_fromRaw B hJobs hRosterB split tracks hGates hUse hSyn hBell raw hValid
    let result := (List.ofFn record).foldl sharedEvalCoreStep decorated
    have hTarget (q : Transcript) (hq : tr <+: q) (hLen : q.length = tr.length+count)
        (hAccept : prior.output (prior.view x tape q) = some [])
        (hState : R.stateAt split tracks tr.length (V.msgBound x) q = some (trace R.horizon)) :
        OriginalTargetCoreInput V beforeCCZ prior offset bank retained seed split tracks lam C tape q result ∧
          bornWeight result = weight raw := by
      have hQlen : q.length = prior.rounds x := hLen.trans ((congrArg (·+count) hBegin).trans hDone.symm)
      have hQbank := (hReplay q hq).1
      rw [hBegin] at hState
      apply originalTargetCoreInput_fromCompletedCCZ hFront hAuth hLayout hCCZ hCap hFrontCap hContext hSeed
        lam C tape referenceTape past q hClock hQlen (congrArg Option.isSome hAccept) (hPrefix.trans hq) hPastCut hPlans
        F R hJobs (trace R.horizon) hOrders hQbank hState result (bornWeight result = weight raw)
      intro D hDepth pads resource support hChart _ _ hZero hFrozen hWithin hSupport
      have hSameChart : D = B := hChart.trans hB.symm
      clear hChart
      subst D
      have hSecret (i : TargetCCZIndex lam C) :
          targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) (protocolDistillationOrderTable lam C boundary tape) =
            targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val) R.orders :=
        congrArg (targetCCZSecretOrder (targetInstructionRosterBase lam C i.val.val)) hOrders.symm
      have hPhysical := targetOriginalCCZForest_onLedger B F.slots R hJobs hDepth (trace R.horizon) hPermB hRosterB hOrderBank
        _ pads resource support hZero hFrozen hSecret hSupport hWithin
        raw member split tracks model hValid hMatch hChildren hRaw hFinal decorated history hHistory hProduct
      exact (congrArg (fun φ : QState ambient =>
        TargetInitializedJoint B.place resource support R.π pads φ ∧ bornWeight φ = weight raw) (hFold decorated)).mpr hPhysical
    let row := record ∘ e.symm
    have hBranch := originalCCZLiteralReport_branch (offset := offset) (bank := bank) (retained := retained) (seed := seed)
      (beforeCCZ := beforeCCZ) hFit lam C tape tr R hHorizon hController (embedding raw) trace record decorated (weight raw)
      hInitial hAdvance hCommands hTarget
    exact ⟨row,hBranch⟩
  · have hMass := R.originalForestReportWeight_strict_total split tracks aux order leaf
    calc
      (∑ raw : A, if valid raw then weight raw else 0) =
          (∑ raw : A, if valid raw then R.originalForestReportWeight split tracks aux order leaf raw else 0) *
            bornWeight decorated := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl (fun raw _ => ?_)
        by_cases h : valid raw
        · simp only [if_pos h,weight]
        · simp only [if_neg h,zero_mul]
      _ = bornWeight decorated := (congrArg (fun s : ℝ => s * bornWeight decorated) hMass).trans (one_mul _)

end QSampVerif.HNTest.NativeMeasurement

end


