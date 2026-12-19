-- Prove2me | Definitions.hex_5b.hex_1a.Def_CVQC_ProtocolRetainedFourReadout
-- name    : CVQC_ProtocolRetainedFourReadout
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T06:56:48.834909+00:00
-- url     : https://prove2.me/theorems/5b1ace37-bae9-513e-b7b5-4bf2425644a7
-- title:
--   Original retained Four readout
-- statement:
--   The equality of the literal target readout from two accepted Four histories with the same retained physical banks.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolRetainedCCZTargetEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRetainedCCZTargetEffect.lean), [Lem_QSampVerif_ProtocolNativeRetainedFourReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeRetainedFourReadout.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolRetainedCCZTargetEffect.lean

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


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolRetainedCCZTargetEffect


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 17000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode TriorthogonalCCZ
open NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] protocolScale

/-- The original Section 10 callbacks on extensions of an accepted
decoration transcript. -/
def OriginalRetainedCCZReplay {v depth ambient : ℕ} (R : NativeCCZRun v depth ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (V prior : ClassicalVerifier) (bank retained : Str → Str) (lam : ℕ) (C : TargetCircuit)
    (start : ℕ) (tape : Str) (past : Transcript) : Prop :=
  ∀ tr : Transcript, past <+: tr →
    let x := commonInput lam C
    let view := V.view x tape tr
    let current := R.stateAt split tracks start (V.msgBound x) tr
    bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
    retained view = encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
    prior.output (prior.view x tape tr) = current.map (fun _ => []) ∧
    ∀ h : tr.length-start < R.horizon, V.next view = (current.map (R.command split tracks (tr.length-start)
      (protocolFourGateSlots lam C) (protocolFourReportSlots lam C) h)).getD []

/-- Starting at two accepted original decoration histories, the literal
CCZ replay and target readout depend on the retained Four pads and
original CCZ leaf pads. All future raw replies remain shared. -/
theorem protocolNativeCCZTargetEffect_eq_of_retainedFourBank
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (left right : Transcript)
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let ambient := (Pprep lam C).n
    let start := beforeCCZ.rounds x
    let go := prior.rounds x
    let count := (targetReadRounds lam C).length
    let width := (compiledTargetCircuit lam C).outW.length
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := nativeOutputWord width (V.output (V.view x tape tr))
    ∀ (L M : TargetAcceptedLayout v depth ambient lam C) (R T : NativeCCZRun v depth ambient)
      (_hJobsR : R.jobs = protocolPreparationJobs lam C) (_hJobsT : T.jobs = protocolPreparationJobs lam C),
      L.RetainedFourBankEq M →
      L.perm = flatTrapPermutation R.π → M.perm = flatTrapPermutation T.π →
      L.roster = R.roster → M.roster = T.roster →
      R.orders = protocolDistillationOrderTable lam C (offset x).length leftTape →
      T.orders = protocolDistillationOrderTable lam C (offset x).length rightTape →
      R.orders = T.orders → offset x = unary (offset x).length →
      left.length = start → right.length = start → go = start+R.horizon →
      OriginalRetainedCCZReplay R split tracks V prior bank retained lam C start leftTape left →
      OriginalRetainedCCZReplay T split tracks V prior bank retained lam C start rightTape right →
      nativeAcceptedOutput P (next leftTape) (out leftTape) start (R.horizon+count) left =
        nativeAcceptedOutput P (next rightTape) (out rightTape) start (R.horizon+count) right := by
  intro x μ v depth ambient start go count width next out L M R T hJobsR hJobsT
    hBank hPermL hPermR hRosterL hRosterR hOrderL hOrderR hOrder hOffset hLenL hLenR hGo hReplayL hReplayR
  have hRun : R.RetainedKeysEq T := hBank.cczRun R T hJobsR hJobsT hPermL hPermR hRosterL hRosterR hOrder
  have hDepth : 0 < depth := by
    have hμ : 0 < μ := by dsimp only [μ]; unfold protocolScale; omega
    have hPos : 0 < μ^3 := pow_pos hμ _
    apply Nat.clog_pos (by decide)
    omega
  obtain ⟨padsL,hSeedL,hPadsL⟩ := L.targetSeed_fromRetainedZeroPads V prior hContext hSeed lam C
  obtain ⟨padsR,hSeedR,hPadsR⟩ := M.targetSeed_fromRetainedZeroPads V prior hContext hSeed lam C
  have hPads := hBank.initialZeroPads padsL padsR hPadsL hPadsR
  let cap := V.msgBound x
  let leftState := R.stateAt split tracks start cap
  let rightState := T.stateAt split tracks start cap
  have hLen (tail : Transcript) : (left++tail).length = (right++tail).length := by
    simp only [List.length_append,hLenL,hLenR]
  have hRaw (tail : Transcript) (j : ℕ) (hj : start ≤ j) :
      ((left++tail).getD j ([],[])).2.take cap = ((right++tail).getD j ([],[])).2.take cap := by
    simp only [List.getD_eq_getElem?_getD,List.getElem?_append_right (hLenL.symm ▸ hj),
      List.getElem?_append_right (hLenR.symm ▸ hj),hLenL,hLenR]
  have hCompare (tail : Transcript) :=
    protocolOriginalCCZController_retainedSuffix R T hRun split tracks V prior retained lam C start leftTape
      rightTape (left++tail) (right++tail) (hLen tail) (hRaw tail)
      (hReplayL _ (List.prefix_append _ _)).2.1 (hReplayR _ (List.prefix_append _ _)).2.1
      (hReplayL _ (List.prefix_append _ _)).2.2.1 (hReplayR _ (List.prefix_append _ _)).2.2.1
      (hReplayL _ (List.prefix_append _ _)).2.2.2 (hReplayR _ (List.prefix_append _ _)).2.2.2
  have hNext (tail : Transcript) (ht : tail.length < R.horizon) :
      next leftTape (left++tail) = next rightTape (right++tail) := by
    have hClock : (left++tail).length-start < R.horizon := by
      rwa [List.length_append,hLenL,Nat.add_sub_cancel_left]
    exact congrArg (fun m : Str => m.take cap) ((hCompare tail).2.2.2 hClock)
  have hOrders : (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length leftTape) i.2) =
      (fun i : TargetCCZIndex lam C × Fin 3 => targetCCZSecretOrder
      (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length rightTape) i.2) := by
    rw [← hOrderL,← hOrderR,hOrder]
  have hPrior (tape : Str) (tr : Transcript) (h : (out tape tr).isSome = true) :
      (prior.output (prior.view x tape (tr.take go))).isSome = true := by
    apply hAcceptPrior tape tr
    cases he : V.output (V.view x tape tr) with
    | none => simp [out,he,nativeOutputWord] at h
    | some w => rfl
  apply LinearMap.ext
  intro ρ
  funext z
  apply nativeAcceptedOutput_eq_of_sharedPrefix P (next leftTape) (next rightTape) (out leftTape) (out rightTape)
    start R.horizon count left right z hNext _ ρ
  intro tail hTail σ
  rw [← hGo]
  let l := left++tail
  let r := right++tail
  have hl : l.length = go := by simp only [l,List.length_append,hLenL,hTail,hGo]
  have hr : r.length = go := (hLen tail).symm.trans hl
  have hCur : leftState l = rightState r := (hCompare tail).1
  have hOutL := (hReplayL l (List.prefix_append _ _)).2.2.1
  have hOutR := (hReplayR r (List.prefix_append _ _)).2.2.1
  cases hState : leftState l with
  | none =>
    have hStateR : rightState r = none := hCur.symm.trans hState
    have hRejectL : prior.output (prior.view x leftTape l) = none := hOutL.trans (congrArg (Option.map fun _ => []) hState)
    have hRejectR : prior.output (prior.view x rightTape r) = none := hOutR.trans (congrArg (Option.map fun _ => []) hStateR)
    have hZeroL := nativeAcceptedOutput_zero_of_prior_reject P (next leftTape) (out leftTape)
      prior x leftTape go count l hl hRejectL (hPrior leftTape)
    have hZeroR := nativeAcceptedOutput_zero_of_prior_reject P (next rightTape) (out rightTape)
      prior x rightTape go count r hr hRejectR (hPrior rightTape)
    change nativeAcceptedOutput P (next leftTape) (out leftTape) go count l σ z =
      nativeAcceptedOutput P (next rightTape) (out rightTape) go count r σ z
    rw [hZeroL,hZeroR]
  | some s =>
    have hStateR : rightState r = some s := hCur.symm.trans hState
    have hChart := L.selectedPhysicalInput_eq_of_place M R T hJobsR hJobsT hDepth s s hBank.place hRosterL hRosterR (fun _ => rfl)
    have hViewL (tr : Transcript) (ht : l <+: tr) :
        let view := V.view x leftTape tr
        (prior.output (prior.view x leftTape (tr.take go))).isSome = true ∧
        leftState tr = some s ∧ retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows L.place padsL) := by
      intro view
      have hTake : tr.take go = l := by rw [← hl,← List.prefix_iff_eq_take.mp ht]
      have hAt := (R.stateAt_take_completed split tracks start cap go tr hGo.ge (hl.symm.le.trans ht.length_le)).symm
      change leftState tr = leftState (tr.take go) at hAt
      have hNow : leftState tr = some s := hAt.trans ((congrArg leftState hTake).trans hState)
      obtain ⟨hAtBank,hRet,_,_⟩ := hReplayL tr ((List.prefix_append left tail).trans ht)
      have hAcc : prior.output (prior.view x leftTape l) = some [] :=
        hOutL.trans (congrArg (Option.map fun _ => []) hState)
      exact ⟨by rw [hTake,hAcc]; rfl,hNow,
        hRet.trans (congrArg (fun a => encOpt (a.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))) hNow),
        hAtBank,hSeedL leftTape tr (by rwa [hPermL,hRosterL])⟩
    have hViewR (tr : Transcript) (ht : r <+: tr) :
        let view := V.view x rightTape tr
        (prior.output (prior.view x rightTape (tr.take go))).isSome = true ∧
        rightState tr = some s ∧ retained view = encOpt (some s.verifierState.code) ∧
        bank view = tup [wireList (List.ofFn (flatTrapPermutation T.π)),tup T.roster] ∧
        seed view = tup ((targetInitialLiveGeometry v depth lam C).rows M.place padsL) := by
      intro view
      have hTake : tr.take go = r := by rw [← hr,← List.prefix_iff_eq_take.mp ht]
      have hCompleted : start+T.horizon ≤ go := by rw [← hRun.horizon,← hGo]
      have hAt := (T.stateAt_take_completed split tracks start cap go tr hCompleted (hr.symm.le.trans ht.length_le)).symm
      change rightState tr = rightState (tr.take go) at hAt
      have hNow : rightState tr = some s := hAt.trans ((congrArg rightState hTake).trans hStateR)
      obtain ⟨hAtBank,hRet,_,_⟩ := hReplayR tr ((List.prefix_append right tail).trans ht)
      have hAcc : prior.output (prior.view x rightTape r) = some [] :=
        hOutR.trans (congrArg (Option.map fun _ => []) hStateR)
      exact ⟨by rw [hTake,hAcc]; rfl,hNow,
        hRet.trans (congrArg (fun a => encOpt (a.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))) hNow),
        hAtBank,hPads ▸ hSeedR rightTape tr (by rwa [hPermR,hRosterR])⟩
    let e := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let answer := e.symm z
    have hRawEq := protocolNativeLiteralTargetReadout_eq_of_retainedFourBank V beforeCCZ prior Pprep hContext hSeed
      split tracks hRuntime lam C hOut P leftTape rightTape l r σ answer L M R T hJobsR hJobsT hDepth s
      padsL hBank hRun hPermL hPermR hRosterL hRosterR hChart hOrders hl hr hOffset hViewL hViewR
    have hDecL := targetNativeAcceptedOutput_compiled_decode lam C P (next leftTape)
      (fun tr => V.output (V.view x leftTape tr)) go count l σ answer
    have hDecR := targetNativeAcceptedOutput_compiled_decode lam C P (next rightTape)
      (fun tr => V.output (V.view x rightTape tr)) go count r σ answer
    change nativeAcceptedOutput P (next leftTape) (out leftTape) go count l σ z =
      nativeAcceptedOutput P (next rightTape) (out rightTape) go count r σ z
    have hDec : e answer = z := e.apply_symm_apply z
    change nativeAcceptedOutput P (next leftTape) (out leftTape) go count l σ (e answer) = _ at hDecL
    change nativeAcceptedOutput P (next rightTape) (out rightTape) go count r σ (e answer) = _ at hDecR
    rw [hDec] at hDecL hDecR
    exact hDecL.trans (hRawEq.trans hDecR.symm)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeRetainedFourReadout


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout TriorthogonalCCZ TrapCode
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolRosterPlansFromTape protocolPreparationFrontSetup protocolCCZRecordedKeys


/-- The literal final verifier output from an arbitrary original cut,
decoded in the compiled target wire order. -/
noncomputable def protocolNativeRetainedFourOutput (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (P : Prover) (clock : ℕ) (tape : Str) (tr : Transcript) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Qubits (compiledTargetCircuit lam C).outW.length → ℂ) :=
  let x := commonInput lam C
  let width := (compiledTargetCircuit lam C).outW.length
  let next (q : Transcript) := (V.next (V.view x tape q)).take (V.msgBound x)
  let out (q : Transcript) := (V.output (V.view x tape q)).bind (fun s => nativeOutputWord width (some s))
  nativeAcceptedOutput P next out clock (V.rounds x-clock) tr

/-- The literal paired post-Four verdict and readout law in the
original verifier's physical keys and absolute clocks. -/
def ProtocolNativeRetainedFourReadoutSpec (S : QFHEScheme) (b : ℕ)
    (front beforeCCZ prior V : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (suffix offset physicalBase fourContext bounds : Str → Str) (family : ℕ → TargetCircuit → PublicSource)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (leftTape rightTape : Str)
    (disclosedL disclosedR left right : Transcript) : Prop :=
    let x := commonInput lam C
    let μ := protocolScale lam C.encode.length
    let v := Nat.clog 3 (μ^3)
    let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
    let bits := protocolCoinPrecision μ
    let boundary := (offset x).length
    let base := (physicalBase x).length
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let jobs := protocolPreparationJobs lam C
    let cut := front.rounds x
    let four := protocolFourDistillationRounds lam C
    let endFour := cut+1+four
    let _endDecoration := beforeCCZ.rounds x
    let finish := prior.rounds x
    let count := (targetReadRounds lam C).length
    let p (tape : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C boundary tape)
    let sourceRounds (tape : Str) := 2*rspAttemptCount (p tape).calibration (p tape).modes.length (p tape).defect+1
    let perm (tape : Str) := protocolPrivatePermutation lam C boundary tape
    let tapes (tape : Str) := protocolPreparationRunTapes lam C boundary tape
    let keys (tape : Str) (tr : Transcript) := protocolCCZRecordedKeys S V lam C boundary tape tr (p tape)
    ∀ (L : FourRosterReplay v depth bits base ambient (sourceRounds leftTape) gates reports
        (perm leftTape) jobs (tapes leftTape) (keys leftTape disclosedL))
      (R : FourRosterReplay v depth bits base ambient (sourceRounds rightTape) gates reports
        (perm rightTape) jobs (tapes rightTape) (keys rightTape disclosedR)),
      (L.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq R.targetAcceptedLayout →
      protocolDistillationOrderTable lam C boundary leftTape = protocolDistillationOrderTable lam C boundary rightTape →
      finish = cut+1+protocolThroughCCZRounds lam C → V.rounds x = finish+count →
      bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
      disclosedL.length = cut+1 → disclosedR.length = cut+1 →
      disclosedL <+: left → disclosedR <+: right →
      left.length = endFour → right.length = endFour →
      (front.output (front.view x leftTape (disclosedL.take cut))).isSome = true →
      (front.output (front.view x rightTape (disclosedR.take cut))).isSome = true →
      (∀ tr, left <+: tr → fourContext (beforeCCZ.view x leftTape tr) = FourRosterReplay.contextWord
        v depth bits base (sourceRounds leftTape) (perm leftTape) jobs (tapes leftTape) (keys leftTape disclosedL)) →
      (∀ tr, right <+: tr → fourContext (beforeCCZ.view x rightTape tr) = FourRosterReplay.contextWord
        v depth bits base (sourceRounds rightTape) (perm rightTape) jobs (tapes rightTape) (keys rightTape disclosedR)) →
      (∀ i : Fin (FourRosterReplay.rounds jobs depth),
        L.literalVerdicts (front := front) (V := beforeCCZ) x left i.val = true) →
      (∀ i : Fin (FourRosterReplay.rounds jobs depth),
        R.literalVerdicts (front := front) (V := beforeCCZ) x right i.val = true) →
      protocolNativeRetainedFourOutput V lam C P endFour leftTape left =
        protocolNativeRetainedFourOutput V lam C P endFour rightTape right

/-- The original readout after a passing Four window is a function of
the retained Four roots, the original CCZ leaves and the shared physical
placement. The two already completed histories may differ. Each later
decoration and CCZ command and the final target guard uses its original
verifier view. -/
theorem protocolNativeRetainedFourReadout
    {S : QFHEScheme} {b : ℕ} {front beforeCCZ prior V : ClassicalVerifier}
    {Pprep : ℕ → TargetCircuit → Prover}
    {suffix setup offset config encodeSource geometry physicalBase bank retained context seed : Str → Str}
    {fourContext bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {family : ℕ → TargetCircuit → PublicSource}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config encodeSource family)
    (hAuth : ProtocolAuthenticatedHandoffSpec S config geometry offset physicalBase bank)
    (hLayout : ProtocolNativePreparationLayoutSpec Pprep offset geometry physicalBase)
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCap : V.msgBound = prior.msgBound) (hFrontCap : prior.msgBound = front.msgBound)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (hCB : ProtocolFourTypedCallbacks front fourContext bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks fourContext bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute beforeCCZ send terminalSend)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (P : Prover)
    (leftTape rightTape : Str) (disclosedL disclosedR left right : Transcript)
    (hNextPrior : ∀ tape tr, let x := commonInput lam C
      tr.length < prior.rounds x → V.next (V.view x tape tr) = prior.next (prior.view x tape tr))
    (hAcceptPrior : ∀ tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (prior.output (prior.view x tape (tr.take (prior.rounds x)))).isSome = true) :
    ProtocolNativeRetainedFourReadoutSpec S b front beforeCCZ prior V Pprep suffix offset physicalBase
      fourContext bounds family lam C P leftTape rightTape disclosedL disclosedR left right := by
  unfold ProtocolNativeRetainedFourReadoutSpec
  intro x μ v depth bits boundary base ambient gates reports jobs cut four endFour endDecoration finish count
    p sourceRounds perm tapes keys L R hBank hOrder hFinish hOutputClock hBounds hGates hDisclosureL hDisclosureR
    hPrefixL hPrefixR hLenL hLenR hFrontL hFrontR hFourCtxL hFourCtxR hGoodL hGoodR
  let width := (compiledTargetCircuit lam C).outW.length
  let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind (fun s => nativeOutputWord width (some s))
  change nativeAcceptedOutput P (next leftTape) (out leftTape) endFour (V.rounds x-endFour) left =
    nativeAcceptedOutput P (next rightTape) (out rightTape) endFour (V.rounds x-endFour) right
  let decorate := protocolGadgetTerminalRounds lam C
  let ccz := protocolCCZDistillationRounds lam C
  have hOffset : offset x = unary boundary := by
    have he := (hFront lam C leftTape).2.2.2.2.1
    change offset x = unary _ at he
    have hn := congrArg List.length he
    rw [unary,List.length_replicate] at hn
    exact he.trans (congrArg unary hn.symm)
  have hFour : FourRosterReplay.rounds jobs depth = four := FourRosterReplay.original_rounds lam C
  have hDecoration : endDecoration = endFour+decorate := by
    have he := hCCZ.2.2.2.1 lam C
    change endDecoration = cut+1+(four+decorate) at he
    exact he.trans (Nat.add_assoc _ _ _).symm
  have hCCZClock : finish = endDecoration+ccz := by
    change finish = cut+1+((four+decorate)+ccz) at hFinish
    change endDecoration = (cut+1+four)+decorate at hDecoration
    rw [hFinish,hDecoration]
    omega
  have hClock : V.rounds x-endFour = decorate+(ccz+count) := by
    rw [hOutputClock,hCCZClock,hDecoration]
    omega
  have hTakeL : left.take cut = disclosedL.take cut := by
    obtain ⟨tail,rfl⟩ := hPrefixL
    exact List.take_append_of_le_length (by rw [hDisclosureL]; omega)
  have hTakeR : right.take cut = disclosedR.take cut := by
    obtain ⟨tail,rfl⟩ := hPrefixR
    exact List.take_append_of_le_length (by rw [hDisclosureR]; omega)
  obtain ⟨hAcceptL,hDecorateL⟩ := L.literalDecorationPath hCB hState hRoute hTerminal hTerminalRoute lam C leftTape left
    hLenL hFour (hTakeL.symm ▸ hFrontL) hFourCtxL hBounds hGates hGoodL
  obtain ⟨hAcceptR,hDecorateR⟩ := R.literalDecorationPath hCB hState hRoute hTerminal hTerminalRoute lam C rightTape right
    hLenR hFour (hTakeR.symm ▸ hFrontR) hFourCtxR hBounds hGates hGoodR
  have hPlace : L.originalWirePlacement = R.originalWirePlacement := hBank.place
  have hNext (tail : Transcript) (ht : tail.length < decorate) :
      next leftTape (left++tail) = next rightTape (right++tail) := by
    have hl : (left++tail).length < endDecoration := by rw [List.length_append,hLenL,hDecoration]; omega
    have hr : (right++tail).length < endDecoration := by rw [List.length_append,hLenR,hDecoration]; omega
    have hf : endDecoration ≤ finish := by rw [hCCZClock]; omega
    unfold next
    rw [hNextPrior leftTape _ (hl.trans_le hf),hNextPrior rightTape _ (hr.trans_le hf),
      hCCZ.2.2.2.2.1 x leftTape _ hl,hCCZ.2.2.2.2.1 x rightTape _ hr,
      hDecorateL tail ht,hDecorateR tail ht,L.gadgetTerminalProgram_eq_of_survivorWires R hPlace]
  have hDecode (o : Option Str) : o.bind (fun s => nativeOutputWord width (some s)) = nativeOutputWord width o := by
    cases o <;> rfl
  rw [hClock]
  apply LinearMap.ext
  intro ρ
  funext z
  apply nativeAcceptedOutput_eq_of_sharedPrefix P (next leftTape) (next rightTape) (out leftTape) (out rightTape)
    endFour decorate (ccz+count) left right z hNext _ ρ
  intro tail ht σ
  have hl : (left++tail).length = endDecoration := by rw [List.length_append,hLenL,ht,hDecoration]
  have hr : (right++tail).length = endDecoration := by rw [List.length_append,hLenR,ht,hDecoration]
  obtain ⟨A,hJobsA,hHorizonA,hOrdersA,hPermA,hRosterA,hReplayA⟩ := protocolOriginalCCZController_fromFour hFront hAuth hLayout
    hCCZ hCap hFrontCap lam C leftTape leftTape disclosedL (left++tail) hCCZClock (hNextPrior leftTape)
    hDisclosureL hFrontL (hPrefixL.trans (List.prefix_append _ _)) hl (hAcceptL tail ht) rfl L
  obtain ⟨B,hJobsB,hHorizonB,hOrdersB,hPermB,hRosterB,hReplayB⟩ := protocolOriginalCCZController_fromFour hFront hAuth hLayout
    hCCZ hCap hFrontCap lam C rightTape rightTape disclosedR (right++tail) hCCZClock (hNextPrior rightTape)
    hDisclosureR hFrontR (hPrefixR.trans (List.prefix_append _ _)) hr (hAcceptR tail ht) rfl R
  have hOrders : A.orders = B.orders := hOrdersA.trans (hOrder.trans hOrdersB.symm)
  have hg : finish = endDecoration+A.horizon := by rw [hHorizonA]; exact hCCZClock
  have hEq := protocolNativeCCZTargetEffect_eq_of_retainedFourBank V beforeCCZ prior Pprep hContext hSeed split tracks
    hRuntime lam C hOut P leftTape rightTape (left++tail) (right++tail) hAcceptPrior L.targetAcceptedLayout
    R.targetAcceptedLayout A B hJobsA hJobsB hBank hPermA hPermB hRosterA hRosterB hOrdersA hOrdersB hOrders
    hOffset hl hr hg hReplayA hReplayB
  rw [hHorizonA] at hEq
  rw [← hDecoration]
  have hd (tape : Str) : out tape = fun tr => nativeOutputWord width (V.output (V.view x tape tr)) :=
    funext fun tr => hDecode (V.output (V.view x tape tr))
  rw [hd leftTape,hd rightTape]
  exact congrFun (congrArg (fun F => F σ) hEq) z

end QSampVerif.HNTest.NativeMeasurement

end


