-- Prove2me | Definitions.hex_8b.hex_e0.Def_CVQC_Protocol_b3b7efe3e3
-- name    : CVQC_Protocol_b3b7efe3e3
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T07:06:00.652387+00:00
-- url     : https://prove2.me/theorems/8be0f6c3-6cf9-5835-9950-9a248b24af1f
-- title:
--   Original guarded readout and clean target
-- statement:
--   The original chronological and linear readouts, decoration and CCZ cut rules, and the clean forest target readout.
--
--   Formal source modules: [Lem_QSampVerif_ProtocolNativeOriginalCCZTargetCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalCCZTargetCut.lean), [Lem_QSampVerif_ProtocolNativeOriginalCCZNodeReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalCCZNodeReadout.lean), [Lem_QSampVerif_ProtocolNativeOriginalCCZLinearReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalCCZLinearReadout.lean), [Lem_QSampVerif_ProtocolNativeOriginalCCZLinearMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalCCZLinearMass.lean), [Lem_QSampVerif_ProtocolNativeOriginalFourDecorationCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFourDecorationCut.lean), [Lem_QSampVerif_ProtocolNativeOriginalFourCCZInputCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFourCCZInputCut.lean), [Lem_QSampVerif_ProtocolNativeOriginalCCZToTargetReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalCCZToTargetReadout.lean), [Lem_QSampVerif_ProtocolNativeOriginalFourPassesReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFourPassesReadout.lean), [Lem_QSampVerif_ProtocolNativeOriginalFourPublicDecoration](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalFourPublicDecoration.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeOriginalCCZTargetCut.lean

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

import Definitions.hex_5b.hex_1a.Def_CVQC_ProtocolRetainedFourReadout


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZTargetCut


set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 10200
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix MatrixOrder

attribute [local irreducible] protocolScale

/-- The original Section 10 physical response schedule hands its
accepted density and the same complete raw transcript to the
compiled target reader. The guard is the already authenticated
original CCZ controller state. -/
theorem protocolNativeRetainedFourOutput_cczTargetCut
    (beforeCCZ prior V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript)
    {v d ambient : ℕ} (R : NativeCCZRun v d ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    let x := commonInput lam C
    let begin := beforeCCZ.rounds x
    let count := protocolCCZDistillationRounds lam C
    let stop := prior.rounds x
    let remaining := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let state (tr : Transcript) := R.stateAt split tracks begin (V.msgBound x) tr
    let record (a : Path P begin count) := adaptiveResourceHistory P next begin count a history
    let outer (a : Path P begin count) := adaptivePathKraus P next begin count a history
    history.length = begin → stop = begin+count → V.rounds x = stop+remaining →
    (∀ tr, history <+: tr → prior.output (prior.view x tape tr) = (state tr).map (fun _ => [])) →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take stop))).isSome = true) →
    (∀ ρ, protocolNativeRetainedFourOutput V lam C P begin tape history ρ =
      ∑ a : Path P begin count, if (state (record a)).isSome then
        protocolNativeRetainedFourOutput V lam C P stop tape (record a) (outer a * ρ * (outer a)ᴴ)
      else 0) ∧
    (∑ a : Path P begin count, if (state (record a)).isSome then (outer a)ᴴ * outer a else 0) ≤ 1 := by
  intro x begin count stop remaining next state record outer hHistory hStop hTarget hState hAccept
  let admit (tr : Transcript) := (state tr).isSome
  let output (tr : Transcript) := (V.output (V.view x tape tr)).bind
    (fun z => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some z))
  have hRounds : V.rounds x-begin = count+(V.rounds x-stop) := by omega
  have hRejected (a : Path P begin count) :
      admit (record a) = false → ∀ tr, record a <+: tr → output tr = none := by
    intro hFail tr hPrefix
    have hAt : (record a).length = stop :=
      (adaptiveResourceHistory_length P next begin count a history).trans
        ((congrArg (·+count) hHistory).trans hStop.symm)
    have hPrefixHistory : history <+: record a := List.prefix_append _ _
    have hTake : tr.take stop = record a := by
      obtain ⟨rest,rfl⟩ := hPrefix
      rw [← hAt,List.take_append_length]
    have hNone : prior.output (prior.view x tape (record a)) = none := by
      rw [hState (record a) hPrefixHistory]
      have hs : state (record a) = none := by
        change (state (record a)).isSome = false at hFail
        cases e : state (record a) with
        | none => rfl
        | some k => exact Bool.noConfusion ((congrArg Option.isSome e).symm.trans hFail)
      rw [hs]
      rfl
    cases hRaw : V.output (V.view x tape tr) with
    | none => simp only [output,hRaw,Option.bind_none]
    | some z =>
      have hOk : (V.output (V.view x tape tr)).isSome = true := by rw [hRaw]; rfl
      have hContr := hAccept tr hOk
      rw [hTake,hNone] at hContr
      exact Bool.noConfusion hContr
  refine ⟨?_,adaptiveResourceCut_jointKraus P next admit begin count history⟩
  intro ρ
  funext w
  change nativeAcceptedOutput P next output begin (V.rounds x-begin) history ρ w = _
  rw [hRounds,nativeAcceptedOutput_resourceCut P next output admit begin count (V.rounds x-stop) history hRejected]
  rw [← hStop]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split <;> rfl

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZNodeReadout


set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 10000
set_option cleanup.letToHave false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HonestSourceEval
open scoped Classical Matrix

/-- Compose complete adaptive raw reply blocks. At a rejected boundary
the output is zero and the current density keeps its original weight
at all surviving boundaries. -/
noncomputable def nativeGuardedBlockOutput {O : Type*}
    (P : Prover) (next : Transcript → Str) (admit : Transcript → Bool) (width : ℕ)
    (terminal : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ → O → ℂ) :
    ℕ → ℕ → Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ → O → ℂ
  | 0, _, history, ρ, z => terminal history ρ z
  | n+1, start, history, ρ, z =>
    ∑ a : Path P start width,
      let tr := adaptiveResourceHistory P next start width a history
      let K := adaptivePathKraus P next start width a history
      if admit tr then nativeGuardedBlockOutput P next admit width terminal n (start+width) tr (K * ρ * Kᴴ) z
      else 0

/-- A guarded chronological block fold computes the actual original
raw accepted output whenever crossing a rejected boundary rules out
every accepted continuation of that same history. -/
theorem nativeAcceptedOutput_guardedBlocks {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (admit : Transcript → Bool)
    (width count remaining : ℕ) (base : Transcript)
    (hReject : ∀ past, base <+: past → admit past = false → ∀ tr, past <+: tr → output tr = none)
    (start stop : ℕ) (hStop : stop = start+count*width) (history : Transcript) (hHistory : base <+: history)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : O) :
    let terminal (tr : Transcript) (σ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      nativeAcceptedOutput P next output stop remaining tr σ
    nativeAcceptedOutput P next output start (count*width+remaining) history ρ z =
      nativeGuardedBlockOutput P next admit width terminal count start history ρ z := by
  intro terminal
  induction count generalizing start history ρ with
  | zero =>
    rw [Nat.zero_mul,Nat.add_zero] at hStop
    simp only [Nat.zero_mul,Nat.zero_add,nativeGuardedBlockOutput,terminal,hStop]
  | succ k ih =>
    have hLength : (k+1)*width+remaining = width+(k*width+remaining) := by
      rw [Nat.succ_mul]
      omega
    have hExt (a : Path P start width) :
        history <+: adaptiveResourceHistory P next start width a history := List.prefix_append _ _
    have hGuard (a : Path P start width) :
        let past := adaptiveResourceHistory P next start width a history
        admit past = false → ∀ tr, past <+: tr → output tr = none :=
      hReject _ (hHistory.trans (hExt a))
    rw [hLength,nativeAcceptedOutput_resourceCut P next output admit start width (k*width+remaining) history hGuard]
    unfold nativeGuardedBlockOutput
    apply Finset.sum_congr rfl
    intro a _
    dsimp only
    have hStop' : stop = (start+width)+k*width := by
      calc
        stop = start+(k+1)*width := hStop
        _ = start+(k*width+width) := congrArg (start+·) (Nat.succ_mul _ _)
        _ = _ := by omega
    split
    · exact ih (start+width) hStop' _ (hHistory.trans (hExt a)) _
    · rfl

end QSampVerif.NativeFixedTranscript

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TriorthogonalCCZ RealCompilerLayout
open scoped Classical Matrix

attribute [local irreducible] protocolScale

/-- The original Section 10 readout is the fold of its original
node-sized raw paths. The original state guard is tested at each
actual node boundary, and the resulting terminal history starts the
same target suffix. -/
theorem protocolNativeRetainedFourOutput_cczNodeReadout
    (beforeCCZ prior V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (tape : Str) (history : Transcript)
    {v d ambient : ℕ} (R : NativeCCZRun v d ambient)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) :
    let x := commonInput lam C
    let begin := beforeCCZ.rounds x
    let stop := prior.rounds x
    let remaining := (targetReadRounds lam C).length
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let state (tr : Transcript) := R.stateAt split tracks begin (V.msgBound x) tr
    let admit (tr : Transcript) := (state (tr.take stop)).isSome
    let output (tr : Transcript) := (V.output (V.view x tape tr)).bind
      (fun z => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some z))
    let terminal (tr : Transcript) (σ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :=
      nativeAcceptedOutput P next output stop remaining tr σ
    history.length = begin → stop = begin+R.horizon → V.rounds x = stop+remaining →
    (∀ tr, history <+: tr → prior.output (prior.view x tape tr) = (state tr).map (fun _ => [])) →
    (∀ tr, (V.output (V.view x tape tr)).isSome = true →
      (prior.output (prior.view x tape (tr.take stop))).isSome = true) →
    ∀ ρ, protocolNativeRetainedFourOutput V lam C P begin tape history ρ =
      nativeGuardedBlockOutput P next admit cczDistillationNodeRounds terminal R.nodes begin history ρ := by
  intro x begin stop remaining next state admit output terminal hHistory hStop hTarget hState hAccept ρ
  have hPriorLen : history.length ≤ stop := by rw [hHistory,hStop]; exact Nat.le_add_right _ _
  have hReject (past : Transcript) (hPast : history <+: past) (hFail : admit past = false)
      (τ : Transcript) (hτ : past <+: τ) : output τ = none := by
    have hPrefix : history <+: τ.take stop := by
      rw [List.prefix_take_iff]
      exact ⟨hPast.trans hτ,hPriorLen⟩
    cases hRaw : V.output (V.view x tape τ) with
    | none => simp only [output,hRaw,Option.bind_none]
    | some z =>
      have hOk : (V.output (V.view x tape τ)).isSome = true := by rw [hRaw]; rfl
      have hAccepted := hAccept τ hOk
      rw [hState (τ.take stop) hPrefix,Option.isSome_map] at hAccepted
      have hTake : (τ.take stop).take (past.take stop).length = past.take stop :=
        (List.prefix_iff_eq_take.mp (hτ.take stop)).symm
      have hCurrent := R.stateAt_prefix_isSome split tracks begin (V.msgBound x) (past.take stop).length
        (τ.take stop) hAccepted
      rw [hTake] at hCurrent
      exact Bool.noConfusion (hCurrent.symm.trans hFail)
  have hRounds : V.rounds x-begin = R.nodes*cczDistillationNodeRounds+remaining := by
    change stop = begin+R.nodes*cczDistillationNodeRounds at hStop
    rw [hTarget,hStop,Nat.add_assoc,Nat.add_sub_cancel_left]
  funext z
  change nativeAcceptedOutput P next output begin (V.rounds x-begin) history ρ z = _
  rw [hRounds]
  exact nativeAcceptedOutput_guardedBlocks P next output admit cczDistillationNodeRounds R.nodes remaining history
    hReject begin stop hStop history (List.prefix_refl _) ρ z

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZLinearReadout


set_option autoImplicit false
set_option maxHeartbeats 430000
set_option maxRecDepth 6700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

/-- The actual native accepted suffix acts linearly on its incoming
matrix while keeping the fixed original output labels. -/
noncomputable def nativeAcceptedOutputLinear {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ := nativeAcceptedOutput P next output start rounds history ρ
  map_add' ρ σ := by
    funext z
    change ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * (ρ+σ)).trace =
      ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * ρ).trace +
        ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * σ).trace
    rw [Matrix.mul_add,Matrix.trace_add]
  map_smul' c ρ := by
    funext z
    change ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * (c • ρ)).trace =
      c • ((adaptiveEffect P next (fun h => decide (output h = some z)) start rounds history) * ρ).trace
    rw [Matrix.mul_smul,Matrix.trace_smul]

/-- The original guarded node-sized raw fold is linear before any
accepted output symbol is evaluated. This sends every exact positive
node decomposition through the same original later boundary tests. -/
noncomputable def nativeGuardedBlockOutputLinear {O : Type*}
    (P : Prover) (next : Transcript → Str) (admit : Transcript → Bool) (width : ℕ)
    (terminal : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ))
    (count start : ℕ) (history : Transcript) : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ := nativeGuardedBlockOutput P next admit width (fun tr => terminal tr) count start history ρ
  map_add' ρ σ := by
    funext z
    induction count generalizing start history ρ σ with
    | zero => exact congrFun (map_add (terminal history) ρ σ) z
    | succ count ih =>
      simp only [nativeGuardedBlockOutput,Pi.add_apply,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a _
      split
      · rw [Matrix.mul_add,Matrix.add_mul]
        exact ih _ _ _ _
      · exact (zero_add _).symm
  map_smul' c ρ := by
    funext z
    induction count generalizing start history ρ with
    | zero => exact congrFun (map_smul (terminal history) c ρ) z
    | succ count ih =>
      simp only [nativeGuardedBlockOutput,Pi.smul_apply,RingHom.id_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro a _
      split
      · rw [Matrix.mul_smul,Matrix.smul_mul]
        exact ih _ _ _
      · exact (smul_zero _).symm

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZLinearMass


set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
set_option cleanup.letToHave false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

noncomputable section

private abbrev cvqcPrivate6_Read (P : Prover) (O : Type*) := Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ)

/-- The entries of a positive native reader are real and nonnegative,
and its accepted mass is bounded by the incoming trace. -/
def NativeAcceptedOutputLinear.Positive {P : Prover} {O : Type*} [Fintype O] (read : cvqcPrivate6_Read P O) : Prop :=
  ∀ ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ, ρ.PosSemidef →
    (∀ o, 0 ≤ (read ρ o).re ∧ read ρ o = ((read ρ o).re : ℂ)) ∧
    (∑ o, (read ρ o).re) ≤ ρ.trace.re

/-- Every actual decoded accepted suffix is a positive reader with
at most the mass of the entering state. -/
theorem nativeAcceptedOutputLinear_positive {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (past : Transcript) :
    NativeAcceptedOutputLinear.Positive (nativeAcceptedOutputLinear P next output start rounds past) := by
  intro ρ hρ
  exact ⟨fun o => ⟨nativeAcceptedOutput_nonneg P next output start rounds past ρ hρ o,
    nativeAcceptedOutput_positive_real P next output start rounds past ρ hρ o⟩,
    nativeAcceptedOutput_total_le P next output start rounds past ρ hρ⟩

/-- If an original raw path admits a replaying boundary family, each
of its chosen readers retains its native trace bound. With no admitted
path, the unused reader can be chosen to be zero. -/
theorem nativeAcceptedOutputLinear_choosePositive {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (admitted : Prop) (read : I → cvqcPrivate6_Read P O)
    (hActual : admitted → ∀ p, ∃ (next : Transcript → Str) (output : Transcript → Option O)
      (start rounds : ℕ) (past : Transcript), read p = nativeAcceptedOutputLinear P next output start rounds past) :
    ∃ chosen : I → cvqcPrivate6_Read P O, (admitted → chosen = read) ∧
      ∀ p, NativeAcceptedOutputLinear.Positive (chosen p) := by
  by_cases h : admitted
  · refine ⟨read,fun _ => rfl,?_⟩
    intro p
    obtain ⟨next,output,start,rounds,past,hRead⟩ := hActual h p
    rw [hRead]
    exact nativeAcceptedOutputLinear_positive P next output start rounds past
  · refine ⟨fun _ => 0,fun ha => (h ha).elim,?_⟩
    intro p ρ hρ
    refine ⟨fun _ => by simp,?_⟩
    simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).1

/-- Preserve the actual guarded branch equations when strengthening a
selected suffix observer to a positive trace-contractive reader. -/
theorem nativeAcceptedOutputLinear_selectedPositive {I O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (admitted : Prop) (valid : (I → cvqcPrivate6_Read P O) → Prop)
    (hZero : ¬admitted → valid (fun _ => 0))
    (hRead : ∃ read : I → cvqcPrivate6_Read P O, valid read ∧
      (admitted → ∀ p, ∃ (next : Transcript → Str) (output : Transcript → Option O)
        (start rounds : ℕ) (past : Transcript), read p = nativeAcceptedOutputLinear P next output start rounds past)) :
    ∃ read : I → cvqcPrivate6_Read P O, valid read ∧ ∀ p, NativeAcceptedOutputLinear.Positive (read p) := by
  obtain ⟨read,hValid,hActual⟩ := hRead
  by_cases h : admitted
  · obtain ⟨chosen,hEq,hPos⟩ := nativeAcceptedOutputLinear_choosePositive P admitted read hActual
    rw [hEq h] at hPos
    exact ⟨read,hValid,hPos⟩
  · refine ⟨fun _ => 0,hZero h,?_⟩
    intro p ρ hρ
    refine ⟨fun _ => by simp,?_⟩
    simpa using (Complex.nonneg_iff.mp hρ.trace_nonneg).1

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourDecorationCut


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open RealCompilerLayout
open scoped Classical Matrix MatrixOrder

attribute [local irreducible] protocolScale

/-- Split the kept original Four readout at the actual decoration cut.
Each genuine passing raw path carries its original Kraus operator into
the CCZ continuation and the sum of the path effects stays bounded by
the incoming identity. -/
theorem protocolNativeRetainedFourOutput_decorationCut
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (tape : Str) (past : Transcript) :
    let x := commonInput lam C
    let start := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let stop := beforeCCZ.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let admit (tr : Transcript) := (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    past.length = start →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (∀ ρ, protocolNativeRetainedFourOutput V lam C P start tape past ρ =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a past
        let K := adaptivePathKraus P next start count a past
        if admit t then protocolNativeRetainedFourOutput V lam C P stop tape t (K * ρ * Kᴴ) else 0) ∧
    (∑ a : Path P start count,
      let t := adaptiveResourceHistory P next start count a past
      let K := adaptivePathKraus P next start count a past
      if admit t then Kᴴ * K else 0) ≤ 1 := by
  intro x start count stop next admit hPrior hTarget hPast hAcceptFront hAcceptPrior
  have hStop : stop = start+count := by
    change beforeCCZ.rounds x = _
    rw [hCCZ.2.2.2.1 lam C,protocolFourAndGadgetRounds]
    exact (Nat.add_assoc _ _ _).symm
  have hStopPrior : stop ≤ prior.rounds x := by
    change beforeCCZ.rounds x ≤ _
    rw [hCCZ.2.2.2.1 lam C,hPrior,protocolThroughCCZRounds]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have hStopTarget : stop ≤ V.rounds x := hStopPrior.trans (by rw [hTarget]; exact Nat.le_add_right _ _)
  have hDuration : V.rounds x-start = count+(V.rounds x-stop) := by omega
  let output (τ : Transcript) := (V.output (V.view x tape τ)).bind
    (fun z => nativeOutputWord (compiledTargetCircuit lam C).outW.length (some z))
  have hReject (a : Path P start count) :
      let t := adaptiveResourceHistory P next start count a past
      admit t = false → ∀ τ, t <+: τ → output τ = none := by
    intro t hFail τ hPrefix
    have hLength : t.length = stop := by
      dsimp only [t]
      rw [adaptiveResourceHistory_length,hPast,hStop]
    have hTake : τ.take stop = t := by
      obtain ⟨tail,rfl⟩ := hPrefix
      rw [← hLength,List.take_append_length]
    cases he : V.output (V.view x tape τ) with
    | none => simp only [output,he,Option.bind_none]
    | some z =>
      have ha : (V.output (V.view x tape τ)).isSome = true := by simp only [he,Option.isSome_some]
      have hAdmit := protocolAcceptedPrior_passesDecoration hCCZ hFour lam C tape τ hPrior
        (hAcceptFront τ ha) (hAcceptPrior τ ha)
      change (beforeCCZ.output (beforeCCZ.view x tape (τ.take stop))).isSome = true at hAdmit
      rw [hTake] at hAdmit
      change admit t = true at hAdmit
      exfalso
      exact Bool.noConfusion (hFail.symm.trans hAdmit)
  refine ⟨?_,adaptiveResourceCut_jointKraus P next admit start count past⟩
  intro ρ
  funext o
  change nativeAcceptedOutput P next output start (V.rounds x-start) past ρ o = _
  rw [hDuration,nativeAcceptedOutput_resourceCut P next output admit start count (V.rounds x-stop) past hReject]
  rw [← hStop]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  split <;> rfl

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourCCZInputCut


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10800

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation TrapCode NativeFixedTranscript
open FourRosterReplay
open scoped Classical Matrix ComplexOrder

private abbrev cvqcPrivate8_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate8_Columns (v d : ℕ) (jobs : List PreparationTreeKind) :=
  ∀ j : Fin jobs.length, Fin (jobs[j].realCopies d) → cvqcPrivate8_Word (jobs[j].resourceRows v) → ℂ

private theorem cvqcPrivate8_amplitudeDensity_after_matrix {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (x : A → ℂ) :
    amplitudeDensity (K *ᵥ x) = K * amplitudeDensity x * Kᴴ := by
  unfold amplitudeDensity
  rw [Matrix.vecMulVec_eq Unit,Matrix.vecMulVec_eq Unit,← Matrix.conjTranspose_replicateCol,
    ← Matrix.conjTranspose_replicateCol,Matrix.replicateCol_mulVec,Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- A clean Four branch reaches the original CCZ clock with the actual
prepared Four auxiliaries and its unopened CCZ inputs on their original
physical wires. Each literal decoration reply changes only its preceding
outer operator, and the sum of the admitted reference masses is bounded
by the same incoming joint live reference. -/
theorem protocolNativeRetainedFourOutput_toOriginalCCZ
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained reveal send check : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hFour : ProtocolFourStageState front beforeCCZ reveal send check)
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys)
    (G : Matrix (Qubits P.n) (Qubits ambient) ℂ) (columns : cvqcPrivate8_Columns v d (protocolPreparationJobs lam C)) :
    let x := commonInput lam C
    let start := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let stop := beforeCCZ.rounds x
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let admit (tr : Transcript) := (beforeCCZ.output (beforeCCZ.view x tape tr)).isSome
    let L := R.originalRosterAfterFourCCZPlacement
    let Ω := L * nativePacketUniformReference (OriginalRosterAfterFourCCZWords v d (protocolPreparationJobs lam C)) * Lᴴ
    let state := R.originalRosterAfterFourCCZCipher columns
    let prepared := R.originalRosterAfterFourCCZDecoratedCipher columns
    let record (a : Path P start count) := adaptiveResourceHistory P next start count a past
    let outer (a : Path P start count) :=
      (adaptivePathKraus P next start count a past * G).submatrix id R.originalRosterAfterFourCCZDecoration
    prior.rounds x = front.rounds x+1+protocolThroughCCZRounds lam C →
    V.rounds x = prior.rounds x+(targetReadRounds lam C).length →
    past.length = start →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (front.output (front.view x tape (τ.take (front.rounds x)))).isSome = true) →
    (∀ τ, (V.output (V.view x tape τ)).isSome = true →
      (prior.output (prior.view x tape (τ.take (prior.rounds x)))).isSome = true) →
    (protocolNativeRetainedFourOutput V lam C P start tape past (amplitudeDensity (G *ᵥ state)) =
      ∑ a : Path P start count,
        if admit (record a) then
          protocolNativeRetainedFourOutput V lam C P stop tape (record a) (amplitudeDensity (outer a *ᵥ prepared))
        else 0) ∧
    (∑ a : Path P start count, if admit (record a) then refMass Ω (outer a) else 0) ≤ refMass Ω G := by
  intro x start count stop next admit L Ω state prepared record outer hPrior hTarget hPast hFrontPass hPriorPass
  let A (a : Path P start count) := adaptivePathKraus P next start count a past
  have hCut := (protocolNativeRetainedFourOutput_decorationCut hCCZ hFour lam C P tape past
    hPrior hTarget hPast hFrontPass hPriorPass).1 (amplitudeDensity (G *ᵥ state))
  refine ⟨hCut.trans ?_,?_⟩
  · refine Finset.sum_congr rfl fun a _ => ?_
    have hRow : A a * amplitudeDensity (G *ᵥ state) * (A a)ᴴ = amplitudeDensity (outer a *ᵥ prepared) := by
      rw [← cvqcPrivate8_amplitudeDensity_after_matrix,Matrix.mulVec_mulVec]
      exact congrArg amplitudeDensity (R.originalRosterAfterFourCCZDecoratedOuter_mulVec columns (A a * G)).symm
    change (if admit (record a) then
      protocolNativeRetainedFourOutput V lam C P stop tape (record a) (A a * amplitudeDensity (G *ᵥ state) * (A a)ᴴ)
      else 0) = _
    rw [hRow]
  · have hUniform := nativePacketUniformReference_posSemidef (OriginalRosterAfterFourCCZWords v d (protocolPreparationJobs lam C))
    have hPSD : Ω.PosSemidef := hUniform.mul_mul_conjTranspose_same L
    calc
      _ ≤ ∑ a : Path P start count, refMass Ω (A a * G) := by
        refine Finset.sum_le_sum fun a _ => ?_
        split
        · exact (R.originalRosterAfterFourCCZDecoration_refMass (A a * G)).le
        · exact (RCLike.nonneg_iff.mp ((hPSD.mul_mul_conjTranspose_same (A a * G)).trace_nonneg)).1
      _ = _ := refMass_complete_outer Ω G A (adaptivePathKraus_gram P next start count past)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalCCZToTargetReadout


set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 14700
set_option backward.isDefEq.respectTransparency true
set_option cleanup.letToHave false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript RealCompilerLayout TriorthogonalCCZ TrapCode CCZInjection
open scoped Classical Matrix

attribute [local irreducible] protocolScale protocolPreparationJobs

private abbrev cvqcPrivate9_Orders (lam : ℕ) (C : TargetCircuit) := (TargetCCZIndex lam C × Fin 3) → Bool

/-- The completed original Section 10 controller supplies the exact selected target columns, pad table and guarded readout at the original compiled clock. -/
theorem protocolNativeRetainedFourOutput_targetPhysical_of_controller
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str)
    (before past : Transcript) (P : Prover) :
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
    let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v),
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let cb (sel : cvqcPrivate9_Orders lam C) (len : ℕ) := (chart.command split tracks sel gates reports (len-start)).take cap
      let plans := preparationRosterPlans v depth B.bits B.perm (protocolPreparationJobs lam C) B.tapes
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → offset x = unary (offset x).length →
      before <+: past → past.length = start → beforeCCZ.rounds x+R.horizon ≤ start → V.rounds x = start+count →
      R.stateAt split tracks (beforeCCZ.rounds x) cap past = some state →
      (∀ tr, before <+: tr → let view := V.view x tape tr
        let cut := R.stateAt split tracks (beforeCCZ.rounds x) cap tr
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (cut.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape tr) = cut.map (fun _ => [])) →
      ∃ initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)),
        let key := B.selectedPadInput R hJobs hDepth state initial
        (∀ q : Fin (ambientWidth C.n (targetTicketBits lam C)),
          ∃ L : PreparationLeafPlacement .zero v B.base ambient B.sourceRounds plans,
            B.roster[q.val]? = some (distillationKeyRecords (L.distillationBank B.keys)) ∧
            initial q = distillationReplayPacketKey (PreparationTreeKind.zero.distillationOrientation v)
              (L.distillationBank B.keys) 0 depth ⟨0,by decide⟩) ∧
        ∀ (common : Transcript), common.length = start → ∀ (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (z : Qubits C.outW.length),
          protocolNativeRetainedFourOutput V lam C P start tape past ρ (route z) =
            if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start common (fun s => cb s ∘ List.length)
              R.π order key (fun _ => ρ) z else 0 := by
  intro x μ v depth ambient gates reports cap start count route order hasWidth B R hJobs hDepth state chart cb plans
    hPerm hRoster hOffset hPrefix hPast hComplete hClock hState hOriginal
  obtain ⟨initial,hSeeds,hZero⟩ := targetSeedFromAcceptedRoster_forTapes hSeed v depth B.bits B.base ambient B.sourceRounds
    lam C V start B.perm B.tapes B.keys B.tapesLength B.dataFits B.keysFit B.keyDigits
  let key := B.selectedPadInput R hJobs hDepth state initial
  have hAtPast := hOriginal past hPrefix
  have hPass : (prior.output (prior.view x tape past)).isSome = true := by
    rw [hAtPast.2.2,hState]
    rfl
  have hActual (tr : Transcript) (hTr : past <+: tr) :
      let view := V.view x tape tr
      (prior.output (prior.view x tape (tr.take start))).isSome = true ∧
      R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state ∧
      retained view = encOpt (some state.verifierState.code) ∧
      bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
      seed view = tup ((targetInitialLiveGeometry v depth lam C).rows B.place initial) := by
    intro view
    have ht : tr.take start = past := hPast ▸ (List.prefix_iff_eq_take.mp hTr).symm
    have hS : R.stateAt split tracks (beforeCCZ.rounds x) cap tr = some state := by
      rw [← R.stateAt_take_completed split tracks (beforeCCZ.rounds x) cap start tr hComplete (hPast ▸ hTr.length_le),ht]
      exact hState
    obtain ⟨hBank,hRetained,_⟩ := hOriginal tr (hPrefix.trans hTr)
    have hBank' : bank view = tup [wireList (List.ofFn B.perm),tup B.roster] := by rw [hPerm,hRoster]; exact hBank
    refine ⟨by rwa [ht],hS,?_,hBank,hSeeds tape tr (hContext V lam C tape tr _ _ hBank')⟩
    rw [hRetained,hS]
    rfl
  refine ⟨initial,fun q => ?_,?_⟩
  · obtain ⟨L,_,hBank,_,hPad⟩ := hZero q
    exact ⟨L,hBank,hPad⟩
  intro common hCommon ρ z
  let actual (tr : Transcript) := (V.next (V.view x tape tr)).take cap
  let answer (tr : Transcript) := V.output (V.view x tape tr)
  let outputWidth := (compiledTargetCircuit lam C).outW.length
  let decode (tr : Transcript) := (answer tr).bind (fun s => nativeOutputWord outputWidth (some s))
  have hDecode : decode = fun tr => nativeOutputWord outputWidth (answer tr) := by
    funext tr
    cases h : answer tr <;> simp [decode,h,nativeOutputWord]
  have hCount : V.rounds x-start = count := by rw [hClock,Nat.add_sub_cancel_left]
  change nativeAcceptedOutput P actual decode start (V.rounds x-start) past ρ (route z) = _
  rw [hCount,hDecode,targetNativeAcceptedOutput_compiled_decode lam C P actual answer start count past ρ z]
  have hRead := protocolNativeLiteralTargetReadout_physicalRetained V beforeCCZ prior Pprep hContext hSeed split tracks hRuntime
    lam C hOut tape past P ρ B R hJobs hDepth state initial hPerm hRoster hPast hOffset hActual z
  change nativeAcceptedOutput P actual answer start count past ρ (List.ofFn z) =
    (if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start past (fun sel => cb sel ∘ List.length)
      R.π order key (fun _ => ρ) z else 0) at hRead
  have hRelate := targetPhysicalRetainedReadout_prefix_eq_of_length hOut split tracks P cap start past common
    (hPast.trans hCommon.symm) cb R.π order key
  rwa [hRelate] at hRead

/-- Evaluate the exact clean original forest survivor in the literal target suffix under the same retained rectangular operator and target pad bank. -/
theorem protocolNativeRetainedFourOutput_cleanForestTarget
    {context bank seed retained offset : Str → Str}
    (V beforeCCZ prior : ClassicalVerifier) (Pprep : ℕ → TargetCircuit → Prover)
    (hContext : TargetFrontContextSpec prior.rounds bank context) (hSeed : TargetInitialFromViewSpec context seed)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (hRuntime : ProtocolNativeLiteralTargetRuntime V prior Pprep offset bank retained context seed split tracks)
    (lam : ℕ) (C : TargetCircuit) (hOut : C.outW.Nodup) (tape : Str)
    (before past : Transcript) (P : Prover) :
    let x := commonInput lam C
    let v := TargetOriginalCodeLevel lam C
    let depth := TargetOriginalTreeDepth lam C
    let ambient := (Pprep lam C).n
    let gates := protocolFourGateSlots lam C
    let reports := protocolFourReportSlots lam C
    let cap := V.msgBound x
    let start := prior.rounds x
    let count := (targetReadRounds lam C).length
    let route := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    let order (i : TargetCCZIndex lam C × Fin 3) := targetCCZSecretOrder
        (targetInstructionRosterBase lam C i.1.val.val) (protocolDistillationOrderTable lam C (offset x).length tape) i.2
    let hasWidth := ∀ j < count, targetReadPadWidth v lam C j ≤ min cap (nativePacketProverStep P (start+j)).outW.length
    ∀ (B : TargetAcceptedLayout v depth ambient lam C) (R : NativeCCZRun v depth ambient)
      (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth) (state : NativeCCZKeyState v),
      let chart := B.selectedPhysicalInput R hJobs hDepth state
      let cb (sel : cvqcPrivate9_Orders lam C) (len : ℕ) := (chart.command split tracks sel gates reports (len-start)).take cap
      B.perm = flatTrapPermutation R.π → B.roster = R.roster → offset x = unary (offset x).length →
      before <+: past → past.length = start → beforeCCZ.rounds x+R.horizon ≤ start → V.rounds x = start+count →
      R.stateAt split tracks (beforeCCZ.rounds x) cap past = some state →
      (∀ tr, before <+: tr → let view := V.view x tape tr
        let cut := R.stateAt split tracks (beforeCCZ.rounds x) cap tr
        bank view = tup [wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster] ∧
        retained view = encOpt (cut.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState)) ∧
        prior.output (prior.view x tape tr) = cut.map (fun _ => [])) →
      ∀ (hSlots : ∀ k : PreparationTreeKind, 6*k.resourceRows v ≤ gates ∧ 3*k.resourceRows v ≤ reports),
        let F := B.fourReplay gates reports hSlots
        let fresh := (targetOriginalFourPadBanksEquiv v depth lam C F.originalRosterKeyTape.1).1
        ∃ initial : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)),
          let key := B.selectedPadInput R hJobs hDepth state initial
          fresh.targetInput (fun j => (key.ccz j).1) = key ∧
          ∀ (common : Transcript), common.length = start →
            ∀ (record : TargetStrictDecodedTape lam C) (η : TargetInitialOutside chart → ℂ)
              (K : Matrix (Qubits P.n) (Qubits ambient) ℂ) (z : Qubits C.outW.length),
              let b := record.padRefinement order
              let φ := targetOriginalLiveForestColumn B R hJobs hDepth state initial hSlots b.order η
              let G := K * targetOriginalInitialPlacement chart hOut split tracks η
              let ψ := G *ᵥ key.initialCipherColumn hOut R.π split tracks b 1 (fun _ : Unit => 1)
              protocolNativeRetainedFourOutput V lam C P start tape past (amplitudeDensity (K *ᵥ φ)) (route z) =
                if hasWidth then targetPhysicalRetainedReadout hOut split tracks P cap start common (fun s => cb s ∘ List.length)
                  R.π order key (fun _ => amplitudeDensity ψ) z else 0 := by
  intro x v depth ambient gates reports cap start count route order hasWidth B R hJobs hDepth state chart cb
    hPerm hRoster hOffset hPrefix hPast hComplete hClock hState hOriginal hSlots F fresh
  obtain ⟨initial,hZero,hRead⟩ := protocolNativeRetainedFourOutput_targetPhysical_of_controller V beforeCCZ prior Pprep
    hContext hSeed split tracks hRuntime lam C hOut tape before past P B R hJobs hDepth state hPerm hRoster hOffset
    hPrefix hPast hComplete hClock hState hOriginal
  let key := B.selectedPadInput R hJobs hDepth state initial
  refine ⟨initial, B.actualFourPadBanks_targetInput hSlots R hJobs hRoster.symm hDepth state initial hZero,?_⟩
  intro common hCommon record η K z b φ G ψ
  have hPlace := (targetOriginalLiveForestColumn_placed B R hJobs hDepth state initial hOut split tracks b
    hPerm hRoster hSlots η hZero).2 P.n K
  have hOut := hRead common hCommon (amplitudeDensity (K *ᵥ φ)) z
  change K *ᵥ φ = ψ at hPlace
  rw [hPlace] at hOut
  rw [hPlace]
  exact hOut

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourPassesReadout


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 9600

namespace QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript CCZInjection
open FourOriginalClearFrontier
open scoped Classical Matrix

private abbrev cvqcPrivate10_FourJobs (jobs : List PreparationTreeKind) := Fin (fourPreparationJobIndices jobs).length
private abbrev cvqcPrivate10_Cuts (jobs : List PreparationTreeKind) (d : ℕ) :=
  (fourPreparationJobIndices jobs).length*(fourTreeNodeOrder d).length

/-- The original private-pad average compares the literal continuations
at equal kept root words. The completed physical path supplies all
original Four verdicts needed by the retained continuation comparison. -/
theorem originalRosterNativeReadout_eq_of_sharedPasses
    {v d bits base ambient source source' gates reports lam : ℕ} {C : TargetCircuit}
    {π π' : Equiv.Perm (Fin (3*7^v))} {tapes tapes' keys keys' : List Str}
    {front beforeCCZ V : ClassicalVerifier}
    (L : FourRosterReplay v d bits base ambient source gates reports π (protocolPreparationJobs lam C) tapes keys)
    (R : FourRosterReplay v d bits base ambient source' gates reports π' (protocolPreparationJobs lam C) tapes' keys')
    (P : Prover) (pub : Transcript → Str) (representative left right : Transcript) (leftTape rightTape : Str) :
    let x := commonInput lam C
    let jobs := protocolPreparationJobs lam C
    let start := front.rounds x+1
    let N := cvqcPrivate10_Cuts jobs d
    let endFour := start+N
    let literalFour := start+protocolFourDistillationRounds lam C
    let width := originalRosterWidth jobs v
    ∀ (path : Path P start N) (css : ∀ j : cvqcPrivate10_FourJobs jobs, AddSubgroup (Fin (width j) → ZMod 2)),
    (∀ u w : Transcript, u.length = w.length → pub u = pub w) →
    representative.length = start → left.length = start → right.length = start →
    rounds jobs d = protocolFourDistillationRounds lam C →
    L.originalWirePlacement = R.originalWirePlacement → π = π' →
    (∀ j : Fin jobs.length, jobs[j] = .ccz → ∀ i : Fin (jobs[j].realCopies d),
      L.originalLeafPads j i.val = R.originalLeafPads j i.val) →
    L.originalRosterKeyTape.1 = R.originalRosterKeyTape.1 →
    (∀ (j : cvqcPrivate10_FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (L.originalJobSecret u) (PreparationTreeKind.reportPerm v π) y ↔
        supportedCSSReport (css j) y) →
    (∀ (j : cvqcPrivate10_FourJobs jobs) (y : Fin 3 → Fin (width j) → ZMod 2),
      let u := originalRosterJobIndex jobs j
      preparationDistillationDecodedChecks jobs[u] (R.originalJobSecret u) (PreparationTreeKind.reportPerm v π') y ↔
        supportedCSSReport (css j) y) →
    let packet := originalRosterReadPath P pub start (beforeCCZ.msgBound x) representative path css
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width L.originalRosterKeyTape.2) →
    packet.passes 0 N (fourOriginalRosterMeasuredEquiv width R.originalRosterKeyTape.2) →
    ((L.targetAcceptedLayout (lam := lam) (C := C)).RetainedFourBankEq R.targetAcceptedLayout →
      ∀ l r : Transcript, left <+: l → right <+: r → l.length = literalFour → r.length = literalFour →
      (∀ i : Fin (rounds jobs d), L.literalVerdicts (front := front) (V := beforeCCZ) x l i.val = true) →
      (∀ i : Fin (rounds jobs d), R.literalVerdicts (front := front) (V := beforeCCZ) x r i.val = true) →
      protocolNativeRetainedFourOutput V lam C P literalFour leftTape l =
        protocolNativeRetainedFourOutput V lam C P literalFour rightTape r) →
    protocolNativeRetainedFourOutput V lam C P endFour leftTape (adaptiveResourceHistory P pub start N path left) =
      protocolNativeRetainedFourOutput V lam C P endFour rightTape (adaptiveResourceHistory P pub start N path right) := by
  intro x jobs start N endFour literalFour width path css hPub hRep hLenL hLenR hClock hPlace hPerm hLeaves hRoot
    hCSSL hCSSR packet hPassL hPassR hContinuation
  have hCount : rounds jobs d = N := originalRosterCount jobs d
  have hEnd : endFour = literalFour := congrArg (start+·) (hCount.symm.trans hClock)
  have hRetained := L.retainedFourBankEq_of_leafWords R hPlace hPerm hLeaves hRoot
  rw [hEnd]
  refine L.originalRosterReadout_eq_of_sharedPasses (front := front) (V := beforeCCZ) R
    P x pub representative left right path css (protocolNativeRetainedFourOutput V lam C P literalFour leftTape)
    (protocolNativeRetainedFourOutput V lam C P literalFour rightTape)
    hPub hRep hLenL hLenR hCSSL hCSSR hPassL hPassR ?_
  intro l r hPrefixL hPrefixR hL hR hVerdictL hVerdictR
  exact hContinuation hRetained l r hPrefixL hPrefixR (hL.trans hEnd) (hR.trans hEnd) hVerdictL hVerdictR

end QSampVerif.HNTest.NativeMeasurement.FourRosterReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeOriginalFourPublicDecoration


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 11100

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript
open scoped Classical Matrix

namespace FourRosterReplay

variable {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {jobs : List PreparationTreeKind} {tapes keys : List Str}
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π jobs tapes keys)

/-- The public decoration callback uses the relative raw path and the
actual surviving wire addresses. -/
noncomputable def originalRosterPublicDecorationNext (cap : ℕ) (tail : Transcript) : Str :=
  if h : tail.length < (gadgetTerminalJobIndices jobs).length then
    (gadgetTerminalProgram v (R.gadgetPlace ⟨tail.length,h⟩) gates reports).take cap
  else []

theorem originalRosterPublicDecorationNext_eq_of_wirePlacement {bits' base' sourceRounds' : ℕ}
    {π' : Equiv.Perm (Fin (3*7^v))} {tapes' keys' : List Str}
    (Q : FourRosterReplay v d bits' base' ambient sourceRounds' gates reports π' jobs tapes' keys')
    (hPlace : R.originalWirePlacement = Q.originalWirePlacement) (cap : ℕ) :
    R.originalRosterPublicDecorationNext cap = Q.originalRosterPublicDecorationNext cap := by
  funext tail
  unfold originalRosterPublicDecorationNext
  by_cases h : tail.length < (gadgetTerminalJobIndices jobs).length
  · simp only [dif_pos h,R.gadgetTerminalProgram_eq_of_survivorWires Q hPlace]
  · simp only [dif_neg h]

end FourRosterReplay

/-- After a passing original Four path, every actual decoration reply
uses the same public ciphertext operator at the same clock as a
relative replay. The appended records give the literal original
accepted start of the CCZ window. -/
theorem protocolNativeOriginalFour_publicDecoration
    {front beforeCCZ prior V : ClassicalVerifier} {Pprep : ℕ → TargetCircuit → Prover}
    {bank retained context bounds reveal send check fourSend fourCheck terminalSend terminalCommand : Str → Str}
    {split : Fin 8 ≃ Fin 4 ⊕ Fin 4} {tracks : Fin 4 ≃ Bool × Fin 2}
    (hCCZ : ProtocolCCZContinuationSpec front beforeCCZ prior Pprep bank retained split tracks)
    (hCB : ProtocolFourTypedCallbacks front context bounds fourSend fourCheck)
    (hState : ProtocolFourStageState front beforeCCZ reveal send check)
    (hRoute : ProtocolFourRosterRouteSpec beforeCCZ send fourSend check fourCheck)
    (hTerminal : ProtocolFourTerminalCallbacks context bounds terminalSend terminalCommand)
    (hTerminalRoute : ProtocolFourTerminalRoute beforeCCZ send terminalSend)
    {v d bits base ambient sourceRounds gates reports : ℕ}
    {π : Equiv.Perm (Fin (3*7^v))} {tapes keys : List Str}
    (lam : ℕ) (C : TargetCircuit) (P : Prover) (tape : Str) (past : Transcript)
    (R : FourRosterReplay v d bits base ambient sourceRounds gates reports π (protocolPreparationJobs lam C) tapes keys) :
    let x := commonInput lam C
    let start := front.rounds x+1+protocolFourDistillationRounds lam C
    let count := protocolGadgetTerminalRounds lam C
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let pub := R.originalRosterPublicDecorationNext (V.msgBound x)
    past.length = start →
    FourRosterReplay.rounds (protocolPreparationJobs lam C) d = protocolFourDistillationRounds lam C →
    beforeCCZ.rounds x ≤ prior.rounds x →
    (∀ τ, τ.length < prior.rounds x → V.next (V.view x tape τ) = prior.next (prior.view x tape τ)) →
    (front.output (front.view x tape (past.take (front.rounds x)))).isSome = true →
    (∀ τ, past <+: τ → context (beforeCCZ.view x tape τ) = FourRosterReplay.contextWord v d bits base sourceRounds π
      (protocolPreparationJobs lam C) tapes keys) →
    bounds x = tup [unary ambient,unary gates,unary reports] → 2*(3*7^v) ≤ gates →
    (∀ i : Fin (FourRosterReplay.rounds (protocolPreparationJobs lam C) d),
      R.literalVerdicts (front := front) (V := beforeCCZ) x past i.val = true) →
    (∀ a : Path P start count,
      let tail := adaptiveResourceHistory P pub start count a []
      adaptiveResourceHistory P next start count a past = past++tail ∧
      adaptivePathKraus P next start count a past = adaptivePathKraus P pub start count a [] ∧
      beforeCCZ.output (beforeCCZ.view x tape (past++tail)) = some []) ∧
    (∑ a : Path P start count, (adaptivePathKraus P pub start count a [])ᴴ *
      adaptivePathKraus P pub start count a []) = 1 := by
  intro x start count next pub hPast hRounds hBefore hNextPrior hFront hContext hBounds hGates hFour
  obtain ⟨hPass,hSend⟩ := R.literalDecorationPath hCB hState hRoute hTerminal hTerminalRoute lam C tape past
    hPast hRounds hFront hContext hBounds hGates hFour
  have hStop : beforeCCZ.rounds x = start+count := by
    rw [hCCZ.2.2.2.1 lam C,protocolFourAndGadgetRounds]
    exact (Nat.add_assoc _ _ _).symm
  have hPublic (tail : Transcript) (ht : tail.length < count) :
      next (past++tail) = pub tail := by
    have hShort : (past++tail).length < beforeCCZ.rounds x := by
      rw [List.length_append,hPast,hStop]
      exact Nat.add_lt_add_left ht _
    have ht' : tail.length < (gadgetTerminalJobIndices (protocolPreparationJobs lam C)).length := ht
    unfold next pub FourRosterReplay.originalRosterPublicDecorationNext
    rw [hNextPrior _ (hShort.trans_le hBefore),hCCZ.2.2.2.2.1 x tape _ hShort,hSend tail ht,dif_pos ht']
  refine ⟨?_,adaptivePathKraus_gram P pub start count []⟩
  intro a tail
  have hRecord := adaptiveResourceHistoryKraus_prefixShift P next pub past count hPublic start a
  refine ⟨hRecord.1,hRecord.2,hPass tail ?_⟩
  simp only [tail,adaptiveResourceHistory_length,List.length_nil,Nat.zero_add]
  rfl

end QSampVerif.HNTest.NativeMeasurement

end


