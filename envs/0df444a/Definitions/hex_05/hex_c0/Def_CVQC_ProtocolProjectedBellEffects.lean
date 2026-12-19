-- Prove2me | Definitions.hex_05.hex_c0.Def_CVQC_ProtocolProjectedBellEffects
-- name    : CVQC_ProtocolProjectedBellEffects
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T02:54:39.877116+00:00
-- url     : https://prove2.me/theorems/05c0b605-bc8e-5b6b-ae56-2a3792eac6c4
-- title:
--   Common projected Bell continuation effect
-- statement:
--   For a fixed physical Bell reply, checked label selections that pass the guard have the same accepted continuation. The associated common effect is positive and contractive, and rejected selections contribute zero.
--
--   Formal sources
--
--   - [Lem_QSampVerif_ProtocolNativeBellProjectedSuffix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeBellProjectedSuffix.lean)
--   - [Lem_QSampVerif_ProtocolNativeBellCommonEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeBellCommonEffect.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeBellProjectedSuffix.lean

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

import Definitions.hex_91.hex_3f.Def_CVQC_StatePreparation_0332ab8b40


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeBellProjectedSuffix


set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript

/-- With the same original Bell reply and verdict, changing only the
checked source tag labels preserves the full accepted continuation. -/
theorem ProtocolNativeSourceProjectedCallbacks.weightedEffect_afterBell_eq
    {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hProjected : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (leftTape rightTape : Str) (left right : Transcript) (bell : Str × Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length leftTape)
    let N := rspAttemptCount p.calibration p.modes.length p.defect
    let first := 2*N+1
    let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
    let raw (tr : Transcript) := tr.map fun row => row.2.take (V.msgBound x)
    let log (tape : Str) (tr : Transcript) := rspVerifierPrefixLog S p.security p.depth p.bits p.calibration p.defect p.modes
      (sourceFirstDecoder p.evalCode) tape (raw tr)
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    left.length = 2*N → right.length = 2*N → first ≤ V.rounds x →
    leftTape.drop sourceBits = rightTape.drop sourceBits →
    (log leftTape left).computationLabels = (log rightTape right).computationLabels →
    (∀ side : NeZero p.side,
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) leftTape (raw (left++[bell])) =
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) rightTape (raw (right++[bell]))) →
    nativeAcceptedWeightedEffect P (next leftTape) (out leftTape) first (V.rounds x-first) (left++[bell]) weight =
      nativeAcceptedWeightedEffect P (next rightTape) (out rightTape) first (V.rounds x-first) (right++[bell]) weight := by
  intro x p N first sourceBits raw log next out hLeft hRight hClock hTape hLabels hBell
  let allowed (tail : Transcript) := tail.head? = some bell
  have hAppend (tail extra : Transcript) (ht : allowed tail) : allowed (tail++extra) := by
    cases tail with
    | nil => cases ht
    | cons row rest => exact ht
  have hTake (tail : Transcript) (k : ℕ) (ht : allowed tail) (hk : 0 < k) : allowed (tail.take k) := by
    cases tail with
    | nil => cases ht
    | cons row rest =>
      cases k with
      | zero => simp at hk
      | succ k => exact ht
  have hFirst (past tail : Transcript) (hp : past.length = 2*N) (ht : allowed tail) :
      (past++tail).take first = past++[bell] := by
    cases tail with
    | nil => cases ht
    | cons row rest =>
      have hRow : row = bell := Option.some.inj ht
      subst row
      rw [List.take_append,List.take_of_length_le (hp.symm ▸ Nat.le_succ (2*N)),hp]
      change past ++ (bell::rest).take (2*N+1-2*N) = _
      rw [show 2*N+1-2*N = 1 by omega]
      rfl
  have h := hProjected lam C leftTape rightTape left right allowed hAppend hTake hLeft hRight hTape
    (fun he => by change none = some bell at he; cases he) hLabels
  have hEq := h (fun tail side ht _ => by rw [hFirst left tail hLeft ht,hFirst right tail hRight ht]; exact hBell side)
  let after := V.rounds x-first
  have hClockEq : V.rounds x-2*N = after+1 := by unfold after first at *; omega
  have hReadOut (tr : Transcript) (ha : (out leftTape tr).isSome = true) :
      (V.output (V.view x leftTape tr)).isSome = true := by
    cases he : V.output (V.view x leftTape tr) with
    | none => simp [out,he] at ha
    | some _ => rfl
  apply nativeAcceptedWeightedEffect_congr_accepting_suffix
  · intro tail hLen hCan
    obtain ⟨extra,hExtra,hAccepted⟩ := hCan
    have hSize : (bell::tail).length < V.rounds x-2*N := by
      rw [hClockEq,List.length_cons]
      exact Nat.succ_lt_succ hLen
    have hMore : ((bell::tail)++extra).length = V.rounds x-2*N := by
      rw [hClockEq,List.cons_append,List.length_cons,hExtra]
    have hAcc : (V.output (V.view x leftTape (left++(bell::tail)++extra))).isSome = true := by
      exact hReadOut _ (by simpa only [List.append_assoc,List.singleton_append] using hAccepted)
    have he := hEq.2 (bell::tail) rfl hSize ⟨extra,hMore,hAcc⟩
    simpa only [next,List.append_assoc,List.singleton_append] using congrArg (List.take (V.msgBound x)) he
  · intro tail hLen
    have he := hEq.1 (bell::tail) rfl (by rw [List.length_cons,hLen,hClockEq])
    simpa only [out,List.append_assoc,List.singleton_append] using congrArg (fun z : Option Str => z.bind decode) he

/-- Compare the genuine accepted continuation of two realized source
logs at the same physical Bell reply. The two score-and-Bell
predicates may be evaluated directly on their grouped private logs. -/
theorem ProtocolNativeSourceProjectedCallbacks.weightedEffect_realizedBell_eq
    {S : QFHEScheme} {b : ℕ} {V : ClassicalVerifier}
    {suffix offset : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hProjected : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (wL wR : Str × Transcript) (later : Str)
    (logL logR : RSPAttemptLog) (bell : Str × Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length wL.1)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let first := 2*N+1
    let report := bell.2.take (V.msgBound x)
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    ProtocolSourceLogRealized S p (V.msgBound x) later logL wL →
    ProtocolSourceLogRealized S p (V.msgBound x) later logR wR →
    first ≤ V.rounds x →
    logL.computationLabels = logR.computationLabels →
    (∀ side : NeZero p.side,
      (rspAttemptChecks p.calibration p.defect K logL && @rspTagReplyAccepted p.side side logL report) =
      (rspAttemptChecks p.calibration p.defect K logR && @rspTagReplyAccepted p.side side logR report)) →
    nativeAcceptedWeightedEffect P (next wL.1) (out wL.1) first (V.rounds x-first) (wL.2++[bell]) weight =
      nativeAcceptedWeightedEffect P (next wR.1) (out wR.1) first (V.rounds x-first) (wR.2++[bell]) weight := by
  intro x p K N first report next out hL hR hClock hLabels hPass
  have hTape := hL.2.1.trans hR.2.1.symm
  refine hProjected.weightedEffect_afterBell_eq P decode weight lam C wL.1 wR.1 wL.2 wR.2 bell
    hL.1 hR.1 hClock hTape ?_ ?_
  · exact (congrArg RSPAttemptLog.computationLabels hL.2.2).trans (hLabels.trans
      (congrArg RSPAttemptLog.computationLabels hR.2.2).symm)
  · intro side
    let test (tape : Str) (past : Transcript) :=
      @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
        (sourceFirstDecoder p.evalCode) tape ((past++[bell]).map fun row => row.2.take (V.msgBound x))
    have hOne (tape : Str) (tr : Transcript) (log : RSPAttemptLog)
        (h : ProtocolSourceLogRealized S p (V.msgBound x) later log (tape,tr)) :
        test tape tr = (rspAttemptChecks p.calibration p.defect K log && @rspTagReplyAccepted p.side side log report) := by
      unfold test
      simp only [List.map_append,List.map_singleton]
      have hLen : (tr.map fun row => row.2.take (V.msgBound x)).length = 2*N := by simpa only [List.length_map] using h.1
      have he := @rspVerifierAccepted_append_completedBell S p.security p.depth p.bits p.calibration p.defect p.side side
        p.modes (sourceFirstDecoder p.evalCode) tape (tr.map fun row => row.2.take (V.msgBound x)) report hLen
      change _ = (rspAttemptChecks p.calibration p.defect K (protocolSourceLogOf S p (V.msgBound x) tape tr) &&
        @rspTagReplyAccepted p.side side (protocolSourceLogOf S p (V.msgBound x) tape tr) report) at he
      exact he.trans (congrArg (fun q => rspAttemptChecks p.calibration p.defect K q &&
        @rspTagReplyAccepted p.side side q report) h.2.2)
    exact (hOne wL.1 wL.2 logL hL).trans ((hPass side).trans (hOne wR.1 wR.2 logR hR).symm)

/-- A failed original Bell parity test has zero accepted suffix effect
for every later test and every original raw realization of the source log. -/
theorem protocolWeightedEffect_afterBell_zero_of_tagReject
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (lam : ℕ) (C : TargetCircuit) (w : Str × Transcript) (later : Str)
    (log : RSPAttemptLog) (bell : Str × Str) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length w.1)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let first := 2*N+1
    let report := bell.2.take (V.msgBound x)
    let next (tape : Str) (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let out (tape : Str) (tr : Transcript) := (V.output (V.view x tape tr)).bind decode
    ProtocolSourceLogRealized S p (V.msgBound x) later log w →
    first ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    (∀ side : NeZero p.side, @rspTagReplyAccepted p.side side log report = false) →
    nativeAcceptedWeightedEffect P (next w.1) (out w.1) first (V.rounds x-first) (w.2++[bell]) weight = 0 := by
  intro x p K N first report next out hReal hClock hFrontLen hTag
  have hLen : (w.2++[bell]).length = first := by rw [List.length_append,List.length_singleton,hReal.1]
  apply nativeAcceptedWeightedEffect_zero_of_suffix
  intro tail hTail
  let tr := w.2++[bell]++tail
  have hTr : tr.length = V.rounds x := by
    change (w.2++[bell]++tail).length = _
    rw [List.length_append,hLen,hTail]
    omega
  change (V.output (V.view x w.1 tr)).bind decode = none
  cases he : V.output (V.view x w.1 tr) with
  | none => rfl
  | some word =>
    have hPos := (protocolPreparationFrontSetup_valid (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length w.1)).2.2.2.1
    let side : NeZero p.side := ⟨hPos.ne'⟩
    have hLenFull : front.rounds (commonInput lam C) ≤ tr.length := hFrontLen.trans_eq hTr.symm
    have hOutput : (V.output (V.view (commonInput lam C) w.1 tr)).isSome = true := by
      change (V.output (V.view x w.1 tr)).isSome = true
      rw [he]
      rfl
    have hGuard := protocolFinalAccept_implies_sourceGuard hFront hPrior hCap lam C w.1 tr hLenFull hOutput side
    let raw (past : Transcript) := past.map fun row => row.2.take (V.msgBound x)
    have hTake : tr.take first = w.2++[bell] := by
      change ((w.2++[bell])++tail).take first = _
      rw [← hLen,List.take_append_length]
    change @rspVerifierAccepted S p.security p.depth p.bits p.calibration p.defect p.side side p.modes
      (sourceFirstDecoder p.evalCode) w.1 (raw (tr.take first)) = true at hGuard
    rw [hTake] at hGuard
    simp only [raw,List.map_append,List.map_singleton] at hGuard
    have hRawLen : (raw w.2).length = 2*N := by simpa only [raw,List.length_map] using hReal.1
    have hEq := @rspVerifierAccepted_append_completedBell S p.security p.depth p.bits p.calibration p.defect p.side side
      p.modes (sourceFirstDecoder p.evalCode) w.1 (raw w.2) report hRawLen
    change _ = (rspAttemptChecks p.calibration p.defect K (protocolSourceLogOf S p (V.msgBound x) w.1 w.2) &&
      @rspTagReplyAccepted p.side side (protocolSourceLogOf S p (V.msgBound x) w.1 w.2) report) at hEq
    rw [hReal.2.2,hTag side,Bool.and_false] at hEq
    exact Bool.noConfusion (hEq.symm.trans hGuard)

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeBellCommonEffect


set_option autoImplicit false
set_option maxRecDepth 11700
set_option maxHeartbeats 4600000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript TriorthogonalCCZ
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- For one fixed physical Bell reply, all passing selections of the
checked tags use the same original continuation. The common effect is
positive and contractive, and the rejected selections contribute zero. -/
theorem protocolNativeBellCommonEffect
    {S : QFHEScheme} {b : ℕ} {front V : ClassicalVerifier}
    {suffix setup offset config source : Str → Str} {family : ℕ → TargetCircuit → PublicSource}
    (hFront : ProtocolPreparationFrontSpec S b suffix front setup offset config source family)
    (hProj : ProtocolNativeSourceProjectedCallbacks S b V suffix offset family)
    (hPrior : ∀ lam C tape tr, let x := commonInput lam C
      (V.output (V.view x tape tr)).isSome = true →
        (front.output (front.view x tape (tr.take (front.rounds x)))).isSome = true)
    (hCap : V.msgBound = front.msgBound)
    {O : Type*} [Fintype O] [DecidableEq O] (P : Prover) (decode : Str → Option O) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1)
    (lam : ℕ) (C : TargetCircuit) (base : Str) (bell : Str × Str)
    {I : Type*} (log : I → RSPAttemptLog) (w : I → Str × Transcript) :
    let x := commonInput lam C
    let p := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
      (protocolRosterPlansFromTape lam C (offset x).length base)
    let K := p.modes.length
    let N := rspAttemptCount p.calibration K p.defect
    let first := 2*N+1
    let later := base.drop (N*rspAttemptCoinWidth S p.security p.depth p.bits)
    let report := bell.2.take (V.msgBound x)
    ∀ (side : NeZero p.side),
    (∀ i, ProtocolSourceLogRealized S p (V.msgBound x) later (log i) (w i)) →
    (∀ i, rspAttemptChecks p.calibration p.defect K (log i) = true) →
    (∀ i j, (log i).computationLabels = (log j).computationLabels) →
    first ≤ V.rounds x → front.rounds x ≤ V.rounds x →
    let E (i : I) := nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x (w i).1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x (w i).1 tr)).bind decode)
      first (V.rounds x-first) ((w i).2++[bell]) weight
    ∃ M : Matrix (Qubits P.n) (Qubits P.n) ℂ,
      IndependentEnsembleHybrid.IsEffect M ∧
      ∀ i, E i = if @rspTagReplyAccepted p.side side (log i) report then M else 0 := by
  intro x p K N first later report side hReal hScore hLabels hClock hRounds E
  let accept (i : I) := @rspTagReplyAccepted p.side side (log i) report
  let sourceBits := N*rspAttemptCoinWidth S p.security p.depth p.bits
  let pOf (seed : Str) := protocolPreparationFrontSetup (family lam C) b lam C (suffix x).length
    (protocolRosterPlansFromTape lam C (offset x).length seed)
  have hSource : sourceBits ≤ (offset x).length := hFront.sourceCoins_le_preparationOffset lam C base
  have hSetup (i : I) : pOf (w i).1 = p := by
    have he := protocolRosterPlansFromTape_eq_of_drop lam C sourceBits (offset x).length (w i).1 base hSource (hReal i).2.1
    unfold pOf p
    rw [he]
  let solve (p' : RSPPublicSetup) (w' : Str × Transcript) (log' : RSPAttemptLog) :=
    let first' := 2*rspAttemptCount p'.calibration p'.modes.length p'.defect+1
    let later' := base.drop (rspAttemptCount p'.calibration p'.modes.length p'.defect*rspAttemptCoinWidth S p'.security p'.depth p'.bits)
    ProtocolSourceLogRealized S p' (V.msgBound x) later' log' w' →
    first' ≤ V.rounds x →
    (∀ s' : NeZero p'.side, @rspTagReplyAccepted p'.side s' log' report = false) →
    nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x w'.1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x w'.1 tr)).bind decode)
      first' (V.rounds x-first') (w'.2++[bell]) weight = 0
  have hZero (i : I) (hi : accept i = false) : E i = 0 := by
    have hg : solve (pOf (w i).1) (w i) (log i) := by
      intro h hClock' hTag'
      exact protocolWeightedEffect_afterBell_zero_of_tagReject hFront hPrior hCap P decode weight lam C (w i) _ (log i)
        bell h hClock' hRounds hTag'
    rw [hSetup i] at hg
    exact hg (hReal i) hClock (fun s' => (congrArg (fun s₀ : NeZero p.side =>
      @rspTagReplyAccepted p.side s₀ (log i) report) (Subsingleton.elim s' side)).trans hi)
  let compare (p' : RSPPublicSetup) (i j : I) :=
    let first' := 2*rspAttemptCount p'.calibration p'.modes.length p'.defect+1
    ProtocolSourceLogRealized S p' (V.msgBound x) later (log i) (w i) →
    ProtocolSourceLogRealized S p' (V.msgBound x) later (log j) (w j) →
    first' ≤ V.rounds x →
    (∀ s' : NeZero p'.side,
      (rspAttemptChecks p'.calibration p'.defect p'.modes.length (log i) && @rspTagReplyAccepted p'.side s' (log i) report) =
      (rspAttemptChecks p'.calibration p'.defect p'.modes.length (log j) && @rspTagReplyAccepted p'.side s' (log j) report)) →
    nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x (w i).1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x (w i).1 tr)).bind decode)
      first' (V.rounds x-first') ((w i).2++[bell]) weight =
    nativeAcceptedWeightedEffect P
      (fun tr => (V.next (V.view x (w j).1 tr)).take (V.msgBound x))
      (fun tr => (V.output (V.view x (w j).1 tr)).bind decode)
      first' (V.rounds x-first') ((w j).2++[bell]) weight
  have hSame (i j : I) (hi : accept i = true) (hj : accept j = true) : E i = E j := by
    have h : compare (pOf (w i).1) i j := by
      intro hLi hRj hClock' hPass
      exact hProj.weightedEffect_realizedBell_eq P decode weight lam C (w i) (w j) later (log i) (log j)
        bell hLi hRj hClock' (hLabels i j) hPass
    rw [hSetup i] at h
    apply h (hReal i) (hReal j) hClock
    intro s'
    have hi' : @rspTagReplyAccepted p.side s' (log i) report = true := hi
    have hj' : @rspTagReplyAccepted p.side s' (log j) report = true := hj
    rw [hScore i,hScore j,hi',hj']
  by_cases hPassed : ∃ i, accept i = true
  · obtain ⟨i,hi⟩ := hPassed
    refine ⟨E i,nativeAcceptedWeightedEffect_isEffect P _ _ first (V.rounds x-first) ((w i).2++[bell]) weight hWeight,?_⟩
    intro j
    change E j = if accept j then E i else 0
    cases hJ : accept j
    · exact hZero j hJ
    · exact hSame j i hJ hi
  · refine ⟨0,?_,?_⟩
    · let _ : DecidableEq (Qubits P.n) := Classical.decEq _
      exact ⟨Matrix.PosSemidef.zero,by rw [sub_zero]; exact Matrix.PosSemidef.one⟩
    · intro i
      have hi : accept i = false := Bool.eq_false_of_not_eq_true (fun h => hPassed ⟨i,h⟩)
      change E i = if accept i then 0 else 0
      rw [hi]
      exact hZero i hi

end QSampVerif.HNTest.NativeMeasurement

end


