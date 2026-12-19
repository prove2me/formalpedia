-- Prove2me | Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8
-- name    : CVQC_TargetCircuit_c63114bac8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:37:45.371544+00:00
-- url     : https://prove2.me/theorems/3cc5642d-2698-532a-be32-8e5eb4dc03b2
-- title:
--   Target CCZ Member Persistence
-- statement:
--   - **Target CCZ Member Persistence.** Once a direct target check writes its private and public bits, every later typed transition preserves the whole control cell.
--   - **Target CCZ Pauli.** The actual authenticated input of a single addressed CCZ cut, including its original loaded resources and all surviving registers.
--   - **Target Live Trajectory.** The live table follows the chronological placement and private pad of every logical target wire. A successful write replaces both fields.
--   - **Target Live Z.** Emit the terminal Z command from the current packet, on the same ordered physical addresses its authenticated reply will use.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetCCZMemberPersistence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZMemberPersistence.lean), [Lem_QSampVerif_ProtocolTargetCCZPauli](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZPauli.lean), [Lem_QSampVerif_ProtocolTargetLiveTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetLiveTrajectory.lean), [Lem_QSampVerif_ProtocolTargetLiveZ](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetLiveZ.lean), [Lem_QSampVerif_ProtocolTargetTerminalLiteralPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalLiteralPads.lean), [Lem_QSampVerif_ProtocolTargetGoodTerminal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGoodTerminal.lean), [Lem_QSampVerif_ProtocolTargetCompiledReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCompiledReplay.lean), [Lem_QSampVerif_ProtocolTargetGoodTerminalOriginal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGoodTerminalOriginal.lean), [Lem_QSampVerif_ProtocolTargetCCZRootOrdinal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZRootOrdinal.lean), [Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript.lean), [Lem_QSampVerif_ProtocolTargetCCZRootFromView](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZRootFromView.lean), [Lem_QSampVerif_ProtocolTargetCCZPrepareRequest](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZPrepareRequest.lean), [Lem_QSampVerif_ProtocolTargetCCZSurvivorGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZSurvivorGeometry.lean), [Lem_QSampVerif_ProtocolTargetInitialGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetInitialGeometry.lean), [Lem_QSampVerif_ProtocolTargetChartTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetChartTransport.lean), [Lem_QSampVerif_ProtocolTargetTypedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTypedReplay.lean), [Lem_QSampVerif_ProtocolTargetGoodTerminalChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGoodTerminalChart.lean), [Lem_QSampVerif_ProtocolTargetPacketPadProducts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetPacketPadProducts.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZMemberPersistence.lean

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

import Definitions.hex_b7.hex_86.Def_CVQC_TargetCircuit_e12906e8ac
import Definitions.hex_7f.hex_83.Def_CVQC_Authentication_838a0334e1
import Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
import Definitions.hex_c6.hex_69.Def_CVQC_CCZ_0dd1f4457c
import Definitions.hex_2a.hex_73.Def_CVQC_QuantumCircuits_adf97e4abc
import Definitions.hex_29.hex_be.Def_CVQC_CCZ_327d912a8b
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_52.hex_e3.Def_CVQC_TargetCircuit_dbf5398667
import Definitions.hex_67.hex_73.Def_CVQC_QuantumCircuits_0e2eed3029
import Definitions.hex_e0.hex_b3.Def_CVQC_CCZ_7711395015
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_8d.hex_fc.Def_CVQC_CCZ_320db217f8
import Definitions.hex_1b.hex_e3.Def_CVQC_Protocol_442e379f74
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZMemberPersistence


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ

/-- Once a direct target check writes its private and public bits, every
later typed transition preserves the whole control cell. -/
theorem targetCCZNativeAdvance_preservesControl {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (r : ℕ) (raw : Str) (s t : NativeCCZKeyState v) (g : Fin 3)
    (hPast : ((![1,5,7] : Fin 3 → Fin 10) g).val < r)
    (hStep : targetCCZNativeAdvance G fallback split tracks π order r raw s = some t) :
    t.controls[g.val]? = s.controls[g.val]? := by
  have hr : r < 10 := by
    by_contra! h
    simp [targetCCZNativeAdvance,h] at hStep
  let stage : Fin 10 := ⟨r,hr⟩
  let cell := targetCCZControlOrdinal stage
  change ((![1,5,7] : Fin 3 → Fin 10) g).val < stage.val at hPast
  have hMiss : stage.val = 1 ∨ stage.val = 5 ∨ stage.val = 7 → cell.val ≠ g.val := by
    intro h
    rcases h with h | h | h
    · have he : stage = 1 := Fin.ext h
      rw [he] at hPast
      fin_cases g <;> contradiction
    · have he : stage = 5 := Fin.ext h
      change (targetCCZControlOrdinal stage).val ≠ g.val
      rw [he] at hPast ⊢
      fin_cases g <;> first | decide | contradiction
    · have he : stage = 7 := Fin.ext h
      change (targetCCZControlOrdinal stage).val ≠ g.val
      rw [he] at hPast ⊢
      fin_cases g <;> first | decide | contradiction
  unfold targetCCZNativeAdvance at hStep
  rw [dif_pos hr] at hStep
  exact nativeCCZUseAdvance_control_at split tracks π stage (targetCCZPlacedUse G fallback split tracks
    (s.verifierState.member 0 0) stage) s t raw (s.verifierState.privateControl 0 0 cell) (order cell) cell.val g.val hMiss hStep

/-- Once a member is used by an original controlled cut, no later successful
target transition can change its selection. -/
theorem targetCCZNativeAdvance_preservesMember {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (r : ℕ) (raw : Str) (s t : NativeCCZKeyState v) (g : Fin 3)
    (hPast : (cczUseControlCut g).val ≤ r) (hStep : targetCCZNativeAdvance G fallback split tracks π order r raw s = some t) :
    t.verifierState.member 0 0 g = s.verifierState.member 0 0 g := by
  have hDirect : ((![1,5,7] : Fin 3 → Fin 10) g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
  have h := targetCCZNativeAdvance_preservesControl G fallback split tracks π order r raw s t g (hDirect.trans_le hPast) hStep
  have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
  unfold NativeCCZVerifierState.member
  rw [hIndex]
  change ((t.controls[g.val]?).getD []).getD 1 false = ((s.controls[g.val]?).getD []).getD 1 false
  rw [h]

/-- On an accepted target segment, the complete control cells agree with
each earlier state after the corresponding direct check. -/
theorem targetCCZNativeCompleted_control_agrees {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (seed : NativeCCZKeyState v) (raw : ℕ → Str) (k n : ℕ) (g : Fin 3)
    (hKnown : ((![1,5,7] : Fin 3 → Fin 10) g).val < k) (hKn : k ≤ n) :
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order r (raw r))
    let current (j : ℕ) := (List.range j).foldl advance (some seed)
    ∀ s t : NativeCCZKeyState v, current k = some s → current n = some t →
      s.controls[g.val]? = t.controls[g.val]? := by
  intro advance current s t hStart hFinish
  induction n generalizing t with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hKn
    rw [hk,hFinish,Option.some.injEq] at hStart
    rw [hStart]
  | succ n ih =>
    by_cases hk : k = n+1
    · rw [hk,hFinish,Option.some.injEq] at hStart
      rw [hStart]
    · have hn : k ≤ n := by omega
      have hSucc : current (n+1) = advance (current n) n := by
        unfold current
        rw [List.range_succ,List.foldl_append]
        rfl
      rw [hSucc] at hFinish
      cases hMid : current n with
      | none => rw [hMid] at hFinish; contradiction
      | some u =>
        rw [hMid] at hFinish
        exact (ih hn u hMid).trans (targetCCZNativeAdvance_preservesControl G fallback split tracks π order n (raw n) u t g
          (hKnown.trans_le hn) hFinish).symm

/-- On a completed target transcript, the final member table agrees with
every earlier cut on all choices available by that cut. -/
theorem targetCCZNativeCompleted_member_agrees {v base height ambient : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (seed : NativeCCZKeyState v) (raw : ℕ → Str) (k n : ℕ) (g : Fin 3)
    (hKnown : (cczUseControlCut g).val ≤ k) (hKn : k ≤ n) :
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order r (raw r))
    let current (j : ℕ) := (List.range j).foldl advance (some seed)
    ∀ s t : NativeCCZKeyState v, current k = some s → current n = some t →
      s.verifierState.member 0 0 g = t.verifierState.member 0 0 g := by
  intro advance current s t hStart hFinish
  have hDirect : ((![1,5,7] : Fin 3 → Fin 10) g).val < (cczUseControlCut g).val := by fin_cases g <;> decide
  have h := targetCCZNativeCompleted_control_agrees G fallback split tracks π order seed raw k n g
    (hDirect.trans_le hKnown) hKn s t hStart hFinish
  have hIndex : NativeCCZVerifierState.controlIndex 0 0 g = g.val := by fin_cases g <;> rfl
  unfold NativeCCZVerifierState.member
  rw [hIndex]
  change ((s.controls[g.val]?).getD []).getD 1 false = ((t.controls[g.val]?).getD []).getD 1 false
  rw [h]

/-- The actual per-cut member table and original padded records of a
successful target replay produce the native ten-cut bank operator. -/
theorem targetCCZSharedUsePrefix_ofReplay {v base height ambient gates reports : ℕ} {roster : List Str}
    {A : TargetCCZAuxiliaryBank v base height roster} {incoming : Fin 6 → Str}
    (G : TargetCCZInjectionGeometry A incoming ambient) (fallback : Fin 6 → NativeRosterKeyOrigin v roster)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (order : Fin 3 → Bool) (seed : NativeCCZKeyState v) (raw : CCZGlobalPreparationLayout.UseBankReports v)
    (hCount : ∀ s, (cczUseReadWord s).length*(3*7^v) ≤ reports)
    (hGates : ∀ s, (cczUseReadGateWord s).length*(3*7^v) ≤ gates) (ψ : QState ambient) (cut : Fin 11)
    (states : Fin 11 → NativeCCZKeyState v) :
    let pad (s : Fin 10) := List.ofFn (paddedOutcome (hCount s) ((nativeRawPacketEquiv v (cczUseReadWord s).length).symm (raw s)))
    let reply (j : ℕ) := if hj : j < 10 then pad ⟨j,hj⟩ else []
    let advance (s : Option (NativeCCZKeyState v)) (r : ℕ) := s.bind (targetCCZNativeAdvance G fallback split tracks π order r (reply r))
    (∀ j : Fin 11, (List.range j.val).foldl advance (some seed) = some (states j)) →
    let member (s : Fin 10) := (states s.castSucc).verifierState.member 0 0
    let chosen := (states (Fin.last 10)).verifierState.member 0 0
    targetCCZSharedUsePrefix G.place split tracks member raw hCount hGates ψ cut =
      nativeLocalUsePrefix split tracks chosen 0 raw (targetCCZLocalBankPlace G.place) ψ cut := by
  intro pad reply advance hAt member chosen
  refine targetCCZSharedUsePrefix_eq_local G.place split tracks member chosen ?_ raw hCount hGates ψ cut
  intro s g hKnown
  exact targetCCZNativeCompleted_member_agrees G fallback split tracks π order seed reply s.val 10 g hKnown s.isLt.le
    (states s.castSucc) (states (Fin.last 10)) (hAt s.castSucc) (hAt (Fin.last 10))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZPauli


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection NativeFixedTranscript Distillation TriorthogonalCCZ
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate2_TargetCCZGroupWord (v : ℕ) (s : Fin 10) :=
  NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- The actual authenticated input of a single addressed CCZ cut,
including its original loaded resources and all surviving registers. -/
noncomputable def targetCCZPauliPlainInput {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ) :
    cvqcPrivate2_TargetCCZGroupWord v s × NativeUseRegister v split tracks s.succ Ref → ℂ :=
  nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ nativeUseClearBoundary v split tracks b s.castSucc ψ

/-- All ten CCZ cuts of the native Pauli expansion have the exact
decoded working-register action at their original chronological
positions. The same ciphertext operator can act on the entire survivor
and retain every original raw reply. -/
theorem targetCCZNativePauli_lowWeight {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (q : cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s) (y : cvqcPrivate2_TargetCCZGroupWord v s)
    (hY : y ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : nativeUseGroupLowWeight v (nativeUseLayerGroup s) q)
    (F : (cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s) →
      Matrix B (NativeUseRegister v split tracks s.succ Ref) ℂ) :
    retainedDecodedPauliBranch F y q *ᵥ targetCCZPauliPlainInput v split tracks π b s ψ =
      (PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) * nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) q y) •
        (F q *ᵥ nativeUseClearBoundary v split tracks b s.succ (nativeUseGroupedLogicalStep b s ψ)) := by
  rw [nativePacketDecodedPauliBranch_apply]
  have h := nativeUseClearStep v split tracks π b s ψ q y hY hLow
  have hRow : (fun r => targetCCZPauliPlainInput v split tracks π b s ψ (y+q.1,r)) =
      nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) q y •
        nativeUseClearBoundary v split tracks b s.succ (nativeUseGroupedLogicalStep b s ψ) := by
    rw [← h]
    funext r
    exact (@nativeMeasuredWordSlice_mulVec _ (NativeUseRegister v split tracks s.succ Ref)
      _ instDecidableEqProd _ _ _).symm
  rw [hRow,Matrix.mulVec_smul,smul_smul]

/-- Every measured trap in the ten-cut CCZ schedule is a genuine zero
of the native Pauli coefficient's accepted plaintext row. Arbitrary
ciphertext operators and full raw transcript retention preserve it. -/
theorem targetCCZNativePauli_trapZero {Ref B : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (s : Fin 10)
    (ψ : Qubits (nativeUseWorkingCount s.castSucc) → Ref → ℂ)
    (q : cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s) (y : cvqcPrivate2_TargetCCZGroupWord v s)
    (hY : y ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup s) q)
    (F : (cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s) →
      Matrix B (NativeUseRegister v split tracks s.succ Ref) ℂ) :
    retainedDecodedPauliBranch F y q *ᵥ targetCCZPauliPlainInput v split tracks π b s ψ = 0 := by
  rw [nativePacketDecodedPauliBranch_apply]
  have h := nativeUseClearStep_trap_zero v split tracks π b s ψ q y hY hTrap
  have hRow : (fun r => targetCCZPauliPlainInput v split tracks π b s ψ (y+q.1,r)) = 0 := by
    rw [← h]
    funext r
    exact (@nativeMeasuredWordSlice_mulVec _ (NativeUseRegister v split tracks s.succ Ref)
      _ instDecidableEqProd _ _ _).symm
  rw [hRow,Matrix.mulVec_zero,smul_zero]

/-- Insert the original clipped reply in the H, controlled-Bell, or direct
slot used by this grouped CCZ decoder. Other reply slots are immaterial
at the selected cut. -/
def targetCCZGroupRawRecord (v : ℕ) (g : NativeUseGroup) (raw : Str) : UseRawRecord v :=
  match g with
  | .hadamard _ => (fun _ => nativeBellRawPair (pairs := 1) (fun i => raw.getD i.val false) 0,default)
  | .controlled _ => (default,(fun _ j => nativeBellRawPair (pairs := 8) (fun i => raw.getD i.val false) j),default)
  | .direct _ => (default,default,fun _ => nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0)

/-- The physical measured word of an arbitrary native prover reply at
this original CCZ cut, using the actual clipped report prefix. -/
def targetCCZGroupNativeSelector (v : ℕ) (g : NativeUseGroup) (cap : ℕ) {reports : ℕ} (raw : Qubits reports) :
    NativeMeasuredWord (g.width v) :=
  nativeUseRawGroupEquiv v (targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)) g

private def cvqcPrivate2_targetCCZOriginalWordPads (v : ℕ) (g : NativeUseGroup) :
    g.measuredPads v ≃ NativeMeasuredWord (g.width v) × NativeMeasuredWord (g.width v) :=
  match g with
  | .hadamard _ =>
    let e := (Equiv.funUnique (Fin 1) (Pad (Positions v))).symm
    (e.prodCongr e).trans (physicalBellPadEquiv v 1)
  | .controlled _ => physicalBellPadEquiv v 8
  | .direct d => directWordPadEquiv v (if d = 0 then .x else .z)

private theorem cvqcPrivate2_targetCCZOriginalWordPads_apply (v : ℕ) (g : NativeUseGroup) (p : g.measuredPads v) :
    cvqcPrivate2_targetCCZOriginalWordPads v g p = g.physicalWordPad v p := by
  cases g with
  | hadamard h => exact physicalBellPadEquiv_apply v 1 (fun _ => p.1) (fun _ => p.2)
  | controlled c => exact physicalBellPadEquiv_apply v 8 p.1 p.2
  | direct d => rfl

theorem targetCCZGroupNativeSelector_accept {reports : ℕ} (v cap : ℕ) (g : NativeUseGroup)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (raw : Qubits reports) (b : UseDecodedRecord) (p : g.measuredPads v) :
    targetCCZGroupNativeSelector v g cap raw + (g.physicalWordPad v p).1 ∈ nativeUseGroupAcceptSet v π b g ↔
      g.verifierAccepts v π (targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)) b p := by
  let record := targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)
  let cut := loadedNativeUseRound (Out := Unit) (Ref := Unit) v split tracks π g record b 0
  have hAccept := loadedNativeUseRound_accept (Out := Unit) (Ref := Unit) v split tracks π g record b 0 p
  change cut.raw + (g.physicalWordPad v p).1 ∈ cut.accept cut.raw ↔ _ at hAccept
  have hAt : cut.raw = targetCCZGroupNativeSelector v g cap raw := by
    cases g <;> rfl
  rw [show cut.accept cut.raw = nativeUseGroupAcceptSet v π b g from
    loadedNativeUseRound_acceptSet v split tracks π b record g 0 cut.raw,hAt] at hAccept
  exact hAccept

/-- For each literal CCZ cut and original clipped raw report, averaging
the actual original measured masks gives the native diagonal form. The
guard uses the complete original verifier reply width. -/
theorem targetCCZNativeRaw_twirl {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (v cap : ℕ) (g : NativeUseGroup) (s : RoundStep n) (msg : Str) (raw : Qubits s.outW.length)
    (hWidth : g.width v ≤ ((List.ofFn raw).take cap).length)
    (chart : NativeMeasuredWord (g.width v) × A ≃ Qubits n)
    (K : Matrix (NativeMeasuredWord (g.width v) × A) (NativeMeasuredWord (g.width v) × C) ℂ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (π : Equiv.Perm (Positions v))
    (b : UseDecodedRecord)
    (τ : Matrix (NativeMeasuredWord (g.width v) × C) (NativeMeasuredWord (g.width v) × C) ℂ) :
    let W := NativeMeasuredWord (g.width v)
    let original := (cvqcPrivate2_targetCCZOriginalWordPads v g).symm
    let record := targetCCZGroupRawRecord v g ((List.ofFn raw).take cap)
    let accept := nativeUseGroupAcceptSet v π b g
    let M := nativePacketRawRound s (targetCCZGroupNativeSelector v g cap) msg chart raw * K
    let outer := answerOperator s msg raw * K.submatrix chart.symm id
    (Fintype.card (W × W) : ℂ)⁻¹ • (∑ p : W × W,
      if g.width v ≤ ((List.ofFn raw).take cap).length ∧ g.verifierAccepts v π record b (original p) then
        let B : Matrix (Qubits n) (W × C) ℂ := outer * nativePacketInputPad p
        B * τ * Bᴴ
      else 0) =
    ∑ q : W × W, ∑ y ∈ accept,
      let R := retainedDecodedPauliBranch (measuredPauliCoeff M) y q
      R * τ * Rᴴ := by
  intro W original record accept M outer
  have hc (p : W × W) : targetCCZGroupNativeSelector v g cap raw+p.1 ∈ accept ↔
      g.verifierAccepts v π record b (original p) := by
    have h := targetCCZGroupNativeSelector_accept v cap g split tracks π raw b (original p)
    have hp : g.physicalWordPad v (original p) = p := by
      rw [← cvqcPrivate2_targetCCZOriginalWordPads_apply]
      exact (cvqcPrivate2_targetCCZOriginalWordPads v g).apply_symm_apply _
    rw [hp] at h
    exact h
  simp only [hWidth,true_and,← hc]
  exact nativePacketRawRound_originalPad_twirl s (targetCCZGroupNativeSelector v g cap) msg chart K raw accept τ

private theorem cvqcPrivate2_targetCCZ_nativePacketInputPad_tensor {w : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : NativeMeasuredWord w × NativeMeasuredWord w) (S : Matrix R R ℂ) :
    nativePacketInputPad p * ((1 : Matrix (NativeMeasuredWord w) (NativeMeasuredWord w) ℂ) ⊗ₖ S) =
      wordPadMatrix p ⊗ₖ S := by
  have h : nativePacketInputPad p = wordPadMatrix p ⊗ₖ (1 : Matrix R R ℂ) := by
    ext x y
    rcases x with ⟨x,r⟩
    rcases y with ⟨y,s⟩
    simp only [nativePacketInputPad,Matrix.of_apply,Matrix.kroneckerMap_apply,wordPadMatrix_entry,Matrix.one_apply]
    by_cases hy : y = x+p.1 <;> by_cases hs : r = s <;> simp [Prod.ext_iff,hy,hs,eq_comm]

  rw [h,← Matrix.mul_kronecker_mul,Matrix.mul_one,Matrix.one_mul]

/-- The ten actual CCZ cuts satisfy the pad transport used by the
arbitrary-native chronological replay. The measured pad and the next
live/retired pads all come from the original invocation's tape. -/
theorem targetCCZNativePauli_originalPad_transport {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (p : OriginalUsePads v) (b : UseDecodedRecord)
    (T : Matrix Ref Ref ℂ) (s : Fin 10)
    (ψ : NativeUseRegister v split tracks s.castSucc Ref → ℂ) :
    let g := nativeUseLayerGroup s
    let key := g.physicalWordPad v (nativeUseGroupMeasuredPads split tracks π b (originalNativeUseKeys p) (originalNativeUseAux p) g)
    let W := nativeUsePlacedPrepare (Ref := Ref) v split tracks s
    let U := nativeUsePlacedDecodedPrepare (Ref := Ref) v split tracks π s b
    let P₀ := nativeUseBoundaryPadMatrix v split tracks π p b s.castSucc T
    let P₁ := nativeUseBoundaryPadMatrix v split tracks π p b s.succ T
    ∃ phase : ZMod 2, P₀ *ᵥ ψ = PauliBinary.sign phase •
      (Wᴴ *ᵥ (nativePacketInputPad key *ᵥ
        (((1 : Matrix (cvqcPrivate2_TargetCCZGroupWord v s) (cvqcPrivate2_TargetCCZGroupWord v s) ℂ) ⊗ₖ P₁) *ᵥ (U *ᵥ ψ)))) := by
  intro g key W U P₀ P₁
  obtain ⟨phase,hPhase⟩ := nativeUsePlaced_pad_transport v split tracks π p b T s
  change W * P₀ = PauliBinary.sign phase • ((wordPadMatrix key ⊗ₖ P₁) * U) at hPhase
  let C₀ := NativeUseRegister v split tracks s.castSucc Ref
  let C₁ := NativeUseRegister v split tracks s.succ Ref
  let _ : DecidableEq C₀ := instDecidableEqProd
  let W' : Matrix (cvqcPrivate2_TargetCCZGroupWord v s × C₁) C₀ ℂ := W
  let U' : Matrix (cvqcPrivate2_TargetCCZGroupWord v s × C₁) C₀ ℂ := U
  have hU : W'ᴴ * W' = (1 : Matrix C₀ C₀ ℂ) := (nativeUsePlacedPrepare_unitary (Ref := Ref) v split tracks s).1
  let S : Matrix (cvqcPrivate2_TargetCCZGroupWord v s × C₁) (cvqcPrivate2_TargetCCZGroupWord v s × C₁) ℂ :=
    (1 : Matrix (cvqcPrivate2_TargetCCZGroupWord v s) (cvqcPrivate2_TargetCCZGroupWord v s) ℂ) ⊗ₖ P₁
  let key' : cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s := key
  have hP : nativePacketInputPad key' * S = wordPadMatrix key' ⊗ₖ P₁ :=
    cvqcPrivate2_targetCCZ_nativePacketInputPad_tensor key' P₁
  have hMatrix : P₀ = PauliBinary.sign phase •
      (W'ᴴ * ((nativePacketInputPad key' * S) * U')) := by
    rw [hP]
    calc
      _ = W'ᴴ * (W' * P₀) := by rw [← Matrix.mul_assoc,hU,Matrix.one_mul]
      _ = _ := by
        have hh : W' * P₀ = PauliBinary.sign phase • ((wordPadMatrix key' ⊗ₖ P₁) * U') := hPhase
        rw [hh,Matrix.mul_smul]
  exact ⟨phase,by rw [hMatrix,Matrix.smul_mulVec]; simp only [← Matrix.mulVec_mulVec,S,key',W',U']⟩

/-- The under-pad rows from the native Pauli expansion, in the literal
ten-cut chronological order of one original CCZ injection. -/
noncomputable def targetCCZPauliPlainTrajectory {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s) :
    (s : Fin 11) → NativeUseRegister v split tracks s Ref → ℂ :=
  Fin.induction (motive := fun s => NativeUseRegister v split tracks s Ref → ℂ)
    (nativeUseClearBoundary v split tracks b 0 ψ) (fun s u =>
      @measuredWordSlice _ (NativeUseRegister v split tracks s.succ Ref) instDecidableEqProd (y s+(q s).1) *ᵥ (nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ u))

/-- Product of the original scalar gains along one fixed CCZ Pauli row
trajectory, including its strict compatible outcome at each cut. -/
noncomputable def targetCCZPauliTrajectoryCoeff
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (q : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s) : Fin 11 → ℂ :=
  Fin.induction (motive := fun _ => ℂ) 1 (fun s c =>
    c * nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) (q s) (y s))

theorem targetCCZPauliPlainTrajectory_eq_prefix {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (s : Fin 11) (hLow : ∀ j : Fin 10, j.val < s.val → nativeUseGroupLowWeight v (nativeUseLayerGroup j) (q j)) :
    targetCCZPauliPlainTrajectory v split tracks π b ψ q y s =
      targetCCZPauliTrajectoryCoeff v split tracks π b q y s •
        nativeUseClearBoundary v split tracks b s (nativeUseGroupedLogicalTrajectory b ψ s) := by
  induction s using Fin.induction with
  | zero => simp [targetCCZPauliPlainTrajectory,targetCCZPauliTrajectoryCoeff,nativeUseGroupedLogicalTrajectory]
  | succ s ih =>
    unfold targetCCZPauliPlainTrajectory targetCCZPauliTrajectoryCoeff
    rw [Fin.induction_succ,Fin.induction_succ]
    change @measuredWordSlice _ (NativeUseRegister v split tracks s.succ Ref) instDecidableEqProd (y s+(q s).1) *ᵥ (nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ
        targetCCZPauliPlainTrajectory v split tracks π b ψ q y s.castSucc) =
      (targetCCZPauliTrajectoryCoeff v split tracks π b q y s.castSucc *
        nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) (q s) (y s)) •
        nativeUseClearBoundary v split tracks b s.succ (nativeUseGroupedLogicalTrajectory b ψ s.succ)
    have hBefore (j : Fin 10) (hj : j.val < s.castSucc.val) :=
      hLow j (show j.val < s.succ.val from Nat.lt_trans hj (Nat.lt_succ_self _))
    rw [ih hBefore,Matrix.mulVec_smul,Matrix.mulVec_smul]
    have hs := nativeUseClearStep v split tracks π b s
      (nativeUseGroupedLogicalTrajectory b ψ s.castSucc) (q s) (y s) (hY s) (hLow s (Nat.lt_succ_self _))
    calc
      _ = targetCCZPauliTrajectoryCoeff v split tracks π b q y s.castSucc •
          (nativeUseGroupGain v split tracks π b (nativeUseLayerGroup s) (q s) (y s) •
            nativeUseClearBoundary v split tracks b s.succ
              (nativeUseGroupedLogicalStep b s (nativeUseGroupedLogicalTrajectory b ψ s.castSucc))) :=
        congrArg (targetCCZPauliTrajectoryCoeff v split tracks π b q y s.castSucc • ·) hs
      _ = _ := by rw [smul_smul,nativeUseGroupedLogicalTrajectory_succ]

theorem targetCCZPauliPlainTrajectory_eq {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s)) (s : Fin 11) :
    targetCCZPauliPlainTrajectory v split tracks π b ψ q y s =
      targetCCZPauliTrajectoryCoeff v split tracks π b q y s •
        nativeUseClearBoundary v split tracks b s (nativeUseGroupedLogicalTrajectory b ψ s) :=
  targetCCZPauliPlainTrajectory_eq_prefix v split tracks π b ψ q y hY s (fun j _ => hLow j)

/-- An actual checked trap on the first high-weight cut kills the
entire original CCZ branch, including every later ciphertext action. -/
theorem targetCCZPauliPlainTrajectory_firstTrapZero {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (ψ : Qubits 6 → Ref → ℂ)
    (q : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (j : Fin 10) (hLow : ∀ i : Fin 10, i < j → nativeUseGroupLowWeight v (nativeUseLayerGroup i) (q i))
    (hTrap : ¬ nativeUseGroupAvoidsTrap v π (nativeUseLayerGroup j) (q j)) (t : Fin 11) (ht : j.val < t.val) :
    targetCCZPauliPlainTrajectory v split tracks π b ψ q y t = 0 := by
  induction t using Fin.induction with
  | zero => exact (Nat.not_lt_zero _ ht).elim
  | succ s ih =>
    unfold targetCCZPauliPlainTrajectory
    rw [Fin.induction_succ]
    change @measuredWordSlice _ (NativeUseRegister v split tracks s.succ Ref) instDecidableEqProd (y s+(q s).1) *ᵥ
      (nativeUsePlacedDecodedPrepare v split tracks π s b *ᵥ targetCCZPauliPlainTrajectory v split tracks π b ψ q y s.castSucc) = 0
    by_cases hs : s = j
    · subst s
      rw [targetCCZPauliPlainTrajectory_eq_prefix v split tracks π b ψ q y hY j.castSucc hLow,
        Matrix.mulVec_smul,Matrix.mulVec_smul]
      exact (congrArg (_ • ·) (nativeUseClearStep_trap_zero v split tracks π b j
        (nativeUseGroupedLogicalTrajectory b ψ j.castSucc) (q j) (y j) (hY j) hTrap)).trans (smul_zero _)
    · have hj : j.val < s.castSucc.val := by
        have hNe : j.val ≠ s.val := fun h => hs ((Fin.ext h).symm)
        change j.val < s.val + 1 at ht
        change j.val < s.val
        omega
      rw [ih hj,Matrix.mulVec_zero,Matrix.mulVec_zero]

/-- All ten accepted low-weight rows preserve the compiled logical CCZ
on arbitrary entangled data. All native row scalars and retired lower
tracks remain in the original survivor coordinates. -/
theorem targetCCZPauliPlainTrajectory_ccz {Ref : Type*} [Fintype Ref] [DecidableEq Ref]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (aux : UseAuxiliaryPads (Pad (Positions v)))
    (b : UseDecodedRecord) (ψ : Qubits 3 → Ref → ℂ)
    (q : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s × cvqcPrivate2_TargetCCZGroupWord v s)
    (y : ∀ s : Fin 10, cvqcPrivate2_TargetCCZGroupWord v s)
    (hY : ∀ s : Fin 10, y s ∈ nativeUseGroupAcceptSet v π b (nativeUseLayerGroup s))
    (hLow : ∀ s : Fin 10, nativeUseGroupLowWeight v (nativeUseLayerGroup s) (q s))
    (a : RegisterBasis v 3) (lower : RegisterBasis v 6) (r : Ref) :
    let initial (x : Qubits 6) (t : Ref) := (magicState (x 0,x 1,x 2) : ℂ) * ψ ![x 3,x 4,x 5] t
    targetCCZPauliPlainTrajectory v split tracks π b initial q y 10 (a,(),lower,r) =
      (targetCCZPauliTrajectoryCoeff v split tracks π b q y 10 * (branchScale : ℂ)) *
        (nativeUseClearLower v tracks 3 lower *
          encodeRegister v 3 (Equiv.refl _) (fun _ => ⟨0,0⟩) (logicalInstruction (.ccz 0 1 2) ψ) a r) := by
  intro initial
  rw [targetCCZPauliPlainTrajectory_eq v split tracks π b initial q y hY hLow 10]
  rw [Pi.smul_apply,nativeUseClearBoundary_finished,
    nativeUseGroupedLogicalTrajectory_final split tracks π aux b initial]
  have h := nativeHonestUseProgram_logical_ccz split tracks π aux b.2.2 ψ
  change (nativeHonestUseProgram split tracks π aux b.2.2).logical initial = _ at h
  rw [h]
  simp only [encodeRegister,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro _ _
  ring

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetLiveTrajectory


set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 6500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ RealCompilerLayout TrapCode

/-- The live table follows the chronological placement and private pad
of every logical target wire. A successful write replaces both fields. -/
def targetLiveRecords {v logical ambient : ℕ} (place : Fin logical × Fin (3*7^v) → Fin ambient)
    (keys : Fin logical → Pad (Positions v)) : List Str :=
  List.ofFn fun q => targetLivePacket (fun j => place (q,j)) (keys q)

@[simp] theorem targetLiveRecords_length {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) → Fin ambient) (keys : Fin logical → Pad (Positions v)) :
    (targetLiveRecords place keys).length = logical :=
  List.length_ofFn

theorem targetLiveRecords_at {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) → Fin ambient) (keys : Fin logical → Pad (Positions v)) (q : Fin logical) :
    (targetLiveRecords place keys)[q.val]'(by simp) =
      targetLivePacket (fun j => place (q,j)) (keys q) := by
  simp only [targetLiveRecords,List.getElem_ofFn,Fin.eta]

theorem targetLiveRecords_capacity {v logical ambient : ℕ}
    (place : Fin logical × Fin (3*7^v) → Fin ambient) (keys : Fin logical → Pad (Positions v)) :
    (encOpt (some (tup (targetLiveRecords place keys)))).length ≤ targetLiveTableCapacity logical (3*7^v) ambient := by
  apply targetLiveTable_length_le (rows := some (targetLiveRecords place keys))
  intro ls h
  obtain rfl : targetLiveRecords place keys = ls := Option.some.inj h
  refine ⟨by simp,?_⟩
  intro row hr
  obtain ⟨q,rfl⟩ := List.mem_ofFn.mp hr
  exact targetLivePacket_length_le _ _

namespace LivePreparedRoster

variable {v depth logical before after ambient : ℕ} {jobs : List PreparationTreeKind}

/-- Reading a state address includes the unchanged original within-copy
ordering, independent of the number of executed instructions. -/
def rows (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (keys : Fin logical → Pad (Positions v)) : List Str :=
  targetLiveRecords (global ∘ L.place) keys

/-- All successful typed live states fit the one fixed target replay
clock's storage, with the actual original core width. -/
theorem rows_capacity (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (keys : Fin logical → Pad (Positions v)) :
    (encOpt (some (tup (L.rows global keys)))).length ≤ targetLiveTableCapacity logical (3*7^v) ambient :=
  targetLiveRecords_capacity _ _

/-- Reindex earlier states into a later chronological cut. This is used
when a stage advances the roster clock without changing a logical wire. -/
def widen (L : LivePreparedRoster v depth logical before jobs) (h : before ≤ after) :
    LivePreparedRoster v depth logical after jobs :=
  ⟨L.place,fun i j => (L.earlier i j).trans_le h⟩

/-- Replace the keys in the same logical slots as the physical updates. -/
noncomputable def replaceKeys {writes : ℕ} (operands : Fin writes ↪ Fin logical)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v)) :
    Fin logical → Pad (Positions v) := by
  classical
  exact fun q => if h : ∃ r, operands r = q then keys h.choose else old q

@[simp] theorem replaceKeys_written {writes : ℕ} (operands : Fin writes ↪ Fin logical)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v)) (r : Fin writes) :
    replaceKeys operands old keys (operands r) = keys r := by
  classical
  have h : ∃ q, operands q = operands r := ⟨r,rfl⟩
  rw [replaceKeys,dif_pos h,operands.injective h.choose_spec]

theorem replaceKeys_kept {writes : ℕ} (operands : Fin writes ↪ Fin logical)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v))
    (q : Fin logical) (h : ∀ r, operands r ≠ q) :
    replaceKeys operands old keys q = old q := by
  classical
  exact dif_neg (fun ⟨r,hr⟩ => h r hr)

/-- The native byte-table writes preserve the typed chart in the
original logical operand slots. -/
theorem rows_replace {writes : ℕ} (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (operands : Fin writes ↪ Fin logical)
    (fresh : Fin writes × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hTime : before ≤ after) (hFresh : ∀ q : Fin writes × Fin (3*7^v), before ≤ (fresh q).1.val ∧ (fresh q).1.val < after)
    (old : Fin logical → Pad (Positions v)) (keys : Fin writes → Pad (Positions v)) :
    nativePadStoreWrite (fun r => (operands r).val) (fun r => targetLivePacket (fun j => global (fresh (r,j))) (keys r)) (L.rows global old) =
      (L.replace operands fresh hTime hFresh).rows global (replaceKeys operands old keys) := by
  classical
  let input := L.rows global old
  let output (r : Fin writes) := targetLivePacket (fun j => global (fresh (r,j))) (keys r)
  let next := L.replace operands fresh hTime hFresh
  have hLength : (nativePadStoreWrite (fun r => (operands r).val) output input).length = logical := by
    unfold nativePadStoreWrite nativePadSlotsWrite
    have hFold (rs : List (Fin writes)) (ls : List Str) :
        (rs.foldl (fun tab r => tab.set (operands r).val (output r)) ls).length = ls.length := by
      induction rs generalizing ls with
      | nil => rfl
      | cons r rs ih => rw [List.foldl_cons,ih,List.length_set]
    exact (hFold _ input).trans (targetLiveRecords_length _ _)
  apply List.ext_getElem
  · rw [hLength]
    exact (targetLiveRecords_length _ _).symm
  · intro i hi hj
    let q : Fin logical := ⟨i,by rwa [hLength] at hi⟩
    by_cases h : ∃ r, operands r = q
    · obtain ⟨r,hr⟩ := h
      have hOld : (operands r).val < input.length := by
        simpa only [input,rows,targetLiveRecords_length] using (operands r).isLt
      have hRead := nativePadStoreWrite_read (fun r => (operands r).val)
        (fun a b h => operands.injective (Fin.ext h)) output input r hOld
      have hReadAt : (operands r).val < (nativePadStoreWrite (fun r => (operands r).val) output input).length := by
        rw [hLength]
        exact (operands r).isLt
      have hLeft : (nativePadStoreWrite (fun r => (operands r).val) output input)[i] = output r := by
        apply (List.getElem_eq_iff hi).mpr
        rw [show i = (operands r).val from congrArg Fin.val hr.symm,List.getElem?_eq_getElem hReadAt]
        exact congrArg some hRead
      change (nativePadStoreWrite (fun r => (operands r).val) output input)[i] = (next.rows global (replaceKeys operands old keys))[i]
      rw [hLeft,show (next.rows global (replaceKeys operands old keys))[i] = targetLivePacket
        (fun j => global (next.place (q,j))) (replaceKeys operands old keys q) from targetLiveRecords_at _ _ q]
      rw [← hr,replaceKeys_written]
      exact congrArg (fun f => targetLivePacket f (keys r)) (funext fun j =>
        congrArg global (L.replace_written operands fresh hTime hFresh r j).symm)
    · have hNe (r : Fin writes) : operands r ≠ q := fun hr => h ⟨r,hr⟩
      have hOld : i < input.length := by simpa only [input,rows,targetLiveRecords_length] using q.isLt
      have hKeep := nativePadStoreWrite_retains (fun r => (operands r).val) output input i hOld (fun r e => hNe r (Fin.ext e))
      change (nativePadStoreWrite (fun r => (operands r).val) output input)[i] = (next.rows global (replaceKeys operands old keys))[i]
      rw [hKeep,show input[i] = targetLivePacket (fun j => global (L.place (q,j))) (old q) from targetLiveRecords_at _ _ q,
        show (next.rows global (replaceKeys operands old keys))[i] = targetLivePacket
          (fun j => global (next.place (q,j))) (replaceKeys operands old keys q) from targetLiveRecords_at _ _ q,
        replaceKeys_kept operands old keys q hNe]
      exact congrArg (fun f => targetLivePacket f (old q)) (funext fun j =>
        congrArg global (L.replace_kept operands fresh hTime hFresh q j hNe).symm)


/-- The three CCZ survivors occupy exactly the three rewritten logical slots. -/
theorem rows_replace_ccz (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (operands : Fin 3 ↪ Fin logical)
    (fresh : Fin 3 × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hTime : before ≤ after) (hFresh : ∀ q : Fin 3 × Fin (3*7^v), before ≤ (fresh q).1.val ∧ (fresh q).1.val < after)
    (old : Fin logical → Pad (Positions v)) (keys : Fin 3 → Pad (Positions v)) :
    targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => global (fresh (r,j))) (keys r)) (L.rows global old) =
      (L.replace operands fresh hTime hFresh).rows global (replaceKeys operands old keys) :=
  L.rows_replace global operands fresh hTime hFresh old keys

/-- The H teleportation records just the prepared second endpoint in
the original logical operand slot. All other wires keep their records. -/
theorem rows_replace_hadamard (L : LivePreparedRoster v depth logical before jobs)
    (global : PreparedRosterAddress v depth jobs ↪ Fin ambient) (operand : Fin 1 ↪ Fin logical)
    (fresh : Fin 1 × Fin (3*7^v) ↪ PreparedRosterAddress v depth jobs)
    (hTime : before ≤ after) (hFresh : ∀ q : Fin 1 × Fin (3*7^v), before ≤ (fresh q).1.val ∧ (fresh q).1.val < after)
    (old : Fin logical → Pad (Positions v)) (key : Pad (Positions v)) :
    (L.rows global old).set (operand 0).val (targetLivePacket (fun j => global (fresh (0,j))) key) =
      (L.replace operand fresh hTime hFresh).rows global (replaceKeys operand old (fun _ => key)) :=
  L.rows_replace global operand fresh hTime hFresh old (fun _ => key)

end LivePreparedRoster

/-- Any prefix of the literal logical replay fits once its seed and all
successful gate writes satisfy the same physical live-table invariant. -/
theorem targetLiveReplay_capacity_of_steps
    {advance : Bool → Str → Str → Option Str} {instructions : List (Bool × Str)} {seed : Str}
    (valid : Str → Prop) (capacity : ℕ) (hSeed : valid seed) (hCapacity : 1 ≤ capacity)
    (hSize : ∀ s, valid s → (encOpt (some s)).length ≤ capacity)
    (hNext : ∀ r ∈ instructions, ∀ s, valid s → ∀ t ∈ advance r.1 r.2 s, valid t) :
    ∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤ capacity := by
  have hFold (records : List (Bool × Str)) (hs : ∀ r ∈ records, r ∈ instructions)
      (s : Option Str) (h : ∀ t ∈ s, valid t) :
      ∀ t ∈ records.foldl (targetLiveAdvance advance) s, valid t := by
    induction records generalizing s with
    | nil => exact h
    | cons r rs ih =>
      simp only [List.foldl_cons]
      apply ih (fun q hq => hs q (List.mem_cons_of_mem _ hq))
      intro t ht
      change t ∈ s.bind (advance r.1 r.2) at ht
      obtain ⟨x,hx,hn⟩ := Option.mem_bind_iff.mp ht
      exact hNext r (hs r List.mem_cons_self) x (h x hx) t hn
  intro pre hPre
  let current := pre.foldl (targetLiveAdvance advance) (some seed)
  have hv : ∀ t ∈ current, valid t := hFold pre (fun r hr => hPre.subset hr) _ (by
    intro t ht
    exact Option.mem_some_iff.mp ht ▸ hSeed)
  change (encOpt current).length ≤ capacity
  cases h : current with
  | none => exact hCapacity
  | some t => exact hSize t (hv t (by rw [h]; simp))


/-- The three operands of a literal compiler-produced CCZ are distinct
and therefore define an embedding into the logical packet table. -/
def targetCCZOperandEmbedding (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    Fin 3 ↪ Fin (ambientWidth C.n (targetTicketBits lam C)) := by
  have h : (compiledTargetWord lam C)[i].DistinctWires :=
    compiledTargetWord_distinct lam C _ (List.getElem_mem i.isLt)
  rw [hGate] at h
  change operand 0 ≠ operand 1 ∧ operand 0 ≠ operand 2 ∧ operand 1 ≠ operand 2 at h
  refine ⟨operand,fun a b he => ?_⟩
  fin_cases a <;> fin_cases b
  all_goals first | rfl | exact (h.1 he).elim | exact (h.1 he.symm).elim |
      exact (h.2.1 he).elim | exact (h.2.1 he.symm).elim | exact (h.2.2 he).elim | exact (h.2.2 he.symm).elim

/-- The next instruction starts just after the originals assigned to
this whole H or CCZ block. This clock depends only on the compiled word. -/
theorem targetInstructionRosterBase_succ (lam : ℕ) (C : TargetCircuit)
    (i : Fin (compiledTargetWord lam C).length) :
    let depth := Nat.clog 2 ((protocolScale lam C.encode.length)^3+2*(8*protocolScale lam C.encode.length)+1)
    let tag := PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]
    targetInstructionRosterBase lam C (i.val+1) = targetInstructionRosterBase lam C i.val+
      (gatePreparationJobs (cczDistillationNodes depth) tag).length := by
  intro depth tag
  let n := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let jobs := gatePreparationJobs (cczDistillationNodes depth) ∘ (PhysicalEmitter.gateTag : RealInstr n → Bool)
  change n+((word.take (i.val+1)).flatMap jobs).length =
    n+((word.take i.val).flatMap jobs).length+(gatePreparationJobs (cczDistillationNodes depth) tag).length
  rw [List.take_succ_eq_append_getElem i.isLt,List.flatMap_append,List.flatMap_singleton,List.length_append,Nat.add_assoc]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetLiveZ


set_option autoImplicit false
set_option maxHeartbeats 1650000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout
open NativeProgramEncoding TrapCode TriorthogonalCCZ Distillation

/-- Emit the terminal Z command from the current packet, on the same
ordered physical addresses its authenticated reply will use. -/
theorem targetTerminalLiveCommand_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (targetTerminalWires lam C).length)
      (place : Fin 1 × Fin (3*7^v) ↪ Fin ambient) (key : Pad (Positions v))
      (gates reports : ℕ) (live : List Str) (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
      live[((targetTerminalWires lam C)[i]).val] = targetLivePacket (fun j => place (0,j)) key →
      3*7^v ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,unary (3*7^v),
        tup [tup [commonInput lam C,unary i.val],tup live]]) =
        evalProgram ambient gates reports (nativePacketReadEval .z place) le_rfl := by
  obtain ⟨lookup,hLookup,hl⟩ := targetTerminalLiveLookup_polytime
  obtain ⟨read,hRead,hr⟩ := targetTerminalReadProgram_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let address := pair 0 ∘ pair 1 ∘ lookup ∘ field 4
  have hAddress : PolyTimeComputable address := (hPair 0).comp ((hPair 1).comp (hLookup.comp (hField 4)))
  let fs := [field 0,field 1,field 2,field 3,address]
  refine ⟨fun w => read (tup (fs.map fun fn => fn w)),hRead.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hAddress | exact hField _
  intro v ambient lam C i place key gates reports live hLive hAt hReports
  let req := tup [tup [commonInput lam C,unary i.val],tup live]
  let x : Fin 5 → Str := ![unary ambient,unary gates,unary reports,unary (3*7^v),req]
  let w := tup (List.ofFn x)
  have hA (j : Fin 5) : field j w = x j := hF j x
  let packet := targetLivePacket (fun j => place (0,j)) key
  let wires := wireList (List.ofFn fun j => place (0,j))
  let q := unary ((targetTerminalWires lam C)[i]).val
  have hAddress' : address w = wires := by
    change pair 0 (pair 1 (lookup (field 4 w))) = _
    rw [show field 4 w = req from hA 4,hl lam C i live hLive,hAt]
    exact (congrArg (pair 0) (hP 1 ![q,packet])).trans (hP 0 ![wires,nativePacketKey key])
  change read (tup [field 0 w,field 1 w,field 2 w,field 3 w,address w]) = _
  rw [hA,hA,hA,hA,hAddress']
  exact hr place gates reports hReports

/-- Decode the actual clipped terminal report at the live packet's
current private pad. A missing physical bit is rejected. -/
theorem targetTerminalLiveReply_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {v ambient : ℕ} lam C (i : Fin (targetTerminalWires lam C).length)
      (place : Fin (3*7^v) → Fin ambient) (key : Pad (Positions v)) (π : Equiv.Perm (Positions v))
      (live : List Str) (raw : Str) (hLive : ((targetTerminalWires lam C)[i]).val < live.length),
      live[((targetTerminalWires lam C)[i]).val] = targetLivePacket place key →
      f (tup [tup [tup [commonInput lam C,unary i.val],tup live],unary (7^v),
        wireList (List.ofFn (flatTrapPermutation π)),raw]) =
        if 3*7^v ≤ raw.length then
          encOptBool (MeasurementBasis.z.decode v π key (nativeRawPacket (reports := 1) (fun i => raw.getD i.val false) 0))
        else [false] := by
  obtain ⟨lookup,hLookup,hl⟩ := targetTerminalLiveLookup_polytime
  obtain ⟨decode,hDecode,hd⟩ := nativeDirectPacketReply_polytime .z
  choose field hField hF using (fun j : Fin 4 => tupField_polytime j)
  obtain ⟨snd,hSnd,hs⟩ := tupField_polytime (1 : Fin 2)
  let key := snd ∘ snd ∘ lookup ∘ field 0
  have hKey : PolyTimeComputable key := hSnd.comp (hSnd.comp (hLookup.comp (hField 0)))
  let fs := [field 1,field 2,key,field 3]
  refine ⟨fun w => decode (tup (fs.map fun fn => fn w)),hDecode.comp (tuple_polytime fs ?_),?_⟩
  · intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hKey | exact hField _
  intro v ambient lam C i place pad π live raw hLive hAt
  let req := tup [tup [commonInput lam C,unary i.val],tup live]
  let perm := wireList (List.ofFn (flatTrapPermutation π))
  let x : Fin 4 → Str := ![req,unary (7^v),perm,raw]
  let w := tup (List.ofFn x)
  have hA (j : Fin 4) : field j w = x j := hF j x
  let packet := targetLivePacket place pad
  let q := unary ((targetTerminalWires lam C)[i]).val
  have hKey' : key w = nativePacketKey pad := by
    change snd (snd (lookup (field 0 w))) = _
    rw [show field 0 w = req from hA 0,hl lam C i live hLive,hAt]
    exact (congrArg snd (hs ![q,packet])).trans (hs ![wireList (List.ofFn place),nativePacketKey pad])
  change decode (tup [field 1 w,field 2 w,key w,field 3 w]) = _
  rw [hA,hA,hKey',hA]
  exact hd π pad raw

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalLiteralPads


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode TriorthogonalCCZ RealCompilerLayout NativeEvalProgram
open scoped Matrix Kronecker Classical

/-- Chronological order in the physical chart containing only the
designated terminal output packets. -/
def targetTerminalPacketOrder (n : ℕ) : List (Fin n) := List.ofFn id

/-- The actual padded terminal bytes of a prescribed physical report,
in the verifier's chronological output-packet order. -/
noncomputable def literalTerminalPaddedReport {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a : RegisterBasis v n) :
    Fin (targetTerminalPacketOrder n).length → Qubits reports :=
  fun i => evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place ((targetTerminalPacketOrder n)[i])))
    reports ((ambientPacketBasis place).symm (a,fun _ => false))

theorem targetTerminalPacketOrder_get {n : ℕ} (i : Fin (targetTerminalPacketOrder n).length) :
    (targetTerminalPacketOrder n)[i] = ⟨i.val,by simpa only [targetTerminalPacketOrder,List.length_ofFn] using i.isLt⟩ := by
  exact List.getElem_ofFn _

theorem literalTerminalPaddedReport_packet {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a : RegisterBasis v n) (hWidth : 3*7^v ≤ reports)
    (i : Fin (targetTerminalPacketOrder n).length) :
    nativeRawPacket (reports := 1)
      (fun j => (List.ofFn (literalTerminalPaddedReport (reports := reports) place a i)).getD j.val false) 0 =
      a ((targetTerminalPacketOrder n)[i]) := by
  let q := (targetTerminalPacketOrder n)[i]
  let y := (ambientPacketBasis place).symm (a,fun _ => false)
  have h := targetNativeTerminalReport (targetTerminalPacketPlace place q) hWidth y
  change _ = (ambientPacketBasis (targetTerminalPacketPlace place q) y).1 0 at h
  change nativeRawPacket (reports := 1) (fun j => (List.ofFn (evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place q)) reports y)).getD j.val false) 0 = a q
  rw [h]
  funext p
  have eq : (ambientPacketBasis place y).1 q p = a q p := by
    rw [show ambientPacketBasis place y = (a,fun _ => false) from Equiv.apply_symm_apply _ _]
  rw [← eq,ambientPacketBasis_used,ambientPacketBasis_used]
  rfl

theorem literalTerminalPaddedReport_injective {v n ambient reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (hWidth : 3*7^v ≤ reports) :
    Function.Injective (literalTerminalPaddedReport (reports := reports) place) := by
  intro a b h
  funext j
  let i : Fin (targetTerminalPacketOrder n).length := ⟨j.val,by simpa only [targetTerminalPacketOrder,List.length_ofFn] using j.isLt⟩
  have eq : (targetTerminalPacketOrder n)[i] = j := (targetTerminalPacketOrder_get i).trans (Fin.ext rfl)
  have hi := congrFun h i
  have hA := literalTerminalPaddedReport_packet place a hWidth i
  have hB := literalTerminalPaddedReport_packet place b hWidth i
  rw [hi,eq] at hA
  rw [eq] at hB
  exact hA.symm.trans hB

/-- Exact literal output on the complete terminal record. The returned
word is the chronological logical packet string. -/
theorem literalTerminalPaddedReport_decoder {v n ambient reports : ℕ}
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a : RegisterBasis v n) (hWidth : 3*7^v ≤ reports)
    (b : Qubits n) :
    targetTerminalReplyOutput π keys (targetTerminalPacketOrder n) (literalTerminalPaddedReport (reports := reports) place a) =
      some (List.ofFn b) ↔ decodeRegisterZ v n π keys a = some b := by
  have hWord :
      targetTerminalReplyOutput π keys (targetTerminalPacketOrder n) (literalTerminalPaddedReport (reports := reports) place a) =
        targetTerminalOutput (List.ofFn fun j : Fin n => MeasurementBasis.z.decode v π (keys j) (a j)) := by
    unfold targetTerminalReplyOutput
    apply congrArg
    apply List.ext_getElem
    · simp only [List.length_ofFn,targetTerminalPacketOrder]
    · intro j hj hj'
      simp only [List.getElem_ofFn,literalTerminalPaddedReport_packet place a hWidth]
      let i : Fin (targetTerminalPacketOrder n).length := ⟨j,by simpa only [List.length_ofFn] using hj⟩
      have h := targetTerminalPacketOrder_get i
      exact congrArg (fun q => MeasurementBasis.z.decode v π (keys q) (a q)) h
  rw [hWord,targetTerminalOutput_eq_some_iff,List.map_ofFn,List.ofFn_inj,funext_iff,decodeRegisterZ_eq_some]
  rfl

/-- At a fixed original terminal report, the actual shared circuit
projector keeps the measured basis label and acts on no reference wire. -/
theorem literalTerminalPaddedReport_project {v n ambient gates reports : ℕ}
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (a raw : RegisterBasis v n) (hWidth : 3*7^v ≤ reports)
    (ψ : RegisterBasis v n → AmbientPacketReference place → ℂ) (r : AmbientPacketReference place) :
    (targetTerminalEvalRecords (gates := gates) place (targetTerminalPacketOrder n)
      (literalTerminalPaddedReport (reports := reports) place raw)).foldl
        sharedEvalCoreStep (ambientPacketState place ψ) ((ambientPacketBasis place).symm (a,r)) =
      if a = raw then ψ a r else 0 := by
  rw [targetTerminalEvalRecords_apply]
  have hEmit :
      (fun i : Fin (targetTerminalPacketOrder n).length =>
        evalReport (nativePacketReadEval .z (targetTerminalPacketPlace place ((targetTerminalPacketOrder n)[i])))
          reports ((ambientPacketBasis place).symm (a,r))) =
      literalTerminalPaddedReport place a := by
    funext i
    exact targetTerminalEmit_eq_of_basis place _ (by simp only [Equiv.apply_symm_apply])
  rw [hEmit]
  simp only [(literalTerminalPaddedReport_injective place hWidth).eq_iff,ambientPacketState,Equiv.apply_symm_apply]

/-- The decoded reference density of a single literal raw path equals
the sharp fixed-raw terminal Pauli branch. The reference may include
unmeasured compiler wires and unrelated ciphertext systems. -/
theorem literalTerminalDecodedDensity_eq {v n ambient gates reports : ℕ}
    (π : Equiv.Perm (Positions v)) (errors keys : RegisterKeys v n)
    (place : Fin n × Fin (3*7^v) ↪ Fin ambient) (raw : RegisterBasis v n)
    (hWidth : 3*7^v ≤ reports) (ψ : Qubits n → AmbientPacketReference place → ℂ) (b : Qubits n) :
    let padded := literalTerminalPaddedReport (reports := reports) place raw
    let input := ambientPacketState place (terminalAttackedRegister π errors keys ψ)
    let branch := (targetTerminalEvalRecords (gates := gates) place (targetTerminalPacketOrder n) padded).foldl sharedEvalCoreStep input
    (if targetTerminalReplyOutput π keys (targetTerminalPacketOrder n) padded = some (List.ofFn b) then
      ∑ a : RegisterBasis v n, let ξ (r : AmbientPacketReference place) := branch ((ambientPacketBasis place).symm (a,r))
        Matrix.vecMulVec ξ (star ξ)
    else 0) = terminalAttackedDecodedDensity π errors keys ψ raw b := by
  intro padded input branch
  rw [if_congr (literalTerminalPaddedReport_decoder π keys place raw hWidth b) rfl rfl]
  unfold terminalAttackedDecodedDensity
  congr 1
  have hTerm (a : RegisterBasis v n) :
      (let ξ (r : AmbientPacketReference place) := branch ((ambientPacketBasis place).symm (a,r))
       Matrix.vecMulVec ξ (star ξ)) =
      if a = raw then Matrix.vecMulVec (terminalAttackedRegister π errors keys ψ raw)
        (star (terminalAttackedRegister π errors keys ψ raw)) else 0 := by
    ext r s
    change branch ((ambientPacketBasis place).symm (a,r)) *
        star (branch ((ambientPacketBasis place).symm (a,s))) = _
    have hProject (z : AmbientPacketReference place) :
        branch ((ambientPacketBasis place).symm (a,z)) =
          if a = raw then terminalAttackedRegister π errors keys ψ a z else 0 :=
      literalTerminalPaddedReport_project place a raw hWidth _ z
    rw [hProject,hProject]
    by_cases h : a = raw
    · subst a
      simp only [if_true,Matrix.vecMulVec_apply,Pi.star_apply]
    · simp [h]
  simp only [hTerm,Finset.sum_ite_eq',Finset.mem_univ,if_true]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminal


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ CCZInjection Distillation RealCompilerLayout
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate6_TargetWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

/-- The selected register is indexed by the original output ordinals.
The compiler's representation, work and ticket wires are outside it. -/
def targetOutputSelection (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    Fin C.outW.length ↪ Fin (cvqcPrivate6_TargetWidth lam C) :=
  (⟨C.outW.get,h.injective_get⟩ : Fin C.outW.length ↪ Fin C.n).trans (ambientData C.n (targetTicketBits lam C))

theorem targetOutputSelection_wires (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    List.ofFn (targetOutputSelection lam C h) = targetTerminalWires lam C := by
  change List.ofFn ((ambientData C.n (targetTicketBits lam C)) ∘ C.outW.get) = _
  rw [← List.map_ofFn,show List.ofFn C.outW.get = C.outW from List.ofFn_getElem]
  rfl

abbrev targetGoodWorkWidth (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :=
  Fintype.card (OutsideSelection (targetOutputSelection lam C h))

noncomputable def targetWorkNumbering (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    OutsideSelection (targetOutputSelection lam C h) ≃ Fin (targetGoodWorkWidth lam C h) :=
  Fintype.equivFin _

private noncomputable def cvqcPrivate6_targetSampleColumn (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (b : Qubits C.outW.length) (y : Qubits (targetGoodWorkWidth lam C h)) : ℂ :=
  RealInstr.run (compiledTargetWord lam C) (fun _ => false)
    ((selectedRegister (targetOutputSelection lam C h) Bool).symm (b,y ∘ targetWorkNumbering lam C h))

/-- The unused compiler wires can stay entangled with the sampled logical
output. This is its conditional vector on those wires, trap-encoded with
zero pads in the public packet basis. -/
noncomputable def targetUnpaddedWorkColumn (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (b : Qubits C.outW.length) (w : RegisterBasis v (targetGoodWorkWidth lam C h)) : ℂ :=
  encodeRegister v _ (Equiv.refl _) (fun _ => ⟨0,0⟩)
    (fun y (_ : Unit) => cvqcPrivate6_targetSampleColumn lam C h b y) w ()

theorem targetUnpaddedWorkColumn_weight (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (b : Qubits C.outW.length) :
    (∑ w, ‖targetUnpaddedWorkColumn v lam C h b w‖ ^ 2) =
      compiledTargetLaw lam C (some (List.ofFn b)) := by
  classical
  unfold targetUnpaddedWorkColumn
  rw [encodeRegister_total_weight]
  let select := targetOutputSelection lam C h
  let d := targetGoodWorkWidth lam C h
  let index := targetWorkNumbering lam C h
  let g := Equiv.arrowCongr index.symm (Equiv.refl Bool)
  let e := ((Equiv.refl (Qubits C.outW.length)).prodCongr g).trans (selectedRegister select Bool).symm
  let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
  change (∑ y : Qubits d, ‖cvqcPrivate6_targetSampleColumn lam C h b y‖ ^ 2) =
    ∑ x : Qubits (cvqcPrivate6_TargetWidth lam C), if ambientReadout (targetTicketBits lam C) C x = some (List.ofFn b) then
      (logical x) ^ 2 else 0
  rw [← Equiv.sum_comp e,Fintype.sum_prod_type]
  have hRead (s : Qubits C.outW.length) (y : Qubits d) :
      ambientReadout (targetTicketBits lam C) C (e (s,y)) = some (List.ofFn s) := by
    unfold ambientReadout
    congr 1
    apply congrArg List.ofFn
    funext j
    exact selectedRegister_symm_used select s (y ∘ index) j
  simp only [hRead,Option.some.injEq,List.ofFn_inj]
  rw [Finset.sum_eq_single b]
  · apply Finset.sum_congr rfl
    intro y _
    change ‖(logical (e (b,y)) : ℂ)‖ ^ 2 = if b = b then (logical (e (b,y))) ^ 2 else 0
    rw [if_pos rfl,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  · intro s _ hs
    simp [hs]
  · simp

/-- Each ideal corrected logical history carries an arbitrary pure
ciphertext/reference amplitude in addition to the compiled target state. -/
noncomputable def targetGoodTerminalAmplitude {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (h : C.outW.Nodup) (ξ : R → ℂ) (b : Qubits C.outW.length)
    (z : RegisterBasis v (targetGoodWorkWidth lam C h) × R) : ℂ :=
  targetUnpaddedWorkColumn v lam C h b z.1 * ξ z.2

/-- The work frame is read from the original live-key table, in the
same coordinate order as the unpadded work column. -/
noncomputable def targetTerminalWorkKeys {v : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (keys : RegisterKeys v (cvqcPrivate6_TargetWidth lam C)) : RegisterKeys v (targetGoodWorkWidth lam C h) :=
  fun j => keys ((targetWorkNumbering lam C h).symm j).1

/-- The original unmeasured packet coordinates in the complete live
register give the reference's compiler-work index. -/
noncomputable def targetTerminalWorkBasis {v : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (raw : OutsideSelection (targetOutputSelection lam C h) → Report v) : RegisterBasis v (targetGoodWorkWidth lam C h) :=
  raw ∘ (targetWorkNumbering lam C h).symm

/-- Splitting the actual full live-register encoding retains its physical
work packets. Its work frame is precisely a packet pad applied to the
ideal compiled conditional vector. -/
theorem targetGoodTerminal_focus_workPads {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (cvqcPrivate6_TargetWidth lam C))
    (ξ : R → ℂ) (b : Qubits C.outW.length)
    (raw : OutsideSelection (targetOutputSelection lam C h) → Report v) (r : R) :
    let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
    let ψ := fun y t => (logical y : ℂ) * ξ t
    focusSelectedRegister (targetOutputSelection lam C h) π keys ψ b (raw,r) =
      ((packetBankPadMatrix π (targetTerminalWorkKeys lam C h keys) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ
        targetGoodTerminalAmplitude v lam C h ξ b) (targetTerminalWorkBasis lam C h raw,r) := by
  intro logical ψ
  let select := targetOutputSelection lam C h
  let d := targetGoodWorkWidth lam C h
  let index := targetWorkNumbering lam C h
  let E := Equiv.arrowCongr index.symm (Equiv.refl Bool)
  let φ (y : Qubits d) (t : R) := cvqcPrivate6_targetSampleColumn lam C h b y * ξ t
  have hφ : targetGoodTerminalAmplitude v lam C h ξ b =
      fun z => encodeRegister v d (Equiv.refl _) (fun _ => ⟨0,0⟩) φ z.1 z.2 := by
    funext z
    simp only [targetGoodTerminalAmplitude,targetUnpaddedWorkColumn,encodeRegister,Finset.sum_mul,φ,mul_assoc]
    rfl
  rw [hφ,packetBankPadMatrix_tensor_encodeRegister]
  unfold focusSelectedRegister encodeRegister
  rw [← Equiv.sum_comp E]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Equiv.prod_comp index.symm]
  have hAt (j : Fin d) : E y (index.symm j) = y j := by
    change y (index (index.symm j)) = y j
    rw [index.apply_symm_apply]
  simp only [hAt]
  rfl
/-- Tracing only the unused compiler wires gives the exact compiled
probability times the original auxiliary dyad. -/
theorem targetGoodTerminalAmplitude_trace {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (h : C.outW.Nodup) (ξ : R → ℂ) (b : Qubits C.outW.length) :
    traceExtracted (Matrix.vecMulVec (targetGoodTerminalAmplitude v lam C h ξ b)
      (star (targetGoodTerminalAmplitude v lam C h ξ b))) =
      (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ) • Matrix.vecMulVec ξ (star ξ) := by
  ext r s
  change (∑ w, (targetUnpaddedWorkColumn v lam C h b w * ξ r) *
    star (targetUnpaddedWorkColumn v lam C h b w * ξ s)) =
    (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ) * (ξ r * star (ξ s))
  have hTerm (w : RegisterBasis v (targetGoodWorkWidth lam C h)) :
      (targetUnpaddedWorkColumn v lam C h b w * ξ r) * star (targetUnpaddedWorkColumn v lam C h b w * ξ s) =
        Complex.ofReal (‖targetUnpaddedWorkColumn v lam C h b w‖ ^ 2) * (ξ r * star (ξ s)) := by
    rw [star_mul]
    let a := targetUnpaddedWorkColumn v lam C h b w
    have ha : a * star a = Complex.ofReal (‖a‖ ^ 2) := by
      rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    rw [← ha]
    change (a * ξ r) * (star (ξ s) * star a) = _
    ring
  simp only [hTerm,← Finset.sum_mul,← Complex.ofReal_sum,targetUnpaddedWorkColumn_weight]

/-- Independent original work pads erase the unused authenticated compiler
wires, even at a fixed public history and with an arbitrary reference. -/
theorem targetGoodTerminal_work_average {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (ξ : R → ℂ) (b : Qubits C.outW.length) :
    let d := targetGoodWorkWidth lam C h
    let W := RegisterBasis v d
    let P := Fin d → Report v × Report v
    let φ := targetGoodTerminalAmplitude v lam C h ξ b
    (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
      let U := packetBankPadMatrix π (fun i => padComponents (Positions v) (p i)) ⊗ₖ (1 : Matrix R R ℂ)
      U * Matrix.vecMulVec φ (star φ) * Uᴴ) =
      (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ) • liveReference W (Matrix.vecMulVec ξ (star ξ)) := by
  dsimp only
  rw [packetBankPadMatrix_permuted_average,targetGoodTerminalAmplitude_trace,liveReference,Matrix.kronecker_smul]
  rfl

/-- Joint average of the original consumed output keys and unused work
keys, at fixed raw report and decoded sample, on an arbitrary reference. -/
noncomputable def targetGoodTerminalMatrix {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length) (ξ : R → ℂ)
    (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    Matrix (RegisterBasis v (targetGoodWorkWidth lam C h) × R) (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ :=
  let M := Fin C.outW.length → Report v × Report v
  let P := Fin (targetGoodWorkWidth lam C h) → Report v × Report v
  let φ := targetGoodTerminalAmplitude v lam C h ξ
  (Fintype.card P : ℂ)⁻¹ • (∑ p : P,
    let U := packetBankPadMatrix π (fun i => padComponents (Positions v) (p i)) ⊗ₖ (1 : Matrix R R ℂ)
    U * ((Fintype.card M : ℂ)⁻¹ • (∑ m : M,
      terminalAttackedDecodedDensity π errors (fun i => padComponents _ (m i)) φ raw b)) * Uᴴ)

/-- The terminal good component for one fixed original ciphertext report.
The sum uses the actual output packet pads and the independent work pads.
The operator can be tested by any history- and report-dependent ciphertext
map. A failing low-weight physical flip gives the zero operator. -/
theorem targetGoodTerminal_fixedRaw_matrix {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length)
    (hLow : ∀ i, (MeasurementBasis.z.flipSupport (errors i)).card < 3 ^ v)
    (ξ : R → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    let N := C.outW.length
    let d := targetGoodWorkWidth lam C h
    targetGoodTerminalMatrix v lam C h π errors ξ raw b =
      if ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i) then
        ((Fintype.card (RegisterBasis v N) : ℂ)⁻¹ * (compiledTargetLaw lam C (some (List.ofFn b)) : ℂ)) •
          liveReference (RegisterBasis v d) (Matrix.vecMulVec ξ (star ξ))
      else 0 := by
  dsimp only [targetGoodTerminalMatrix]
  simp only [terminalAttackedDecodedDensity_average π errors _ raw b hLow]
  by_cases hs : ∀ i, MeasurementBasis.z.undetectedFlip v π (errors i)
  · rw [if_pos hs]
    simp only [if_pos hs,Matrix.mul_smul,Matrix.smul_mul,← Finset.smul_sum]
    rw [smul_comm, targetGoodTerminal_work_average v lam C h π ξ b,smul_smul]
  · rw [if_neg hs]
    simp only [if_neg hs,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero,smul_zero]

/-- The native accepted good contribution is a single scalar multiple of
the compiled target law. The ciphertext operator may retain all internal
and terminal raw reports. Structural choices, decoded gate trajectories,
and the outer Pauli labels can all be included in the history index. -/
theorem targetGoodTerminal_good_sum {R B H : Type*}
    [Fintype R] [DecidableEq R] [Fintype B] [Fintype H]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : H → Equiv.Perm (Positions v)) (errors : H → RegisterKeys v C.outW.length)
    (hLow : ∀ j i, (MeasurementBasis.z.flipSupport (errors j i)).card < 3 ^ v)
    (ξ : H → R → ℂ)
    (K : H → RegisterBasis v C.outW.length → Matrix B (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ) :
    let N := C.outW.length
    let W := RegisterBasis v (targetGoodWorkWidth lam C h)
    let q := ∑ j : H, if ∀ i, MeasurementBasis.z.undetectedFlip v (π j) (errors j i) then
      (Fintype.card (RegisterBasis v N) : ℝ)⁻¹ *
        ∑ raw, refMass (liveReference W (Matrix.vecMulVec (ξ j) (star (ξ j)))) (K j raw)
      else 0
    ∀ b : Qubits C.outW.length,
      (∑ j : H, ∑ raw, refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw)) =
        q * compiledTargetLaw lam C (some (List.ofFn b)) := by
  intro N W q b
  dsimp only [q]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  let p := compiledTargetLaw lam C (some (List.ofFn b))
  by_cases hs : ∀ i, MeasurementBasis.z.undetectedFlip v (π j) (errors j i)
  · have he (raw : RegisterBasis v N) :
        refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw) =
          ((Fintype.card (RegisterBasis v N) : ℝ)⁻¹ * p) *
            refMass (liveReference W (Matrix.vecMulVec (ξ j) (star (ξ j)))) (K j raw) := by
      rw [targetGoodTerminal_fixedRaw_matrix v lam C h (π j) (errors j) (hLow j),if_pos hs]
      rw [show ((Fintype.card (RegisterBasis v N) : ℂ)⁻¹ * (p : ℂ)) =
          Complex.ofReal ((Fintype.card (RegisterBasis v N) : ℝ)⁻¹ * p) by
        rw [Complex.ofReal_mul,Complex.ofReal_inv,Complex.ofReal_natCast]]
      exact refMass_realScale _ _ _
    simp only [he,if_pos hs,← Finset.mul_sum]
    ring
  · have he (raw : RegisterBasis v N) :
        refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw) = 0 := by
      rw [targetGoodTerminal_fixedRaw_matrix v lam C h (π j) (errors j) (hLow j),if_neg hs]
      simp only [refMass,Matrix.mul_zero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    simp only [he,if_neg hs,Finset.sum_const_zero,zero_mul]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCompiledReplay


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout Distillation

/-- A completed target gate is replayed from the original verifier
context at its literal compiled gate index. The callback can use that
index to locate all of the gate's chronological replies. -/
def targetLiveCompiledInstructions (lam : ℕ) (C : TargetCircuit) (completed : ℕ) (context : Str) : List (Bool × Str) :=
  let tags := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  (List.range completed).map fun i => (tags.getD i false,tup [context,unary i])

theorem targetLiveCompiledInstructions_at (lam : ℕ) (C : TargetCircuit) (completed : ℕ) (context : Str)
    (i : Fin (compiledTargetWord lam C).length) (h : i.val < completed) :
    (targetLiveCompiledInstructions lam C completed context)[i.val]? =
      some (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i]),tup [context,unary i.val]) := by
  rw [targetLiveCompiledInstructions,List.getElem?_map,List.getElem?_eq_getElem (by simpa only [List.length_range] using h),
    List.getElem_range,Option.map_some,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using i.isLt),
    List.getElem_map]
  rfl

private theorem cvqcPrivate7_const_polytime (s : Str) : PolyTimeComputable (fun _ : Str => s) := by
  have he : StringTransducers.rewriteBits s [] (fun _ => []) = fun _ : Str => s := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact he ▸ StringTransducers.rewriteBits_polytime ..

/-- Construct the actual sequence of live-table feedback requests up to
any fixed completed gate count, keeping the verifier context unchanged. -/
theorem targetLiveCompiledReplayRecords_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C completed cap seed context, completed ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary completed,unary cap,seed,context]) =
        tup (targetLiveReplayRecords cap seed (targetLiveCompiledInstructions lam C completed context)) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  choose field hField hF using (fun j : Fin 5 => tupField_polytime j)
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let tagHeader := tags ∘ compile ∘ field 0 ∘ pair 0
  have hTagHeader : PolyTimeComputable tagHeader := hTags.comp (hCompile.comp ((hField 0).comp (hPair 0)))
  let find (w : Str) := slice (tup [tagHeader w,pair 1 w,unary 1])
  have hFind : PolyTimeComputable find := by
    apply hSlice.comp
    apply tuple_polytime [tagHeader,pair 1,(fun _ => unary 1)]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hTagHeader
    · exact hPair 1
    · exact cvqcPrivate7_const_polytime _
  let code (w : Str) := unary (if w.head?.getD false then 2 else 1)
  obtain ⟨operation,hOperation,hOp⟩ := FiniteStateReadout.bounded_polytime 1 code
  let payload (w : Str) := tup [field 4 (pair 0 w),pair 1 w]
  have hPayload : PolyTimeComputable payload := ((hField 4).comp (hPair 0)).tup2 (hPair 1)
  let rowFS := [operation ∘ find,payload,field 2 ∘ pair 0]
  let row (w : Str) := selfDelim (tup (rowFS.map fun f => f w))
  have hRow : PolyTimeComputable row := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime rowFS
    intro f hf
    simp only [rowFS,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hOperation.comp hFind
    · exact hPayload
    · exact (hField 2).comp (hPair 0)
  obtain ⟨loop,hLoop,hl⟩ := NativeTemplateStream.indexedRows_polytime hRow
  let seed (w : Str) := selfDelim (tup [unary 0,field 3 w,field 2 w])
  have hSeed : PolyTimeComputable seed := by
    apply StringTransducers.selfDelim_polytime.comp
    apply tuple_polytime [(fun _ => unary 0),field 3,field 2]
    intro f hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    all_goals first | exact hField _ | exact cvqcPrivate7_const_polytime _
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have he : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact he ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => seed w ++ loop (tup [w,field 1 w]),
    hSeed.append (hLoop.comp (hIdentity.tup2 (hField 1))),?_⟩
  intro lam C completed cap initial context hFit
  let x := commonInput lam C
  let bits := (compiledTargetWord lam C).map PhysicalEmitter.gateTag
  let a : Fin 5 → Str := ![x,unary completed,unary cap,initial,context]
  let w := tup (List.ofFn a)
  have hA (j : Fin 5) : field j w = a j := hF j a
  have hSeed' : seed w = selfDelim (targetLiveReplayRecord cap 0 initial) := by
    change selfDelim (tup [unary 0,field 3 w,field 2 w]) = _
    rw [hA,hA]
    rfl
  have hOne (i : ℕ) (hi : i ∈ List.range completed) :
      row (tup [w,unary i]) = selfDelim (targetLiveReplayRecord cap (if bits.getD i false then 2 else 1)
        (tup [context,unary i])) := by
    let p := tup [w,unary i]
    have hH : pair 0 p = w := hP 0 ![w,unary i]
    have hI : pair 1 p = unary i := hP 1 ![w,unary i]
    have hTags' : tagHeader p = bits := by
      change tags (compile (field 0 (pair 0 p))) = _
      rw [hH,show field 0 w = x from hA 0,show compile x = PhysicalEmitter.encodeWord (compiledTargetWord lam C) from hc lam C,ht]
    have hLt : i < bits.length := by
      simpa only [bits,List.length_map] using (List.mem_range.mp hi).trans_le hFit
    have hFind' : find p = [bits.getD i false] := by
      change slice (tup [tagHeader p,pair 1 p,unary 1]) = _
      rw [hTags',hI,hs _ _ _ (by omega),List.getD_eq_getElem _ _ hLt,List.drop_eq_getElem_cons hLt]
      rfl
    change selfDelim (tup [operation (find p),tup [field 4 (pair 0 p),pair 1 p],field 2 (pair 0 p)]) = _
    rw [hFind',hOp _ (by simp),hH,hI,hA,hA]
    rfl
  change seed w ++ loop (tup [w,field 1 w]) = _
  rw [hSeed',show field 1 w = unary completed from hA 1,hl,List.flatMap_congr hOne]
  simp only [targetLiveReplayRecords,targetLiveCompiledInstructions,tup,List.map_map,List.flatMap_cons,
    List.flatMap_map,Function.comp_def,bits]

/-- Run the live-table controller directly on the original compiled gate
prefix and the supplied verifier context. -/
theorem targetLiveReplayFromCompiled_polytime {advance : Bool → Str → Str → Option Str}
    (hStep : ∀ tag : Bool, ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ payload state, f (tup [payload,state]) = encOpt (advance tag payload state)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ lam C completed cap seed context, completed ≤ (compiledTargetWord lam C).length →
        let instructions := targetLiveCompiledInstructions lam C completed context
        (∀ pre : List (Bool × Str), pre <+: instructions →
          (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤ cap) →
        f (tup [commonInput lam C,unary completed,unary cap,seed,context]) =
          encOpt (instructions.foldl (targetLiveAdvance advance) (some seed)) := by
  obtain ⟨records,hRecords,hr⟩ := targetLiveCompiledReplayRecords_polytime
  obtain ⟨replay,hReplay,h⟩ := targetLiveReplay_polytime hStep
  refine ⟨replay ∘ records,hReplay.comp hRecords,?_⟩
  intro lam C completed cap seed context hFit instructions hCap
  change replay (records (tup [commonInput lam C,unary completed,unary cap,seed,context])) = _
  rw [hr lam C completed cap seed context hFit]
  exact h cap seed instructions hCap

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalOriginal


set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ RealCompilerLayout Distillation
open scoped Matrix Kronecker Classical
attribute [local irreducible] targetTicketBits targetWorkNumbering

private abbrev cvqcPrivate8_FullWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate8_PadRecord (v n : ℕ) := Fin n → Report v × Report v

/-- The original joint pad tape splits into the consumed output-packet
masks and the untouched compiler-work masks. This is a bijective
reindexing of the original variable, preserving its uniform measure. -/
noncomputable def targetTerminalPadSplit (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) :
    cvqcPrivate8_PadRecord v (cvqcPrivate8_FullWidth lam C) ≃
      cvqcPrivate8_PadRecord v C.outW.length × cvqcPrivate8_PadRecord v (targetGoodWorkWidth lam C h) :=
  (selectedRegister (targetOutputSelection lam C h) (Report v × Report v)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr (targetWorkNumbering lam C h) (Equiv.refl _)))

/-- The conditional output amplitude just before the actual read, with
the work frame from the original full live register still applied. -/
noncomputable def targetGoodTerminalOriginalAmplitude {R : Type*}
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (cvqcPrivate8_FullWidth lam C)) (ξ : R → ℂ) (b : Qubits C.outW.length)
    (z : RegisterBasis v (targetGoodWorkWidth lam C h) × R) : ℂ :=
  let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
  focusSelectedRegister (targetOutputSelection lam C h) π keys
    (fun y r => (logical y : ℂ) * ξ r) b (z.1 ∘ targetWorkNumbering lam C h,z.2)

theorem targetGoodTerminalOriginalAmplitude_eq {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (cvqcPrivate8_FullWidth lam C)) (ξ : R → ℂ) (b : Qubits C.outW.length) :
    targetGoodTerminalOriginalAmplitude v lam C h π keys ξ b =
      (packetBankPadMatrix π (targetTerminalWorkKeys lam C h keys) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ
        targetGoodTerminalAmplitude v lam C h ξ b := by
  funext z
  rw [targetGoodTerminalOriginalAmplitude,targetGoodTerminal_focus_workPads]
  have hz : targetTerminalWorkBasis lam C h (z.1 ∘ targetWorkNumbering lam C h) = z.1 := by
    funext j
    change z.1 (targetWorkNumbering lam C h ((targetWorkNumbering lam C h).symm j)) = z.1 j
    rw [Equiv.apply_symm_apply]
  rw [hz,Prod.eta]

/-- Before the two terminal pad sums are reordered, this is the literal
decoder branch using the selected keys from the single original full
pad tape and its untouched work registers. -/
noncomputable def targetGoodTerminalOriginalDensity {R : Type*}
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length) (pad : cvqcPrivate8_PadRecord v (cvqcPrivate8_FullWidth lam C)) (ξ : R → ℂ)
    (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    Matrix (RegisterBasis v (targetGoodWorkWidth lam C h) × R) (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ :=
  let keys := fun i => padComponents (Positions v) (pad i)
  terminalAttackedDecodedDensity π errors (keys ∘ targetOutputSelection lam C h)
    (targetGoodTerminalOriginalAmplitude v lam C h π keys ξ) raw b

private theorem cvqcPrivate8_uniformTerminalOperatorAverage {T M P J : Type*}
    [Fintype T] [Fintype M] [Fintype P] [Fintype J]
    (split : T ≃ M × P) (F : P → Matrix J J ℂ) (D : M → Matrix J J ℂ)
    (A : T → Matrix J J ℂ) (hTerm : ∀ k, A k = F (split k).2 * D (split k).1 * (F (split k).2)ᴴ) :
    (Fintype.card T : ℂ)⁻¹ • (∑ k, A k) =
      (Fintype.card P : ℂ)⁻¹ • (∑ p, F p * ((Fintype.card M : ℂ)⁻¹ • ∑ m, D m) * (F p)ᴴ) := by
  simp only [hTerm]
  rw [← Equiv.sum_comp split.symm,Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_comm]
  have hCard : (Fintype.card T : ℂ) = (Fintype.card M : ℂ) * (Fintype.card P : ℂ) := by
    rw [Fintype.card_congr split,Fintype.card_prod,Nat.cast_mul]
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_sum,Matrix.sum_mul,← Finset.smul_sum,smul_smul,hCard,mul_inv_rev]

/-- The same original full pad sum equals its measured-output and
unused-work averages. Arbitrary quantum references and literal raw
report labels are preserved by this identity. -/
theorem targetGoodTerminal_originalKeys_average {R : Type*} [Fintype R] [DecidableEq R]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (errors : RegisterKeys v C.outW.length) (ξ : R → ℂ)
    (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    let T := cvqcPrivate8_PadRecord v (cvqcPrivate8_FullWidth lam C)
    (Fintype.card T : ℂ)⁻¹ • (∑ k : T, targetGoodTerminalOriginalDensity v lam C h π errors k ξ raw b) =
      targetGoodTerminalMatrix v lam C h π errors ξ raw b := by
  intro T
  let M := cvqcPrivate8_PadRecord v C.outW.length
  let P := cvqcPrivate8_PadRecord v (targetGoodWorkWidth lam C h)
  let split := targetTerminalPadSplit v lam C h
  let D (m : M) := terminalAttackedDecodedDensity π errors (fun i => padComponents (Positions v) (m i))
    (targetGoodTerminalAmplitude v lam C h ξ) raw b
  let F (p : P) := packetBankPadMatrix π (fun i => padComponents (Positions v) (p i)) ⊗ₖ (1 : Matrix R R ℂ)
  have hTerm (k : T) : targetGoodTerminalOriginalDensity v lam C h π errors k ξ raw b =
      F (split k).2 * D (split k).1 * (F (split k).2)ᴴ := by
    dsimp only [targetGoodTerminalOriginalDensity]
    have hAmp :
        targetGoodTerminalOriginalAmplitude v lam C h π (fun i => padComponents (Positions v) (k i)) ξ =
          fun a => F (split k).2 *ᵥ targetGoodTerminalAmplitude v lam C h ξ a :=
      funext (targetGoodTerminalOriginalAmplitude_eq v lam C h π _ ξ)
    rw [hAmp,terminalAttackedDecodedDensity_map]
    have hFirst : (split k).1 = k ∘ targetOutputSelection lam C h :=
      selectedRegister_apply_used (targetOutputSelection lam C h) k
    simp only [D,hFirst,Function.comp_apply]
    rfl
  exact cvqcPrivate8_uniformTerminalOperatorAverage split F D _ hTerm

/-- The good output law uses the original full key tape and original
decoder at each fixed raw report, before any key-coordinate splitting. -/
theorem targetGoodTerminal_originalKeys_good_sum {R B H : Type*}
    [Fintype R] [DecidableEq R] [Fintype B] [Fintype H]
    (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : H → Equiv.Perm (Positions v)) (errors : H → RegisterKeys v C.outW.length)
    (hLow : ∀ j i, (MeasurementBasis.z.flipSupport (errors j i)).card < 3 ^ v)
    (ξ : H → R → ℂ)
    (K : H → RegisterBasis v C.outW.length → Matrix B (RegisterBasis v (targetGoodWorkWidth lam C h) × R) ℂ) :
    ∃ q : ℝ, ∀ b : Qubits C.outW.length,
      let T := cvqcPrivate8_PadRecord v (cvqcPrivate8_FullWidth lam C)
      (∑ j : H, ∑ raw, (Fintype.card T : ℝ)⁻¹ * ∑ k : T,
        refMass (targetGoodTerminalOriginalDensity v lam C h (π j) (errors j) k (ξ j) raw b) (K j raw)) =
      q * compiledTargetLaw lam C (some (List.ofFn b)) := by
  let T := cvqcPrivate8_PadRecord v (cvqcPrivate8_FullWidth lam C)
  let W := RegisterBasis v (targetGoodWorkWidth lam C h)
  let q := ∑ j : H, if ∀ i, MeasurementBasis.z.undetectedFlip v (π j) (errors j i) then
    (Fintype.card (RegisterBasis v C.outW.length) : ℝ)⁻¹ *
      ∑ raw, refMass (liveReference W (Matrix.vecMulVec (ξ j) (star (ξ j)))) (K j raw)
    else 0
  have hGood : ∀ b : Qubits C.outW.length,
      (∑ j, ∑ raw, refMass (targetGoodTerminalMatrix v lam C h (π j) (errors j) (ξ j) raw b) (K j raw)) =
        q * compiledTargetLaw lam C (some (List.ofFn b)) := targetGoodTerminal_good_sum v lam C h π errors hLow ξ K
  refine ⟨q,?_⟩
  intro b
  dsimp only
  rw [← hGood b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro raw _
  have hh := congrArg (fun X : Matrix _ _ ℂ => refMass X (K j raw))
    (targetGoodTerminal_originalKeys_average v lam C h (π j) (errors j) (ξ j) raw b)
  change refMass ((Fintype.card T : ℂ)⁻¹ • ∑ k : T,
    targetGoodTerminalOriginalDensity v lam C h (π j) (errors j) k (ξ j) raw b) (K j raw) = _ at hh
  rw [← Complex.ofReal_natCast,← Complex.ofReal_inv,refMass_realScale,refMass_sum] at hh
  exact hh

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZRootOrdinal


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ Distillation

/-- Count the earlier target CCZ instructions to select the corresponding
tree from the original Section 10 root ledger. -/
def targetCCZRootOrdinal (lam : ℕ) (C : TargetCircuit) (i : ℕ) : ℕ :=
  (((compiledTargetWord lam C).take i).filter PhysicalEmitter.gateTag).length

private theorem cvqcPrivate9_cczRootJobIndices_append (before after : List PreparationTreeKind) :
    cczRootJobIndices (before++after) =
      cczRootJobIndices before ++ (cczRootJobIndices after).map (before.length+·) := by
  unfold cczRootJobIndices
  rw [List.length_append,List.range_add,List.filter_append,List.filter_map]
  congr 1
  · apply List.filter_congr
    intro j hj
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_append_left (List.mem_range.mp hj)]
  · apply congrArg (List.map (before.length+·))
    apply List.filter_congr
    intro j _
    simp only [Function.comp_def,List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left]

private theorem cvqcPrivate9_ccZGateJob_filter (nodes : ℕ) (tag : Bool) :
    (gatePreparationJobs nodes tag).filter (fun k => decide (k = .ccz)) =
      if tag then [.ccz] else [] := by
  cases tag
  · rfl
  · simp only [gatePreparationJobs,List.filter_append]
    have hTick : ∀ raw ∈ cczDistillationNodeJobs, (decide (raw = PreparationTreeKind.ccz)) = false := by decide
    have hAux : ((List.replicate nodes cczDistillationNodeJobs).flatten).filter (fun k => decide (k = .ccz)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro raw hr
      obtain ⟨job,hj,hMem⟩ := List.mem_flatten.mp hr
      have hj' := (List.mem_replicate.mp hj).2
      rw [hTick raw (hj' ▸ hMem)]
      decide
    rw [hAux]
    rfl

theorem preparationJobs_cczRootIndices_length (logical nodes : ℕ) (tags : Str) :
    (cczRootJobIndices (preparationJobs logical nodes tags)).length = (tags.filter id).length := by
  rw [cczRootJobIndices_length]
  unfold preparationJobs
  rw [List.filter_append,List.length_append]
  have hZeros : (List.replicate logical PreparationTreeKind.zero).filter (fun k => decide (k = .ccz)) = [] := by simp
  rw [hZeros,List.length_nil,Nat.zero_add]
  induction tags with
  | nil => rfl
  | cons tag tags ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,cvqcPrivate9_ccZGateJob_filter,ih]
    cases tag <;> simp [Nat.add_comm]

private theorem cvqcPrivate9_cczRootJobIndices_head (nodes : ℕ) (after : List PreparationTreeKind) :
    (cczRootJobIndices (gatePreparationJobs nodes true++after))[0]? = some 0 := by
  let tail := cczEvaluationJobs.tail ++ (List.replicate nodes cczDistillationNodeJobs).flatten ++ after
  have h : gatePreparationJobs nodes true ++ after = .ccz :: tail := rfl
  rw [h]
  unfold cczRootJobIndices
  rw [List.length_cons,show tail.length+1 = 1+tail.length by omega,List.range_add,List.filter_append]
  rfl

/-- The original accepted CCZ ledger indexes exactly the resource
interval of the current compiled target instruction. -/
theorem targetCCZRootOrdinal_at (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C)))
    (hGate : (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2)) :
    (cczRootJobIndices (protocolPreparationJobs lam C))[targetCCZRootOrdinal lam C i.val]? =
      some (targetInstructionRosterBase lam C i.val) := by
  let μ := protocolScale lam C.encode.length
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  let logical := ambientWidth C.n (targetTicketBits lam C)
  let word := compiledTargetWord lam C
  let nodes := cczDistillationNodes depth
  let tag := (PhysicalEmitter.gateTag : RealInstr logical → Bool)
  let realJobs := gatePreparationJobs nodes ∘ tag
  let before := List.replicate logical PreparationTreeKind.zero ++ (word.take i.val).flatMap realJobs
  let after := (word.drop (i.val+1)).flatMap realJobs
  have hWord : word = word.take i.val ++ word[i] :: word.drop (i.val+1) :=
    (List.take_append_drop i.val word).symm.trans
      (congrArg (word.take i.val ++ ·) (List.drop_eq_getElem_cons i.isLt))
  have hJobs : protocolPreparationJobs lam C = before ++ (gatePreparationJobs nodes true ++ after) := by
    change List.replicate logical PreparationTreeKind.zero ++ (word.map tag).flatMap (gatePreparationJobs nodes) = _
    rw [List.flatMap_map]
    have hFlat : word.flatMap realJobs = ((word.take i.val).flatMap realJobs) ++ (gatePreparationJobs nodes true ++ after) := by
      calc
        _ = (word.take i.val ++ word[i] :: word.drop (i.val+1)).flatMap realJobs := congrArg (List.flatMap realJobs) hWord
        _ = _ := by
          simp only [List.flatMap_append,List.flatMap_cons]
          have hHead : realJobs word[i] = gatePreparationJobs nodes true := congrArg realJobs hGate
          rw [hHead]
    change List.replicate logical PreparationTreeKind.zero ++ word.flatMap realJobs = _
    rw [hFlat]
    simp only [before,List.append_assoc]
  have hCount : (cczRootJobIndices before).length = targetCCZRootOrdinal lam C i.val := by
    have he : before = preparationJobs logical nodes ((word.take i.val).map tag) := by
      unfold before preparationJobs
      rw [List.flatMap_map]
      rfl
    rw [he,preparationJobs_cczRootIndices_length,List.filter_map,List.length_map]
    rfl
  have hLen : before.length = targetInstructionRosterBase lam C i.val := by
    simp only [before,List.length_append,List.length_replicate,targetInstructionRosterBase,word,logical,realJobs,tag,nodes,depth,μ]
  rw [hJobs,cvqcPrivate9_cczRootJobIndices_append,← hCount,List.getElem?_append_right le_rfl,Nat.sub_self,List.getElem?_map,
    cvqcPrivate9_cczRootJobIndices_head,Option.map_some,hLen,Nat.add_zero]

/-- Compile the root ordinal by counting earlier CCZ tags in the
same emitted H/CCZ word as the rest of the protocol. -/
theorem targetCCZRootOrdinal_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ lam C i, i ≤ (compiledTargetWord lam C).length →
      f (tup [commonInput lam C,unary i]) = unary (targetCCZRootOrdinal lam C i) := by
  obtain ⟨compile,hCompile,hc⟩ := compiledTargetWord_polytime
  obtain ⟨tags,hTags,ht⟩ := PhysicalEmitter.gateTags_polytime
  obtain ⟨slice,hSlice,hs⟩ := rawBitSlice_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let zero := StringTransducers.rewriteBits [] [] (fun _ => [])
  have hZero : PolyTimeComputable zero := StringTransducers.rewriteBits_polytime ..
  let row := tags ∘ compile ∘ pair 0
  have hRow : PolyTimeComputable row := hTags.comp (hCompile.comp (hPair 0))
  let cut (w : Str) := slice (tup [row w,zero w,pair 1 w])
  have hCut : PolyTimeComputable cut := by
    apply hSlice.comp
    apply tuple_polytime [row,zero,pair 1]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hRow
    · exact hZero
    · exact hPair 1
  let keep := StringTransducers.rewriteBits [] [] (fun b => if b then [true] else [])
  have hKeep : PolyTimeComputable keep := StringTransducers.rewriteBits_polytime ..
  refine ⟨keep ∘ cut,hKeep.comp hCut,?_⟩
  intro lam C i hi
  let x := commonInput lam C
  let w := tup [x,unary i]
  let word := compiledTargetWord lam C
  have hr : row w = word.map PhysicalEmitter.gateTag := by
    change tags (compile (pair 0 w)) = _
    rw [show pair 0 w = x from hP 0 ![x,unary i],show compile x = PhysicalEmitter.encodeWord word from hc lam C,ht]
  have hz : zero w = unary 0 := by simp [zero,StringTransducers.rewriteBits,unary]
  have hCut' : cut w = (word.take i).map PhysicalEmitter.gateTag := by
    change slice (tup [row w,zero w,pair 1 w]) = _
    rw [hr,hz,show pair 1 w = unary i from hP 1 ![x,unary i],hs _ _ _ (by simpa only [List.length_map,Nat.zero_add] using hi),
      List.drop_zero,← List.map_take]
  have hKeep' (l : List Bool) : keep l = unary (l.filter id).length := by
    induction l with
    | nil => rfl
    | cons b tail ih =>
      cases b <;> simp [keep,StringTransducers.rewriteBits,unary] at ih ⊢
      all_goals first | exact ih | exact congrArg (true :: ·) ih
  change keep (cut w) = _
  rw [hCut',hKeep',List.filter_map,List.length_map]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalTranscript


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ HonestSourceEval RealCompilerLayout
open scoped Classical

theorem targetTerminalWires_length (lam : ℕ) (C : TargetCircuit) :
    (targetTerminalWires lam C).length = C.outW.length := List.length_map _

theorem targetOutputSelection_get (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (j : Fin (targetTerminalWires lam C).length) :
    (targetTerminalWires lam C)[j] =
      targetOutputSelection lam C h (Fin.cast (targetTerminalWires_length lam C) j) := by
  have hGet := List.getElem_of_eq (targetOutputSelection_wires lam C h).symm j.isLt
  rw [List.getElem_ofFn] at hGet
  exact hGet

/-- The terminal packet chart is obtained by restricting the actual final
physical live table to the output ordinals. -/
def targetOutputPacketPlace {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient) :
    Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient :=
  ((targetOutputSelection lam C h).prodMap (Function.Embedding.refl _)).trans place

theorem targetOutputPacketPlace_read {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient)
    (j : Fin (targetTerminalWires lam C).length) :
    nativePacketReadEval .z (targetTerminalPacketPlace place ((targetTerminalWires lam C)[j])) =
      nativePacketReadEval .z (targetTerminalPacketPlace (targetOutputPacketPlace lam C h place)
        (Fin.cast (targetTerminalWires_length lam C) j)) := by
  congr 1
  apply Function.Embedding.ext
  intro a
  change place ((targetTerminalWires lam C)[j],a.2) =
    place (targetOutputSelection lam C h (Fin.cast (targetTerminalWires_length lam C) j),a.2)
  rw [targetOutputSelection_get lam C h j]

theorem targetOutputPacketPlace_basis {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    (ambientPacketBasis (targetOutputPacketPlace lam C h place) x).1 =
      (ambientPacketBasis place x).1 ∘ targetOutputSelection lam C h := by
  funext j a
  rw [ambientPacketBasis_used]
  change packetBit (x (place (targetOutputSelection lam C h j,finProdFinEquiv a))) =
    (ambientPacketBasis place x).1 (targetOutputSelection lam C h j) a
  rw [ambientPacketBasis_used]

/-- The original guarded final callback, evaluated on the actual clipped
padded transcript, returns precisely the strict decoded output packet
string. The physical chart can be the final table of the original actor. -/
theorem targetGoodTerminal_originalDecoder {v ambient reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin ambient)
    (raw : RegisterBasis v C.outW.length) (tr : List (Str × Str)) (start cap : ℕ)
    (hRounds : start+(targetTerminalWires lam C).length ≤ tr.length) (hWidth : 3*7^v ≤ reports)
    (output : Option Str)
    (hOutput : output = targetTerminalOutput (List.ofFn fun j : Fin (targetTerminalWires lam C).length =>
      let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
      if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[j])
        (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none))
    (hRaw : ∀ j : Fin (targetTerminalWires lam C).length, (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap =
      List.ofFn (literalTerminalPaddedReport (reports := reports) (targetOutputPacketPlace lam C h place) raw
        (Fin.cast (by simp only [targetTerminalWires_length,targetTerminalPacketOrder,List.length_ofFn]) j)))
    (b : Qubits C.outW.length) :
    output = some (List.ofFn b) ↔ decodeRegisterZ v C.outW.length π (keys ∘ targetOutputSelection lam C h) raw = some b := by
  let wires := targetTerminalWires lam C
  let E := targetOutputPacketPlace lam C h place
  let padded := literalTerminalPaddedReport (reports := reports) E raw
  have hb : (targetTerminalPacketOrder C.outW.length).length = C.outW.length := List.length_ofFn
  have ha : wires.length = (targetTerminalPacketOrder C.outW.length).length := (targetTerminalWires_length lam C).trans hb.symm
  have hPadded : output =
      targetTerminalReplyOutput π keys wires (padded ∘ Fin.cast ha) := by
    rw [hOutput]
    exact targetTerminalReplyOutput_ofTranscript π keys wires _ tr start cap hRounds hWidth hRaw
  rw [hPadded]
  have hChange : targetTerminalReplyOutput π keys wires (padded ∘ Fin.cast ha) =
      targetTerminalReplyOutput π (keys ∘ targetOutputSelection lam C h)
        (targetTerminalPacketOrder C.outW.length) padded := by
    unfold targetTerminalReplyOutput
    apply congrArg
    apply List.ext_getElem
    · simp only [List.length_ofFn,ha]
    · intro j hJ hJ'
      simp only [List.getElem_ofFn,Function.comp_apply]
      let a : Fin wires.length := ⟨j,by simpa only [List.length_ofFn] using hJ⟩
      let a' : Fin (targetTerminalPacketOrder C.outW.length).length := Fin.cast ha a
      change MeasurementBasis.z.decode v π (keys wires[a])
        (nativeRawPacket (reports := 1) (fun k => (List.ofFn (padded a')).getD k.val false) 0) =
        MeasurementBasis.z.decode v π (keys (targetOutputSelection lam C h ((targetTerminalPacketOrder C.outW.length)[a'])))
        (nativeRawPacket (reports := 1) (fun k => (List.ofFn (padded a')).getD k.val false) 0)
      rw [targetOutputSelection_get lam C h a,targetTerminalPacketOrder_get a']
      rfl
  rw [hChange]
  exact literalTerminalPaddedReport_decoder π (keys ∘ targetOutputSelection lam C h) E raw hWidth b

/-- The original decoder reads only the report prefix. A malicious
continuation may retain arbitrary extra bytes and every copy of the
physical raw packet. -/
theorem targetGoodTerminal_originalDecoder_ofRawPacket {v : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (π : Equiv.Perm (Positions v)) (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (raw : RegisterBasis v C.outW.length) (tr : List (Str × Str)) (start cap : ℕ)
    (hRounds : start+(targetTerminalWires lam C).length ≤ tr.length)
    (output : Option Str)
    (hOutput : output = targetTerminalOutput (List.ofFn fun j : Fin (targetTerminalWires lam C).length =>
      let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
      if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[j])
        (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none))
    (hRaw : ∀ j : Fin (targetTerminalWires lam C).length,
      let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
      3*7^v ≤ word.length ∧ nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0 =
        raw (Fin.cast (targetTerminalWires_length lam C) j)) (b : Qubits C.outW.length) :
    output = some (List.ofFn b) ↔ decodeRegisterZ v C.outW.length π (keys ∘ targetOutputSelection lam C h) raw = some b := by
  rw [hOutput]
  have hEq :
      (List.ofFn fun j : Fin (targetTerminalWires lam C).length =>
        let word := (tr[start+j.val]'(by have := j.isLt; omega)).2.take cap
        if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[j])
          (nativeRawPacket (reports := 1) (fun k => word.getD k.val false) 0) else none) =
      List.ofFn (fun j : Fin C.outW.length => MeasurementBasis.z.decode v π (keys (targetOutputSelection lam C h j)) (raw j)) := by
    apply List.ext_getElem
    · simp only [List.length_ofFn,targetTerminalWires_length]
    · intro j hj hj'
      simp only [List.getElem_ofFn]
      let i : Fin (targetTerminalWires lam C).length := ⟨j,by simpa only [List.length_ofFn] using hj⟩
      have hi := hRaw i
      dsimp only at hi
      change (if 3*7^v ≤ ((tr[start+i.val]'(by have := i.isLt; omega)).2.take cap).length then
        MeasurementBasis.z.decode v π (keys (targetTerminalWires lam C)[i])
          (nativeRawPacket (reports := 1) (fun k => ((tr[start+i.val]'(by have := i.isLt; omega)).2.take cap).getD k.val false) 0)
        else none) = _
      rw [if_pos hi.1,hi.2,targetOutputSelection_get lam C h i]
      rfl
  rw [hEq,targetTerminalOutput_eq_some_iff,List.map_ofFn,List.ofFn_inj,funext_iff,decodeRegisterZ_eq_some]
  rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZRootFromView


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ TrapCode
attribute [local irreducible] protocolScale

/-- The original Section 10 state determines the literal target root records. -/
def TargetCCZRootFromViewSpec (f : Str → Str) : Prop :=
∀ {ambient : ℕ} (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (start first : ℕ)
  (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
  (i : Fin (compiledTargetWord lam C).length) (operands : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))),
  ∀ (hGate : (compiledTargetWord lam C)[i] = .ccz (operands 0) (operands 1) (operands 2)),
  let x := commonInput lam C
  let μ := protocolScale lam C.encode.length
  let v := Nat.clog 3 (μ^3)
  let depth := Nat.clog 2 (μ^3+2*(8*μ)+1)
  ∀ (R : NativeCCZRun v depth ambient) (hJobs : R.jobs = protocolPreparationJobs lam C) (hDepth : 0 < depth),
    let k := targetCCZRootOrdinal lam C i.val
    let hk : k < (cczRootJobIndices R.jobs).length := (List.getElem?_eq_some_iff.mp
      (hJobs.symm ▸ targetCCZRootOrdinal_at lam C i operands hGate)).choose
    let root := R.rootAt ⟨k,hk⟩
    let current := R.stateAt split tracks first (V.msgBound x) tr
    let view := V.view x tape tr
    let c := tup [view,unary (7^v),unary (3*7^v),unary (4^depth),
      wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster,unary start]
    f (tup [c,unary i.val,encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))]) =
      encOpt (current.map fun s =>
        let place := targetCCZRootPlacement root.layout hDepth (k*cczDistillationNodes depth) s
        let orig := targetCCZRootOrigin root.layout hDepth (k*cczDistillationNodes depth) s root.keyDigits
        tup [tup (targetRetainedPackets place orig s),tup (List.ofFn fun r => (orig r).code)])

/-- Obtain the magic inputs of the current compiled CCZ directly from
the accepted Sections 8–10 roster and its actual clipped replay state. -/
theorem targetCCZRootFromView_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZRootFromViewSpec f := by
  obtain ⟨root,hRoot,hr⟩ := targetCCZRootPackets_polytime
  obtain ⟨ordinal,hOrdinal,ho⟩ := targetCCZRootOrdinal_polytime
  obtain ⟨base,hBase,hb⟩ := targetInstructionRosterBase_polytime
  obtain ⟨frontHeader,hFrontHeader,hh⟩ := protocolPreparationTapeHeader_polytime
  obtain ⟨count,hCount,hc⟩ := cczDistillationNodeCount_polytime
  choose field hField hF using (fun j : Fin 3 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 7 => tupField_polytime j)
  obtain ⟨power,hPower,hp⟩ := tupField_polytime (3 : Fin 4)
  let part (j : Fin 7) := ctx j ∘ field 0
  have hPart (j : Fin 7) : PolyTimeComputable (part j) := (hCtx j).comp (hField 0)
  let common := field 0 ∘ part 0
  have hCommon : PolyTimeComputable common := (hField 0).comp (hPart 0)
  let req (w : Str) := tup [common w,field 1 w]
  have hReq : PolyTimeComputable req := hCommon.tup2 (hField 1)
  let publicBase := base ∘ req
  have hPublicBase : PolyTimeComputable publicBase := hBase.comp hReq
  let publicIndex := ordinal ∘ req
  have hPublicIndex : PolyTimeComputable publicIndex := hOrdinal.comp hReq
  let nodes := count ∘ power ∘ frontHeader ∘ common
  have hNodes : PolyTimeComputable nodes := hCount.comp (hPower.comp (hFrontHeader.comp hCommon))
  let fs := [publicBase,part 3,part 2,nodes,publicIndex,part 5]
  let layout (w : Str) := tup (fs.map fun fn => fn w)
  have hLayout : PolyTimeComputable layout := by
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hPublicBase | exact hPart _ | exact hNodes | exact hPublicIndex
  refine ⟨fun w => root (tup [layout w,field 2 w]),hRoot.comp (hLayout.tup2 (hField 2)),?_⟩
  intro ambient V lam C tape tr start first split tracks i operands hGate x μ v depth R hJobs hDepth k hk q current view c
  let store := encOpt (current.map (NativeCCZVerifierState.code ∘ NativeCCZKeyState.verifierState))
  let a : Fin 3 → Str := ![c,unary i.val,store]
  let w := tup (List.ofFn a)
  let p : Fin 7 → Str := ![view,unary (7^v),unary (3*7^v),unary (4^depth),
    wireList (List.ofFn (flatTrapPermutation R.π)),tup R.roster,unary start]
  let log := tup (tr.flatMap fun t => [t.1.take (V.msgBound x),t.2.take (V.msgBound x)])
  have hA (j : Fin 3) : field j w = a j := hF j a
  have hPart' (j : Fin 7) : part j w = p j := (congrArg (ctx j) (hA 0)).trans (hC j p)
  have hX : common w = x := (congrArg (field 0) (hPart' 0)).trans (hF 0 ![x,tape,log])
  have hArg : req w = tup [x,unary i.val] := by
    change tup [common w,field 1 w] = _
    rw [hX,show field 1 w = unary i.val from hA 1]
  have hAt : (cczRootJobIndices R.jobs)[k]? = some (targetInstructionRosterBase lam C i.val) := by
    rw [hJobs]
    exact targetCCZRootOrdinal_at lam C i operands hGate
  have hBefore : q.before.length = targetInstructionRosterBase lam C i.val := by
    rw [List.getElem?_eq_getElem hk,Option.some.injEq] at hAt
    exact q.prefixLength.trans hAt
  have hB : publicBase w = unary q.before.length := by
    change base (req w) = _
    rw [hArg,hBefore]
    exact hb lam C _ i.isLt.le
  have hI : publicIndex w = unary k := by
    change ordinal (req w) = _
    rw [hArg]
    exact ho lam C _ i.isLt.le
  have hN : nodes w = unary (cczDistillationNodes depth) := by
    change count (power (frontHeader (common w))) = _
    rw [hX,hh]
    let bits := HNTest.NativeMeasurement.protocolCoinPrecision μ
    rw [show power (preparationTapeHeader μ) = unary (14^depth) from
      hp ![unary (7^v),unary bits,unary (4^depth),unary (14^depth)]]
    exact hc depth
  have hLayout' : layout w = tup [unary q.before.length,unary (4^depth),unary (3*7^v),
      unary (cczDistillationNodes depth),unary k,tup q.layout.roster] := by
    change tup [publicBase w,part 3 w,part 2 w,nodes w,publicIndex w,part 5 w] = _
    rw [hB,hI,hN,show part 3 w = unary (4^depth) from hPart' 3,
      show part 2 w = unary (3*7^v) from hPart' 2,show part 5 w = tup R.roster from hPart' 5,q.rosterEq]
  have hState (s : NativeCCZKeyState v) (hs : s ∈ current) :
      s.pads.length = ambient ∧ 42*((k+1)*cczDistillationNodes depth) ≤ s.controls.length ∧
        ∀ d ∈ s.controls,d.length ≤ 2 := by
    obtain ⟨hPad,hControl,hDigits⟩ := R.stateAt_valid split tracks first (V.msgBound x) tr s hs
    refine ⟨hPad,?_,hDigits⟩
    rw [hControl,NativeCCZRun.nodes]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hk))
  change root (tup [layout w,field 2 w]) = _
  rw [hLayout',show field 2 w = store from hA 2]
  exact hr q.layout hDepth k current q.keyDigits hState

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZPrepareRequest


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval UnaryTupleArithmetic RealCompilerLayout TriorthogonalCCZ

private theorem cvqcPrivate12_targetConstant_polytime (word : Str) : PolyTimeComputable (fun _ : Str => word) := by
  have h : StringTransducers.rewriteBits word [] (fun _ => []) = fun _ : Str => word := by
    funext w
    simp [StringTransducers.rewriteBits]
  exact h ▸ StringTransducers.rewriteBits_polytime ..

/-- The three fresh ordered gadgets use the secret switch bits from
their own jobs on the original preparation tape. -/
def targetCCZSecretOrder (base : ℕ) (orders : List Bool) (g : Fin 3) : Bool :=
  orders.getD (base + (5+g.val)) false

theorem targetCCZSecretOrder_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ base orders, (∀ g : Fin 3, base + (5+g.val) < orders.length) →
      f (tup [unary base,tup (orders.map fun b => [b])]) =
        tup (List.ofFn fun g => [targetCCZSecretOrder base orders g]) := by
  obtain ⟨lookup,hLookup,hl⟩ := unaryTupleLookup_polytime
  choose pair hPair hP using (fun j : Fin 2 => tupField_polytime j)
  let shift (g : Fin 3) (w : Str) := pair 0 w ++ unary (5+g.val)
  let order (g : Fin 3) (w : Str) := lookup (tup [shift g w,pair 1 w])
  have hOrder (g : Fin 3) : PolyTimeComputable (order g) :=
    hLookup.comp (((hPair 0).append (cvqcPrivate12_targetConstant_polytime _)).tup2 (hPair 1))
  refine ⟨fun w => tup ((List.ofFn order).map fun fn => fn w),tuple_polytime (List.ofFn order) ?_,?_⟩
  · intro fn hf
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
    exact hOrder j
  intro base orders h
  let table := tup (orders.map fun b => [b])
  let w := tup [unary base,table]
  have hAt (g : Fin 3) : order g w = [targetCCZSecretOrder base orders g] := by
    let index := base + (5+g.val)
    have hIdx : shift g w = unary index := by
      change pair 0 w ++ unary (5+g.val) = _
      rw [show pair 0 w = unary base from hP 0 ![unary base,table]]
      exact (List.replicate_add _ _ true).symm
    change lookup (tup [shift g w,pair 1 w]) = _
    rw [hIdx,show pair 1 w = table from hP 1 ![unary base,table],
      hl _ _ (by simpa only [List.length_map] using h g),List.getElem_map]
    rw [targetCCZSecretOrder,List.getD_eq_getElem _ _ (h g)]
  change tup ((List.ofFn order).map fun fn => fn w) = _
  simp only [List.map_ofFn,Function.comp_def,hAt]

/-- The exact target CCZ request uses the original rooted packets and secret orders. -/
def TargetCCZPrepareRequestSpec (roots offset f : Str → Str) : Prop :=
  ∀ (V : ClassicalVerifier) lam C tape (tr : List (Str × Str)) (i : Fin (compiledTargetWord lam C).length)
    (operand : Fin 3 → Fin (ambientWidth C.n (targetTicketBits lam C))) (live : List Str)
    (hLive : ∀ r, (operand r).val < live.length) (retained perm : Str) (roster : List Str)
    (block width leaves start first : ℕ) (magic : Option (Str × Str)),
    (compiledTargetWord lam C)[i] = .ccz (operand 0) (operand 1) (operand 2) →
    let x := commonInput lam C
    let view := V.view x tape tr
    let c := tup [view,unary block,unary width,unary leaves,perm,tup roster,unary start]
    let base := targetInstructionRosterBase lam C i.val
    let orders := protocolDistillationOrderTable lam C first tape
    offset x = unary first →
    (∀ g : Fin 3, base + (5+g.val) < orders.length) →
    roots (tup [c,unary i.val,retained]) = encOpt (magic.map fun p => tup [p.1,p.2]) →
    f (tup [c,unary i.val,retained,tup live]) =
      encOpt (magic.map fun p =>
        let header := tup [unary width,unary leaves,unary base,tup roster]
        let input := p.1 ++ tup (List.ofFn fun r => live[(operand r).val]'(hLive r))
        let fallback := p.2 ++ p.2
        let replay := targetCCZReplayRequestContext header input fallback (unary block) perm
          (tup (List.ofFn fun g => [targetCCZSecretOrder base orders g]))
        let finish := tup [header,input,fallback,wireList (List.ofFn operand),tup live]
        tup [view,unary i.val,unary width,input,replay,finish,unary start])

/-- Share the original rooted resource, current operand records and
secret order between the native send and completed CCZ feedback. Each
input pad is seeded from its live record. The original root mask backs
each initial input slot in the key loader. -/
theorem targetCCZPrepareRequest_polytime {roots offset : Str → Str}
    (hRoots : PolyTimeComputable roots) (hOffset : PolyTimeComputable offset) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ TargetCCZPrepareRequestSpec roots offset f := by
  obtain ⟨data,hData,hd⟩ := targetCCZLivePackets_polytime
  obtain ⟨orders,hOrders,ho⟩ := protocolDistillationOrderTable_polytime
  obtain ⟨order,hOrder,hb⟩ := targetCCZSecretOrder_polytime
  choose part hPart hP using (fun j : Fin 4 => tupField_polytime j)
  choose ctx hCtx hC using (fun j : Fin 7 => tupField_polytime j)
  choose pair hPair hT using (fun j : Fin 2 => tupField_polytime j)
  choose viewField hViewField hV using (fun j : Fin 3 => tupField_polytime j)
  let cell (j : Fin 4) := part j ∘ pair 0
  have hCell (j : Fin 4) : PolyTimeComputable (cell j) := (hPart j).comp (hPair 0)
  let context (j : Fin 7) := ctx j ∘ cell 0
  have hContext (j : Fin 7) : PolyTimeComputable (context j) := (hCtx j).comp (hCell 0)
  let view := context 0
  let common := viewField 0 ∘ view
  let tape := viewField 1 ∘ view
  have hCommon : PolyTimeComputable common := (hViewField 0).comp (hContext 0)
  have hTape : PolyTimeComputable tape := (hViewField 1).comp (hContext 0)
  let inputs (w : Str) := data (tup [common w,cell 1 w,cell 3 w,cell 2 w])
  have hInputs : PolyTimeComputable inputs := by
    apply hData.comp
    apply tuple_polytime [common,cell 1,cell 3,cell 2]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hCommon | exact hCell _
  let rd (j : Fin 4) := part j ∘ inputs
  have hRd (j : Fin 4) : PolyTimeComputable (rd j) := (hPart j).comp hInputs
  let magic (j : Fin 2) := pair j ∘ pair 1
  have hMagic (j : Fin 2) : PolyTimeComputable (magic j) := (hPair j).comp (hPair 1)
  let table (w : Str) := orders (tup [common w,offset (common w),tape w])
  have hTable : PolyTimeComputable table := by
    apply hOrders.comp
    apply tuple_polytime [common,offset ∘ common,tape]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact hCommon
    · exact hOffset.comp hCommon
    · exact hTape
  let secret (w : Str) := order (tup [rd 1 w,table w])
  have hSecret : PolyTimeComputable secret := hOrder.comp ((hRd 1).tup2 hTable)
  let header (w : Str) := tup [context 2 w,context 3 w,rd 1 w,context 5 w]
  have hHead : PolyTimeComputable header := by
    apply tuple_polytime [context 2,context 3,rd 1,context 5]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl
    all_goals first | exact hContext _ | exact hRd _
  let rows (w : Str) := magic 0 w ++ rd 2 w
  have hRows : PolyTimeComputable rows := (hMagic 0).append (hRd 2)
  let fallback (w : Str) := magic 1 w ++ magic 1 w
  have hFallback : PolyTimeComputable fallback := (hMagic 1).append (hMagic 1)
  let step (w : Str) := tup [header w,rows w,fallback w,context 1 w,context 4 w,secret w]
  have hStep : PolyTimeComputable step := by
    apply tuple_polytime [header,rows,fallback,context 1,context 4,secret]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hHead | exact hRows | exact hFallback | exact hContext _ | exact hSecret
  let finish (w : Str) := tup [header w,rows w,fallback w,rd 0 w,cell 3 w]
  have hFinish : PolyTimeComputable finish := by
    apply tuple_polytime [header,rows,fallback,rd 0,cell 3]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hHead | exact hRows | exact hFallback | exact hRd _ | exact hCell _
  let fs := [view,cell 1,context 2,rows,step,finish,context 6]
  let pack (w : Str) := true :: tup (fs.map fun fn => fn w)
  have hPack : PolyTimeComputable pack := by
    apply (StringTransducers.prepend_polytime [true]).comp
    apply tuple_polytime fs
    intro fn hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first | exact hContext _ | exact hCell _ | exact hRows | exact hStep | exact hFinish
  obtain ⟨bind,hBind,hbind⟩ := nativeVerifierStateBind_polytime hPack
  let rootRows (w : Str) := roots (tup [part 0 w,part 1 w,part 2 w])
  have hRootRows : PolyTimeComputable rootRows := by
    apply hRoots.comp
    apply tuple_polytime [part 0,part 1,part 2]
    intro fn hf
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl | rfl | rfl <;> exact hPart _
  have hIdentity : PolyTimeComputable (id : Str → Str) := by
    have hid : StringTransducers.rewriteBits [] [] (fun b => [b]) = (id : Str → Str) := by
      funext w
      simp [StringTransducers.rewriteBits,List.flatMap_singleton']
    exact hid ▸ StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => bind (tup [w,rootRows w]),hBind.comp (hIdentity.tup2 hRootRows),?_⟩
  intro V lam C t tr i operand live hLive retained perm roster block width leaves start first active hGate x v c base
    privateOrders hOff hOrderFit hRoot
  let a : Fin 4 → Str := ![c,unary i.val,retained,tup live]
  let w := tup (List.ofFn a)
  have hA (j : Fin 4) : part j w = a j := hP j a
  have hRoot' : rootRows w = encOpt (active.map fun p => tup [p.1,p.2]) := by
    change roots (tup [part 0 w,part 1 w,part 2 w]) = _
    rw [hA,hA,hA]
    exact hRoot
  change bind (tup [w,rootRows w]) = _
  rw [hRoot',hbind]
  cases active with
  | none => rfl
  | some p =>
    let q := tup [p.1,p.2]
    let u := tup [w,q]
    let ca : Fin 7 → Str := ![v,unary block,unary width,unary leaves,perm,tup roster,unary start]
    have hCell' (j : Fin 4) : cell j u = a j := (congrArg (part j) (hT 0 ![w,q])).trans (hA j)
    have hContext' (j : Fin 7) : context j u = ca j := (congrArg (ctx j) (hCell' 0)).trans (hC j ca)
    let log := tup (tr.flatMap fun r => [r.1.take (V.msgBound x),r.2.take (V.msgBound x)])
    have hCommon' : common u = x := (congrArg (viewField 0) (hContext' 0)).trans (hV 0 ![x,t,log])
    have hTape' : tape u = t := (congrArg (viewField 1) (hContext' 0)).trans (hV 1 ![x,t,log])
    let selected := tup (List.ofFn fun r => live[(operand r).val]'(hLive r))
    let addresses := wireList (List.ofFn operand)
    let ra : Fin 4 → Str := ![addresses,unary base,selected,retained]
    have hInputs' : inputs u = tup (List.ofFn ra) := by
      change data (tup [common u,cell 1 u,cell 3 u,cell 2 u]) = _
      rw [hCommon',hCell',hCell',hCell']
      exact hd lam C i operand live retained hLive hGate
    have hRd' (j : Fin 4) : rd j u = ra j := (congrArg (part j) hInputs').trans (hP j ra)
    have hSecret' : secret u = tup (List.ofFn fun g => [targetCCZSecretOrder base privateOrders g]) := by
      change order (tup [rd 1 u,orders (tup [common u,offset (common u),tape u])]) = _
      rw [hCommon',hOff,hTape',ho,show rd 1 u = unary base from hRd' 1]
      exact hb base privateOrders hOrderFit
    have hRow' : rows u = p.1 ++ selected := by
      change pair 0 (pair 1 u) ++ rd 2 u = _
      rw [show pair 1 u = q from hT 1 ![w,q],show pair 0 q = p.1 from hT 0 ![p.1,p.2],
        show rd 2 u = selected from hRd' 2]
    have hFallback' : fallback u = p.2 ++ p.2 := by
      change pair 1 (pair 1 u) ++ pair 1 (pair 1 u) = _
      rw [show pair 1 u = q from hT 1 ![w,q],show pair 1 q = p.2 from hT 1 ![p.1,p.2]]
    have hHeader' : header u = tup [unary width,unary leaves,unary base,tup roster] := by
      change tup [context 2 u,context 3 u,rd 1 u,context 5 u] = _
      rw [hContext',hContext',hContext',hRd']
      rfl
    change true :: tup [view u,cell 1 u,context 2 u,rows u,
      tup [header u,rows u,fallback u,context 1 u,context 4 u,secret u],
      tup [header u,rows u,fallback u,rd 0 u,cell 3 u],context 6 u] = _
    simp only [view,hContext',hCell',hRow',hHeader',hFallback',hSecret',hRd']
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZSurvivorGeometry


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 6500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TriorthogonalCCZ TrapCode

private def cvqcPrivate13_targetCCZSurvivorAux (member : Fin 3 → Bool) : Fin 3 ↪ TargetCCZAuxPacket :=
  ⟨fun r => TargetCCZAuxPacket.fromUseAddress (CCZNodeAuxPacket.useOutput member 0 r),fun _ _ h =>
    (targetCCZSurvivorAddress member).injective (congrArg Sum.inr h)⟩

/-- Each of the successful CCZ's three survivors is the same original
prepared endpoint as the one named by the final native pad update. -/
def targetCCZSurvivorRoster {v depth : ℕ} {before after : List PreparationTreeKind} (member : Fin 3 → Bool) :
    Fin 3 × Fin (3*7^v) ↪ PreparedRosterAddress v depth (cczGlobalJobs depth before after) :=
  ((cvqcPrivate13_targetCCZSurvivorAux member).prodMap (Function.Embedding.refl _)).trans
    ⟨fun x => targetCCZFreshPreparedAddress v depth before after x.1 x.2,targetCCZFreshPreparedAddress_injective v depth before after⟩

theorem targetCCZSurvivorRoster_earlier {v depth : ℕ} {before after : List PreparationTreeKind} (member : Fin 3 → Bool)
    (p : Fin 3 × Fin (3*7^v)) :
    before.length ≤ (targetCCZSurvivorRoster (depth := depth) (before := before) (after := after) member p).1.val ∧
      (targetCCZSurvivorRoster (depth := depth) (before := before) (after := after) member p).1.val < before.length+cczEvaluationJobs.length := by
  let job := (cvqcPrivate13_targetCCZSurvivorAux member p.1).jobOffset
  have hJob : job < cczEvaluationJobs.length :=
    (List.getElem?_eq_some_iff.mp (cvqcPrivate13_targetCCZSurvivorAux member p.1).rosterKind).choose
  change before.length ≤ before.length+job ∧ before.length+job < before.length+cczEvaluationJobs.length
  omega

/-- The next chart moves exactly the three named logical slots to their
selected original CCZ output packets and keeps every other coordinate. -/
theorem targetCCZSurvivorLiveChart {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (L : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (R : TargetCCZAuxiliaryBank v before.length depth P.roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (hFresh : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j))
    (member : Fin 3 → Bool) (cut : ℕ) (hCut : before.length+cczEvaluationJobs.length ≤ cut) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let place := targetCCZSurvivorPlacement G member
    ∃ next : LivePreparedRoster v depth logical cut (cczGlobalJobs depth before after),
      (∀ r j, global (next.place (operands r,j)) = place (r,j)) ∧
      (∀ u ∉ Set.range operands, ∀ j, next.place (u,j) = L.place (u,j)) ∧
      ∀ old (keys : RegisterKeys v 3),
        targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (keys r)) (L.rows global old) =
        next.rows global (LivePreparedRoster.replaceKeys operands old keys) := by
  intro global place
  let fresh := targetCCZSurvivorRoster (v := v) (depth := depth) (before := before) (after := after) member
  have hTime : before.length ≤ cut := (Nat.le_add_right ..).trans hCut
  have hWithin (q : Fin 3 × Fin (3*7^v)) : before.length ≤ (fresh q).1.val ∧ (fresh q).1.val < cut :=
    let h := targetCCZSurvivorRoster_earlier (depth := depth) (before := before) (after := after) member q
    ⟨h.1,h.2.trans_le hCut⟩
  have hAt (r : Fin 3) (j : Fin (3*7^v)) : place (r,j) = global (fresh (r,j)) := by
    change G.place (.inr (cvqcPrivate13_targetCCZSurvivorAux member r),j) = _
    rw [hFresh]
    rfl
  refine ⟨L.replace operands fresh hTime hWithin,?_,?_,?_⟩
  · intro r j
    exact (congrArg global (L.replace_written operands fresh hTime hWithin r j)).trans (hAt r j).symm
  · intro u hu j
    exact L.replace_kept operands fresh hTime hWithin u j (fun r he => hu ⟨r,he⟩)
  intro old keys
  have hRecords : (fun r => targetLivePacket (fun j => place (r,j)) (keys r)) =
      fun r => targetLivePacket (fun j => global (fresh (r,j))) (keys r) := by
    funext r
    exact congrArg (fun f => targetLivePacket f (keys r)) (funext (hAt r))
  rw [hRecords]
  exact L.rows_replace_ccz global operands fresh hTime hWithin old keys

/-- Move the three updated native CCZ records into the chronological
live chart, with the actual final typed Pauli key on each survivor. -/
theorem targetCCZSurvivorLiveUpdate {v depth logical ambient : ℕ} {before after : List PreparationTreeKind}
    (P : CCZGlobalPreparationLayout v depth ambient before after)
    (L : LivePreparedRoster v depth logical before.length (cczGlobalJobs depth before after))
    (operands : Fin 3 ↪ Fin logical) (R : TargetCCZAuxiliaryBank v before.length depth P.roster)
    (incoming : Fin 6 → Str) (G : TargetCCZInjectionGeometry R incoming ambient)
    (hFresh : ∀ p j, G.place (.inr p,j) = P.targetUseFreshPlacement (p,j))
    (state : NativeCCZKeyState v) (fallback : Fin 6 → NativeRosterKeyOrigin v P.roster)
    (old : Fin logical → Pad (Positions v)) (cut : ℕ) (hCut : before.length+cczEvaluationJobs.length ≤ cut) :
    let global := preparationRosterWirePlacement v depth P.bits P.base ambient P.sourceRounds P.π
      (cczGlobalJobs depth before after) P.tapes P.keys P.tapes_length P.dataFits P.keysFit
    let member := state.verifierState.member 0 0
    let place := targetCCZSurvivorPlacement G member
    let origin (r : Fin 3) := targetCCZUseKeyOrigin R fallback member (targetCCZSurvivorChoice r)
    let keys := state.live place origin
    ∃ next : LivePreparedRoster v depth logical cut (cczGlobalJobs depth before after),
      targetCCZLiveUpdate operands (fun r => targetLivePacket (fun j => place (r,j)) (keys r)) (L.rows global old) =
        next.rows global (LivePreparedRoster.replaceKeys operands old keys) := by
  intro global member place origin keys
  obtain ⟨next,_,_,hRows⟩ := targetCCZSurvivorLiveChart P L operands R incoming G hFresh member cut hCut
  exact ⟨next,hRows old keys⟩

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetInitialGeometry


set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode Distillation

private theorem cvqcPrivate14_targetZeroRows (v : ℕ) : PreparationTreeKind.zero.resourceRows v = 3*7^v := by
  simp [PreparationTreeKind.resourceRows,PreparationTreeKind.logicalWires]

/-- The initialized logical work wires each use the first selected leaf
of their original zero job in public order. -/
def targetInitialPreparedAddress (v depth lam : ℕ) (C : TargetCircuit)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (j : Fin (3*7^v)) :
    PreparedRosterAddress v depth (protocolPreparationJobs lam C) := by
  let jobs := protocolPreparationJobs lam C
  have h := List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)
  let ordinal : Fin jobs.length := ⟨q.val,h.choose⟩
  have hk : jobs[ordinal] = .zero := h.choose_spec
  refine ⟨ordinal,⟨0,?_⟩,Fin.cast ((cvqcPrivate14_targetZeroRows v).symm.trans (congrArg (fun k => k.resourceRows v) hk.symm)) j⟩
  rw [hk]
  exact pow_pos (by decide : 0 < PreparationTreeKind.zero.arity) _

theorem targetInitialPreparedAddress_job (v depth lam : ℕ) (C : TargetCircuit)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (j : Fin (3*7^v)) :
    (targetInitialPreparedAddress v depth lam C q j).1.val = q.val := rfl

/-- The starting live geometry contains exactly the initialized zero
packets, all before the first compiled instruction's roster interval. -/
def targetInitialLiveGeometry (v depth lam : ℕ) (C : TargetCircuit) :
    LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C)) (targetInstructionRosterBase lam C 0)
      (protocolPreparationJobs lam C) := by
  refine ⟨⟨fun p => targetInitialPreparedAddress v depth lam C p.1 p.2,?_⟩,?_⟩
  · rintro ⟨a,j⟩ ⟨b,k⟩ he
    have hab : a = b := Fin.ext (congrArg (fun p : PreparedRosterAddress v depth (protocolPreparationJobs lam C) => p.1.val) he)
    subst b
    exact Prod.ext rfl (Fin.ext (congrArg (fun p : PreparedRosterAddress v depth (protocolPreparationJobs lam C) => p.2.2.val) he))
  · intro i j
    change i.val < targetInstructionRosterBase lam C 0
    simpa only [targetInstructionRosterBase,List.take_zero,List.flatMap_nil,List.length_nil,Nat.add_zero] using i.isLt

/-- The independently checked global accepted chart selects exactly the
physical packet emitted by the original zero row compiler. -/
theorem targetInitialPreparedAddress_wire (v depth bits base ambient sourceRounds lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Fin (3*7^v))) (tapes keys : List Str)
    (hLen : (protocolPreparationJobs lam C).length = tapes.length)
    (hData : base+mbqcPlanVertices (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes) ≤ ambient)
    (hKeys : ((mbqcVerifierCopies 0 0 sourceRounds (preparationRosterPlans v depth bits π (protocolPreparationJobs lam C) tapes)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys.length)
    (q : Fin (ambientWidth C.n (targetTicketBits lam C))) (j : Fin (3*7^v)) :
    let jobs := protocolPreparationJobs lam C
    let addr := targetInitialPreparedAddress v depth lam C q j
    let L := preparationRosterLeafPlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr.1
    let hk : jobs[addr.1] = .zero := (List.getElem?_eq_some_iff.mp (targetInitialRosterJob lam C q)).choose_spec
    let zero : PreparationLeafPlacement .zero v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes) := hk ▸ L
    ∀ (hLeaf : 0 < zero.selected.length),
      preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr =
        preparationLeafPacket zero ⟨0,hLeaf⟩ ⟨0,by decide⟩ j := by
  intro jobs addr L hk zero hLeaf
  let row := Fin.cast ((cvqcPrivate14_targetZeroRows v).symm.trans (congrArg (fun k => k.resourceRows v) hk.symm)) j
  have hWire : preparationRosterWirePlacement v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr =
      L.wire ⟨0,by
        rw [show L.selected.length = jobs[addr.1].realCopies depth from
          preparationRosterLeafPlacement_count v depth bits base ambient sourceRounds π jobs tapes keys hLen hData hKeys addr.1]
        rw [hk]
        exact pow_pos (by decide : 0 < PreparationTreeKind.zero.arity) _⟩ row := by
    rfl
  rw [hWire]
  have eq (k : PreparationTreeKind) (h : k = .zero)
      (A : PreparationLeafPlacement k v base ambient sourceRounds (preparationRosterPlans v depth bits π jobs tapes))
      (ha : 0 < A.selected.length) (hb : 0 < (h ▸ A : PreparationLeafPlacement .zero v base ambient sourceRounds
        (preparationRosterPlans v depth bits π jobs tapes)).selected.length) :
      A.wire ⟨0,ha⟩ (Fin.cast ((cvqcPrivate14_targetZeroRows v).symm.trans (congrArg (fun k => k.resourceRows v) h.symm)) j) =
      preparationLeafPacket (h ▸ A : PreparationLeafPlacement .zero v base ambient sourceRounds
        (preparationRosterPlans v depth bits π jobs tapes)) ⟨0,hb⟩ ⟨0,by decide⟩ j := by
    cases h
    change A.wire ⟨0,ha⟩ (Fin.cast _ j) = A.wire ⟨0,hb⟩ (finProdFinEquiv (⟨0,by decide⟩,j))
    apply congrArg (A.wire ⟨0,ha⟩)
    apply Fin.ext
    change j.val = j.val+(3*7^v)*0
    simp
  exact eq _ hk L _ hLeaf

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetChartTransport


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval TrapCode

/-- Relabel the same original addressed preparation jobs when exposing
one tree's block inside the whole chronological roster. -/
def transportPreparedRosterAddress {v depth : ℕ} {jobs actual : List PreparationTreeKind} (h : jobs = actual) :
    PreparedRosterAddress v depth jobs ≃ PreparedRosterAddress v depth actual :=
  Equiv.cast (congrArg (PreparedRosterAddress v depth) h)

@[simp] theorem transportPreparedRosterAddress_job {v depth : ℕ} {jobs actual : List PreparationTreeKind} (h : jobs = actual)
    (a : PreparedRosterAddress v depth jobs) :
    (transportPreparedRosterAddress h a).1.val = a.1.val := by
  cases h
  rfl

@[simp] theorem transportPreparedRosterAddress_coordinates {v depth : ℕ} {jobs actual : List PreparationTreeKind} (h : jobs = actual)
    (a : PreparedRosterAddress v depth jobs) :
    (transportPreparedRosterAddress h a).2.1.val = a.2.1.val ∧
      (transportPreparedRosterAddress h a).2.2.val = a.2.2.val := by
  cases h
  exact ⟨rfl,rfl⟩

namespace LivePreparedRoster

/-- The same live chart may use an equal spelling of the original
roster and the same chronological job boundary. -/
def transport {v depth logical before after : ℕ} {jobs actual : List PreparationTreeKind}
    (h : jobs = actual) (hCut : before = after) (live : LivePreparedRoster v depth logical before jobs) :
    LivePreparedRoster v depth logical after actual :=
  ⟨live.place.trans (transportPreparedRosterAddress h).toEmbedding,fun i j => by
    have hBefore := live.earlier i j
    simpa only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply,transportPreparedRosterAddress_job,← hCut]⟩

theorem transport_rows {v depth logical before after ambient : ℕ} {jobs actual : List PreparationTreeKind}
    (h : jobs = actual) (hCut : before = after) (live : LivePreparedRoster v depth logical before jobs)
    (first : PreparedRosterAddress v depth jobs ↪ Fin ambient) (second : PreparedRosterAddress v depth actual ↪ Fin ambient)
    (hWire : ∀ a, first a = second (transportPreparedRosterAddress h a))
    (key : Fin logical → Pad (Positions v)) :
    (live.transport h hCut).rows second key = live.rows first key := by
  apply congrArg List.ofFn
  funext q
  apply congrArg (fun f => targetLivePacket f (key q))
  funext j
  exact (hWire (live.place (q,j))).symm

end LivePreparedRoster

/-- The physical coordinate is stable across equal accepted rosters even
when the root's layout indexes its own block explicitly. -/
theorem preparationRosterWire_transport (v depth ambient : ℕ) {jobs actual : List PreparationTreeKind}
    (hJobs : jobs = actual)
    (bits₁ base₁ rounds₁ bits₂ base₂ rounds₂ : ℕ) (π₁ π₂ : Equiv.Perm (Fin (3*7^v)))
    (tapes₁ keys₁ tapes₂ keys₂ : List Str)
    (hLen₁ : jobs.length = tapes₁.length) (hLen₂ : actual.length = tapes₂.length)
    (hData₁ : base₁+mbqcPlanVertices (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁) ≤ ambient)
    (hData₂ : base₂+mbqcPlanVertices (preparationRosterPlans v depth bits₂ π₂ actual tapes₂) ≤ ambient)
    (hKeys₁ : ((mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₁.length)
    (hKeys₂ : ((mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ actual tapes₂)).map
      MBQCVerifierCopy.terminalRounds).sum ≤ keys₂.length) :
    let roster₁ := preparationSelectedRosterBank v base₁ jobs (preparationRosterRevealRows v depth bits₁ π₁ jobs tapes₁)
      (mbqcVerifierCopies 0 0 rounds₁ (preparationRosterPlans v depth bits₁ π₁ jobs tapes₁)) keys₁
    let roster₂ := preparationSelectedRosterBank v base₂ actual (preparationRosterRevealRows v depth bits₂ π₂ actual tapes₂)
      (mbqcVerifierCopies 0 0 rounds₂ (preparationRosterPlans v depth bits₂ π₂ actual tapes₂)) keys₂
    roster₁ = roster₂ →
    ∀ a, preparationRosterWirePlacement v depth bits₁ base₁ ambient rounds₁ π₁ jobs tapes₁ keys₁ hLen₁ hData₁ hKeys₁ a =
      preparationRosterWirePlacement v depth bits₂ base₂ ambient rounds₂ π₂ actual tapes₂ keys₂ hLen₂ hData₂ hKeys₂
        (transportPreparedRosterAddress hJobs a) := by
  subst actual
  intro roster₁ roster₂ hRoster a
  apply DFunLike.congr_fun (preparationRosterWirePlacement_eq_of_roster v depth ambient jobs
      bits₁ base₁ rounds₁ bits₂ base₂ rounds₂ π₁ π₂ tapes₁ keys₁ tapes₂ keys₂
      hLen₁ hLen₂ hData₁ hData₂ hKeys₁ hKeys₂ hRoster) a

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTypedReplay


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace QSampVerif

open QAlgorithms.Complexity HonestSourceEval RealCompilerLayout TrapCode

/-- The actual result at each completed logical gate is either a
rejection or the exact chronological physical chart with its live pads. -/
theorem targetLiveCompiledTrajectory {v depth ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (context : Str)
    (global : PreparedRosterAddress v depth (protocolPreparationJobs lam C) ↪ Fin ambient)
    (seed : Str) {advance : Bool → Str → Str → Option Str} (completed : ℕ)
    (hCount : completed ≤ (compiledTargetWord lam C).length)
    (hSeed : ∃ (L : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
      (targetInstructionRosterBase lam C 0) (protocolPreparationJobs lam C))
      (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), seed = tup (L.rows global keys))
    (hNext : ∀ (i : Fin (compiledTargetWord lam C).length), i.val < completed →
      ∀ (L : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C i.val) (protocolPreparationJobs lam C))
        (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)) (state : Str),
        advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [context,unary i.val])
          (tup (L.rows global keys)) = some state →
        ∃ (L' : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
          (targetInstructionRosterBase lam C (i.val+1)) (protocolPreparationJobs lam C))
          (keys' : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), state = tup (L'.rows global keys')) :
    let instructions := targetLiveCompiledInstructions lam C completed context
    let result (i : ℕ) := (instructions.take i).foldl (targetLiveAdvance advance) (some seed)
    (∀ i ≤ completed, ∀ state ∈ result i,
      ∃ (L : LivePreparedRoster v depth (ambientWidth C.n (targetTicketBits lam C))
        (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
        (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Pad (Positions v)), state = tup (L.rows global keys)) ∧
    (∀ pre : List (Bool × Str), pre <+: instructions →
      (encOpt (pre.foldl (targetLiveAdvance advance) (some seed))).length ≤
        targetLiveTableCapacity (ambientWidth C.n (targetTicketBits lam C)) (3*7^v) ambient) ∧
    ((result completed).isSome = true → ∀ i ≤ completed, (result i).isSome = true) := by
  intro instructions result
  let logical := ambientWidth C.n (targetTicketBits lam C)
  let capacity := targetLiveTableCapacity logical (3*7^v) ambient
  have hInstructions : instructions.length = completed := by simp [instructions,targetLiveCompiledInstructions]
  have hBranch (i : ℕ) (hi : i < completed) :
      result (i+1) = (result i).bind (advance (PhysicalEmitter.gateTag ((compiledTargetWord lam C)[i]'(hi.trans_le hCount)))
        (tup [context,unary i])) := by
    let q : Fin (compiledTargetWord lam C).length := ⟨i,hi.trans_le hCount⟩
    have hi' : i < instructions.length := by rwa [hInstructions]
    have hAt : instructions[i] = (PhysicalEmitter.gateTag (compiledTargetWord lam C)[q],tup [context,unary q.val]) :=
      (List.getElem_eq_iff hi').mpr (targetLiveCompiledInstructions_at lam C completed context q hi)
    unfold result
    rw [List.take_succ_eq_append_getElem hi',List.foldl_append,hAt,List.foldl_cons,List.foldl_nil]
    rfl
  have hInvariant (i : ℕ) (hi : i ≤ completed) (state : Str) (hs : state ∈ result i) :
      ∃ (L : LivePreparedRoster v depth logical (targetInstructionRosterBase lam C i) (protocolPreparationJobs lam C))
        (keys : Fin logical → Pad (Positions v)), state = tup (L.rows global keys) := by
    induction i generalizing state with
    | zero =>
      have hEq : seed = state := Option.mem_some_iff.mp (show state ∈ some seed from hs)
      subst state
      exact hSeed
    | succ i ih =>
      have hi' : i < completed := Nat.lt_of_succ_le hi
      let g : Fin (compiledTargetWord lam C).length := ⟨i,hi'.trans_le hCount⟩
      rw [hBranch i hi'] at hs
      obtain ⟨prior,hPrior,hResult⟩ := Option.mem_bind_iff.mp hs
      obtain ⟨L,keys,hKeys⟩ := ih hi'.le prior hPrior
      exact hNext g hi' L keys state (hKeys ▸ hResult)
  refine ⟨hInvariant,?_,?_⟩
  · intro pre hp
    have hPre : instructions.take pre.length = pre := by
      obtain ⟨rest,hEq⟩ := hp
      rw [← hEq,List.take_append_of_le_length le_rfl,List.take_length]
    have hLength : pre.length ≤ completed := hp.length_le.trans_eq hInstructions
    rw [← hPre]
    change (encOpt (result pre.length)).length ≤ capacity
    cases hResult : result pre.length with
    | none => exact Nat.le_add_right 1 _
    | some state =>
      obtain ⟨L,keys,hState⟩ := hInvariant pre.length hLength state (by rw [hResult]; simp)
      rw [hState]
      exact L.rows_capacity global keys
  · intro hFull i hi
    have hList : instructions.take completed = instructions := List.take_of_length_le (by rw [hInstructions])
    rw [show result completed = instructions.foldl (targetLiveAdvance advance) (some seed) by unfold result; rw [hList]] at hFull
    let rest := instructions.drop i
    have hSplit : instructions = instructions.take i ++ rest := (List.take_append_drop i instructions).symm
    rw [hSplit,List.foldl_append] at hFull
    change (rest.foldl (targetLiveAdvance advance) (result i)).isSome = true at hFull
    cases h : result i with
    | some s => rfl
    | none =>
      have hNone (rs : List (Bool × Str)) : rs.foldl (targetLiveAdvance advance) none = none := by
        induction rs with
        | nil => rfl
        | cons r rs ih => exact ih
      rw [h,hNone] at hFull
      cases hFull

/-- Replaying earlier completed gates in a shorter view gives the same
live state once the current gate callbacks agree on their original
clipped reply windows. -/
theorem targetLiveCompiledTrajectory_samePrefix (lam : ℕ) (C : TargetCircuit) (context earlier : Str)
    {advance : Bool → Str → Str → Option Str} (seed : Str) (full take : ℕ)
    (hFull : full ≤ (compiledTargetWord lam C).length) (hTake : take ≤ full) :
    let history := targetLiveCompiledInstructions lam C full context
    let earlierRecords := targetLiveCompiledInstructions lam C take earlier
    let state (j : ℕ) := (history.take j).foldl (targetLiveAdvance advance) (some seed)
    (∀ (i : Fin (compiledTargetWord lam C).length), i.val < take → ∀ s ∈ state i.val,
      advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [context,unary i.val]) s =
        advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [earlier,unary i.val]) s) →
    earlierRecords.foldl (targetLiveAdvance advance) (some seed) = state take := by
  intro history firstHistory state hStep
  have hFirst : firstHistory.length = take := by simp [firstHistory,targetLiveCompiledInstructions]
  have hHistory : history.length = full := by simp [history,targetLiveCompiledInstructions]
  have hAt (j : ℕ) (hi : j ≤ take) :
      (firstHistory.take j).foldl (targetLiveAdvance advance) (some seed) = state j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hj : j < take := Nat.lt_of_succ_le hi
      let i : Fin (compiledTargetWord lam C).length := ⟨j,(hj.trans_le hTake).trans_le hFull⟩
      have hEarly : j < firstHistory.length := by rwa [hFirst]
      have hLate : j < history.length := by rw [hHistory]; exact hj.trans_le hTake
      let tag := PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]
      have hFirstRecord : firstHistory[j] = (tag,tup [earlier,unary j]) := (List.getElem_eq_iff hEarly).mpr
        (targetLiveCompiledInstructions_at lam C take earlier i hj)
      have hLastRecord : history[j] = (tag,tup [context,unary j]) := (List.getElem_eq_iff hLate).mpr
        (targetLiveCompiledInstructions_at lam C full context i (hj.trans_le hTake))
      change (firstHistory.take (j+1)).foldl (targetLiveAdvance advance) (some seed) =
        (history.take (j+1)).foldl (targetLiveAdvance advance) (some seed)
      rw [List.take_succ_eq_append_getElem hEarly,List.take_succ_eq_append_getElem hLate,
        List.foldl_append,List.foldl_append,hFirstRecord,hLastRecord,ih hj.le]
      change (state j).bind (advance tag (tup [earlier,unary j])) =
        (state j).bind (advance tag (tup [context,unary j]))
      cases h : state j with
      | none => rfl
      | some s =>
        have hMem : s ∈ state i.val := by change s ∈ state j; rw [h]; simp
        exact (hStep i hj s hMem).symm
  have hComplete := hAt take le_rfl
  rw [List.take_of_length_le hFirst.le] at hComplete
  exact hComplete

/-- A literal successor in the accepted compiled replay is precisely the
corresponding compiled gate callback on its preceding live record. -/
theorem targetLiveCompiledTrajectory_step_at (lam : ℕ) (C : TargetCircuit) (ctx seed : Str)
    {advance : Bool → Str → Str → Option Str} (n : ℕ) (i : Fin (compiledTargetWord lam C).length) (hi : i.val < n)
    (state next : Str) :
    let instructions := targetLiveCompiledInstructions lam C n ctx
    let current (j : ℕ) := (instructions.take j).foldl (targetLiveAdvance advance) (some seed)
    current i.val = some state → current (i.val+1) = some next →
    advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) state = some next := by
  intro instructions current hState hNext
  have hFit : i.val < instructions.length := by
    simpa only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range] using hi
  have hAt : instructions[i.val] = (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i],tup [ctx,unary i.val]) :=
    (List.getElem_eq_iff hFit).mpr (targetLiveCompiledInstructions_at lam C n ctx i hi)
  change (instructions.take (i.val+1)).foldl (targetLiveAdvance advance) (some seed) = some next at hNext
  rw [List.take_succ_eq_append_getElem hFit,List.foldl_append,hAt] at hNext
  change targetLiveAdvance advance (current i.val) _ = some next at hNext
  rw [hState] at hNext
  exact hNext

/-- An honest callback that returns the updated live rows advances the
actual bounded replay by one compiled instruction. -/
theorem targetLiveCompiledTrajectory_step_accepts (lam : ℕ) (C : TargetCircuit) (ctx seed : Str)
    {advance : Bool → Str → Str → Option Str} (n : ℕ) (i : Fin (compiledTargetWord lam C).length) (hi : i.val < n)
    (before after : Str) :
    let instructions := targetLiveCompiledInstructions lam C n ctx
    let current (j : ℕ) := (instructions.take j).foldl (targetLiveAdvance advance) (some seed)
    current i.val = some before →
    advance (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i]) (tup [ctx,unary i.val]) before = some after →
    current (i.val+1) = some after := by
  intro instructions current hBefore hAdvance
  have hFit : i.val < instructions.length := by
    simpa only [instructions,targetLiveCompiledInstructions,List.length_map,List.length_range] using hi
  have hAt : instructions[i.val] = (PhysicalEmitter.gateTag (compiledTargetWord lam C)[i],tup [ctx,unary i.val]) :=
    (List.getElem_eq_iff hFit).mpr (targetLiveCompiledInstructions_at lam C n ctx i hi)
  change (instructions.take (i.val+1)).foldl (targetLiveAdvance advance) (some seed) = some after
  rw [List.take_succ_eq_append_getElem hFit,List.foldl_append,hAt]
  change targetLiveAdvance advance (current i.val) _ = some after
  rw [hBefore]
  exact hAdvance

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGoodTerminalChart


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 10000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode TriorthogonalCCZ RealCompilerLayout NativeEvalProgram
open scoped Matrix Classical
attribute [local irreducible] targetTicketBits targetWorkNumbering

private abbrev cvqcPrivate17_FullWidth (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

private theorem cvqcPrivate17_targetOutputPacketPlace_off {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (i : OutsideSelection (targetOutputSelection lam C h)) (j : Fin (3*7^v)) :
    place (i.val,j) ∉ Set.range (targetOutputPacketPlace lam C h place) := by
  rintro ⟨⟨q,b⟩,hq⟩
  exact i.property ⟨q,congrArg Prod.fst (place.injective hq)⟩

private abbrev cvqcPrivate17_TerminalReference {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) :=
  (OutsideSelection (targetOutputSelection lam C h) → Report v) × AmbientPacketReference place

private noncomputable def cvqcPrivate17_terminalReferenceAt {v ambient : ℕ} (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    cvqcPrivate17_TerminalReference lam C h place :=
  (fun j => (ambientPacketBasis place x).1 j.val,(ambientPacketBasis place x).2)

private theorem cvqcPrivate17_terminalReferenceAt_eq_iff {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) (x y : Qubits ambient) :
    cvqcPrivate17_terminalReferenceAt lam C h place x = cvqcPrivate17_terminalReferenceAt lam C h place y ↔
      (ambientPacketBasis (targetOutputPacketPlace lam C h place) x).2 =
        (ambientPacketBasis (targetOutputPacketPlace lam C h place) y).2 := by
  let out := targetOutputPacketPlace lam C h place
  have hRead (j : Fin ambient) (hOff : j ∉ Set.range out)
      (hy : (ambientPacketBasis out x).2 = (ambientPacketBasis out y).2) : x j = y j :=
    congrFun hy ⟨j,hOff⟩
  have hBit : Function.Injective packetBit := by decide
  constructor
  · intro hh
    funext j
    change x j.val = y j.val
    by_cases hj : j.val ∈ Set.range place
    · obtain ⟨⟨i,p⟩,hi⟩ := hj
      have hoff : i ∉ Set.range (targetOutputSelection lam C h) := by
        rintro ⟨q,hq⟩
        apply j.property
        refine ⟨(q,p),?_⟩
        change place (targetOutputSelection lam C h q,p) = j.val
        rw [hq,hi]
      have hA := congrFun (congrFun (congrArg Prod.fst hh) ⟨i,hoff⟩) (finProdFinEquiv.symm p)
      change (ambientPacketBasis place x).1 i (finProdFinEquiv.symm p) =
        (ambientPacketBasis place y).1 i (finProdFinEquiv.symm p) at hA
      rw [ambientPacketBasis_used,ambientPacketBasis_used,Equiv.apply_symm_apply,hi] at hA
      exact hBit hA
    · exact congrFun (congrArg Prod.snd hh) ⟨j.val,hj⟩
  · intro hy
    apply Prod.ext
    · funext i p
      change (ambientPacketBasis place x).1 i.val p = (ambientPacketBasis place y).1 i.val p
      rw [ambientPacketBasis_used,ambientPacketBasis_used]
      exact congrArg packetBit (hRead _ (cvqcPrivate17_targetOutputPacketPlace_off lam C h place i _) hy)
    · funext j
      change x j.val = y j.val
      apply hRead _ ?_ hy
      rintro ⟨⟨q,p⟩,hq⟩
      exact j.property ⟨(targetOutputSelection lam C h q,p),hq⟩

/-- The physical reference for the output-only measurement chart is exactly
the omitted work packets and the original full-chart reference. -/
noncomputable def targetOutputReference {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) :
    AmbientPacketReference (targetOutputPacketPlace lam C h place) ≃ cvqcPrivate17_TerminalReference lam C h place := by
  let out := targetOutputPacketPlace lam C h place
  let chart := ambientPacketBasis out
  let f (r : AmbientPacketReference out) := cvqcPrivate17_terminalReferenceAt lam C h place (chart.symm (fun _ _ => 0,r))
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro r s hs
    have hEq := (cvqcPrivate17_terminalReferenceAt_eq_iff lam C h place _ _).1 hs
    change (chart (chart.symm (fun _ _ => 0,r))).2 = (chart (chart.symm (fun _ _ => 0,s))).2 at hEq
    simpa only [Equiv.apply_symm_apply] using hEq
  · intro r
    let a := (selectedRegister (targetOutputSelection lam C h) (Report v)).symm (fun _ _ => 0,r.1)
    let x := (ambientPacketBasis place).symm (a,r.2)
    have hFull : cvqcPrivate17_terminalReferenceAt lam C h place x = r := by
      apply Prod.ext
      · funext j
        change (ambientPacketBasis place x).1 j.val = r.1 j
        simp only [x,Equiv.apply_symm_apply,a,selectedRegister_symm_unused]
      · simp only [cvqcPrivate17_terminalReferenceAt,x,Equiv.apply_symm_apply]
    refine ⟨(chart x).2,?_⟩
    change cvqcPrivate17_terminalReferenceAt lam C h place (chart.symm (fun _ _ => 0,(chart x).2)) = r
    rw [← hFull]
    apply (cvqcPrivate17_terminalReferenceAt_eq_iff lam C h place _ _).2
    change (chart (chart.symm (fun _ _ => 0,(chart x).2))).2 = (chart x).2
    rw [Equiv.apply_symm_apply]

theorem targetOutputReference_at {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) (x : Qubits ambient) :
    targetOutputReference lam C h place ((ambientPacketBasis (targetOutputPacketPlace lam C h place) x).2) =
      (fun j => (ambientPacketBasis place x).1 j.val,(ambientPacketBasis place x).2) := by
  change cvqcPrivate17_terminalReferenceAt lam C h place ((ambientPacketBasis (targetOutputPacketPlace lam C h place)).symm
    (fun _ _ => 0,(ambientPacketBasis (targetOutputPacketPlace lam C h place) x).2)) = cvqcPrivate17_terminalReferenceAt lam C h place x
  exact (cvqcPrivate17_terminalReferenceAt_eq_iff lam C h place _ _).2 (by simp only [Equiv.apply_symm_apply])

/-- The exact original preterminal encoded core, expressed in the
measurement chart. The compiler's auxiliary packets and original
ciphertext reference remain present for the terminal good-branch law. -/
theorem targetGoodTerminalOriginalAmplitude_placed {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (keys : RegisterKeys v (cvqcPrivate17_FullWidth lam C)) (ξ : AmbientPacketReference place → ℂ) :
    let logical := RealInstr.run (compiledTargetWord lam C) (fun _ => false)
    let out := targetOutputPacketPlace lam C h place
    let ref (r : AmbientPacketReference out) := ((targetOutputReference lam C h place r).1 ∘
      (targetWorkNumbering lam C h).symm,(targetOutputReference lam C h place r).2)
    ambientPacketState place (encodeRegister v _ π keys (fun b r => (logical b : ℂ) * ξ r)) =
      ambientPacketState out (encodeRegister v _ π (keys ∘ targetOutputSelection lam C h)
        (fun b r => targetGoodTerminalOriginalAmplitude v lam C h π keys ξ b (ref r))) := by
  intro logical out ref
  funext x
  simp only [ambientPacketState,encodeRegister_select (targetOutputSelection lam C h),
    out,targetOutputPacketPlace_basis,targetGoodTerminalOriginalAmplitude,ref]
  congr 1
  rw [targetOutputReference_at lam C h place x]
  congr 1
  funext j
  simp only [Function.comp_apply,Equiv.symm_apply_apply]

/-- Number the actual reference coordinates by compiler work packets and
the untouched external reference. Neither part is projected by the
terminal measurements. -/
noncomputable def targetOutputReferenceNumbered {v ambient : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient) :
    AmbientPacketReference (targetOutputPacketPlace lam C h place) ≃
      RegisterBasis v (targetGoodWorkWidth lam C h) × AmbientPacketReference place :=
  (targetOutputReference lam C h place).trans
    ((Equiv.arrowCongr (targetWorkNumbering lam C h) (Equiv.refl _)).prodCongr (Equiv.refl _))

/-- A physical terminal path in the original compact core. The same
selected live addresses define the native read operations and their
decoder's key ordinals, and the original pad remains one joint record. -/
noncomputable def targetGoodTerminalOriginalPlacedDensity {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (cvqcPrivate17_FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length) :
    let out := targetOutputPacketPlace lam C h place
    Matrix (AmbientPacketReference out) (AmbientPacketReference out) ℂ :=
  let out := targetOutputPacketPlace lam C h place
  let ref := targetOutputReferenceNumbered lam C h place
  let keys := fun i => padComponents (Positions v) (pad i)
  let selected := keys ∘ targetOutputSelection lam C h
  let φ := fun a r => targetGoodTerminalOriginalAmplitude v lam C h π keys ξ a (ref r)
  let word := literalTerminalPaddedReport (reports := reports) out raw
  let reads := targetTerminalEvalRecords (gates := gates) out (targetTerminalPacketOrder C.outW.length) word
  let input := ambientPacketState out (terminalAttackedRegister π errors selected φ)
  let final := reads.foldl sharedEvalCoreStep input
  if targetTerminalReplyOutput π selected (targetTerminalPacketOrder C.outW.length) word = some (List.ofFn b) then
    ∑ a : RegisterBasis v C.outW.length,
      Matrix.vecMulVec (fun r : AmbientPacketReference out => final ((ambientPacketBasis out).symm (a,r)))
        (star fun r : AmbientPacketReference out => final ((ambientPacketBasis out).symm (a,r)))
  else 0

/-- The operator on the genuine physical path is the original full-key
branch in the public chart for the compiler's unmeasured registers. -/
theorem targetGoodTerminalOriginalPlacedDensity_eq {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (cvqcPrivate17_FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length)
    (hWidth : 3*7^v ≤ reports) :
    let e := targetOutputReferenceNumbered lam C h place
    targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
      lam C h π place errors pad ξ raw b =
    (targetGoodTerminalOriginalDensity v lam C h π errors pad ξ raw b).submatrix e e := by
  intro e
  unfold targetGoodTerminalOriginalPlacedDensity
  dsimp only
  rw [literalTerminalDecodedDensity_eq (gates := gates) _ _ _ _ _ hWidth]
  let keys := fun i => padComponents (Positions v) (pad i)
  let k := keys ∘ targetOutputSelection lam C h
  let φ := targetGoodTerminalOriginalAmplitude v lam C h π keys ξ
  change terminalAttackedDecodedDensity π errors k (fun a r => φ a (e r)) raw b =
    (terminalAttackedDecodedDensity π errors k φ raw b).submatrix e e
  by_cases he : decodeRegisterZ v C.outW.length π k raw = some b
  · ext r s
    simp only [terminalAttackedDecodedDensity,he,if_true,Matrix.vecMulVec_apply,Pi.star_apply,Matrix.submatrix_apply]
    rfl
  · simp only [terminalAttackedDecodedDensity,he,if_false]
    ext r s
    rfl

/-- Any fixed terminal Pauli whose support hits a checked trap has zero
accepted density on the actual original physical readout path. -/
theorem targetGoodTerminalOriginalPlaced_trapZero {v ambient gates reports : ℕ}
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (cvqcPrivate17_FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length)
    (hWidth : 3*7^v ≤ reports) (j : Fin C.outW.length)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (errors j)).map π.symm.toEmbedding ⊆ MeasurementBasis.z.unchecked) :
    targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
      lam C h π place errors pad ξ raw b = 0 := by
  rw [targetGoodTerminalOriginalPlacedDensity_eq _ _ _ _ _ _ _ _ _ _ hWidth]
  have hZero : targetGoodTerminalOriginalDensity v lam C h π errors pad ξ raw b = 0 :=
    terminalAttackedDecodedDensity_trapZero π errors _ _ raw b j hTrap
  rw [hZero]
  ext a c
  rfl

/-- A terminal ciphertext continuation may inspect the complete raw label
and act on every unmeasured physical wire. Basis numbering alone moves it
to the work/reference coordinates used in the compiled good law. -/
theorem targetGoodTerminalOriginalPlaced_refMass {v ambient gates reports : ℕ}
    {B : Type*} [Fintype B]
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (errors : RegisterKeys v C.outW.length) (pad : Fin (cvqcPrivate17_FullWidth lam C) → Report v × Report v)
    (ξ : AmbientPacketReference place → ℂ) (raw : RegisterBasis v C.outW.length) (b : Qubits C.outW.length)
    (hWidth : 3*7^v ≤ reports)
    (K : Matrix B (AmbientPacketReference (targetOutputPacketPlace lam C h place)) ℂ) :
    refMass (targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
      lam C h π place errors pad ξ raw b) K =
    refMass (targetGoodTerminalOriginalDensity v lam C h π errors pad ξ raw b)
      (K.submatrix id (targetOutputReferenceNumbered lam C h place).symm) := by
  rw [targetGoodTerminalOriginalPlacedDensity_eq _ _ _ _ _ _ _ _ _ _ hWidth]
  exact (NativeFixedTranscript.refMass_reindex_columns K _ (targetOutputReferenceNumbered lam C h place).symm).symm

/-- The good contribution of the original physical terminal paths is a
single multiple of the compiled output law, for every ciphertext
continuation chosen by the original report and internal history. -/
theorem targetGoodTerminalOriginalPlaced_good_sum {v ambient gates reports : ℕ} {H B : Type*}
    [Fintype H] [Fintype B]
    (lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup)
    (place : Fin (cvqcPrivate17_FullWidth lam C) × Fin (3*7^v) ↪ Fin ambient)
    (π : H → Equiv.Perm (Positions v)) (errors : H → RegisterKeys v C.outW.length)
    (hLow : ∀ j i, (MeasurementBasis.z.flipSupport (errors j i)).card < 3 ^ v)
    (hWidth : 3*7^v ≤ reports)
    (ξ : H → AmbientPacketReference place → ℂ)
    (K : H → RegisterBasis v C.outW.length → Matrix B (AmbientPacketReference (targetOutputPacketPlace lam C h place)) ℂ) :
    ∃ q : ℝ, ∀ b : Qubits C.outW.length,
      let T := Fin (cvqcPrivate17_FullWidth lam C) → Report v × Report v
      (∑ j : H, ∑ raw, (Fintype.card T : ℝ)⁻¹ * ∑ pad : T,
        refMass (targetGoodTerminalOriginalPlacedDensity (gates := gates) (reports := reports)
          lam C h (π j) place (errors j) pad (ξ j) raw b) (K j raw)) =
      q * compiledTargetLaw lam C (some (List.ofFn b)) := by
  let e := targetOutputReferenceNumbered lam C h place
  obtain ⟨q,hq⟩ := targetGoodTerminal_originalKeys_good_sum v lam C h π errors hLow ξ
    (fun j raw => (K j raw).submatrix id e.symm)
  refine ⟨q,?_⟩
  intro b
  dsimp only
  rw [← hq b]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro raw _
  apply congrArg
  apply Finset.sum_congr rfl
  intro pad _
  exact targetGoodTerminalOriginalPlaced_refMass lam C h (π j) place (errors j) pad (ξ j) raw b hWidth (K j raw)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetPacketPadProducts


set_option autoImplicit false

namespace QSampVerif.TrapCode

open scoped Classical Matrix Kronecker

/-- A bank pad has exactly the individual packet-coordinate entries,
including the zero constraints at every original packet address. -/
theorem packetBankPadMatrix_entry_prod {I : Type*} [Fintype I] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I → Pad (Positions v)) (x y : I → Report v) :
    packetBankPadMatrix π p x y = ∏ i : I,
      if y i = rawZIndex π (p i) (x i) then PauliBinary.sign ((p i).z ⬝ᵥ (x i+(p i).x)) else 0 := by
  unfold packetBankPadMatrix
  rw [Matrix.of_apply]
  by_cases h : y = fun i => rawZIndex π (p i) (x i)
  · rw [if_pos h]
    apply Finset.prod_congr rfl
    intro i _
    rw [if_pos (congrFun h i)]
  · rw [if_neg h]
    have hBad : ∃ i, y i ≠ rawZIndex π (p i) (x i) := by
      by_contra! hAll
      exact h (funext hAll)
    obtain ⟨i,hi⟩ := hBad
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Currying a physical packet bank separates the original pad on each
row of the product without changing its address. -/
theorem packetBankPadMatrix_curry {I J : Type*} [Fintype I] [Fintype J] {v : ℕ}
    (π : Equiv.Perm (Positions v)) (p : I × J → Pad (Positions v)) :
    let E := (Equiv.curry I J (Report v)).symm
    (packetBankPadMatrix π p).submatrix E E =
      Matrix.of (fun x y : I → J → Report v => ∏ i : I, packetBankPadMatrix π (fun j => p (i,j)) (x i) (y i)) := by
  intro E
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.of_apply,packetBankPadMatrix_entry_prod,Fintype.prod_prod_type]
  rfl

/-- On the two original endpoint coordinates the pair pad equals the
corresponding numbered bank pad. -/
theorem packetBankPadMatrix_pair {v : ℕ} (π : Equiv.Perm (Positions v)) (p : Fin 2 → Pad (Positions v)) :
    (packetBankPadMatrix π p).submatrix (fun z : Report v × Report v => ![z.1,z.2])
      (fun z : Report v × Report v => ![z.1,z.2]) = packetPairPadMatrix v π (p 0) (p 1) := by
  ext x y
  simp only [Matrix.submatrix_apply,packetPairPadMatrix,Matrix.of_apply,packetBankPadMatrix_entry_prod,Fin.prod_univ_two,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  by_cases h₀ : y.1 = rawZIndex π (p 0) x.1 <;> by_cases h₁ : y.2 = rawZIndex π (p 1) x.2 <;>
    simp only [Prod.ext_iff,h₀,h₁,if_true,if_false,true_and,false_and,and_false,mul_zero,zero_mul,PauliBinary.sign_add]

end QSampVerif.TrapCode

end


