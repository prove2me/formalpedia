-- Prove2me | Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd
-- name    : CVQC_GraphState_f82d5645bd
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:02:52.343384+00:00
-- url     : https://prove2.me/theorems/b162fc15-ad7e-5ef6-bc52-965a197fd08e
-- title:
--   MBQC Actual Horizontal
-- statement:
--   - **MBQC Actual Horizontal.** Decode the one original transcript reply at its actual position before the rest of the verifier uses the successor key and private trap check.
--   - **MBQC Terminal Pauli Action.** The physical terminal downgrade applies the original X word and the classically recorded Z word to the full jointly prepared state.
--   - **MBQC Live Suffix Replay.** The state of a copy partway across a column keeps the already updated successors for earlier rows, and the post-vertical keys for unmeasured rows.
--   - **MBQC Original Edge Order.** The chronological column order, with each column's vertical matching before its outgoing horizontal measurements.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCActualHorizontal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCActualHorizontal.lean), [Lem_QSampVerif_MBQCTerminalPauliAction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTerminalPauliAction.lean), [Lem_QSampVerif_MBQCLiveSuffixReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCLiveSuffixReplay.lean), [Lem_QSampVerif_NativeMBQCOriginalEdgeOrder](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalEdgeOrder.lean), [Lem_QSampVerif_NativeMBQCCharacterCross](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCCharacterCross.lean), [Lem_QSampVerif_NativeMBQCMeasuredCharacterGauge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCMeasuredCharacterGauge.lean), [Lem_QSampVerif_NativeMBQCOriginalCharacterKeys](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCharacterKeys.lean), [Lem_QSampVerif_MBQCRealPauliRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealPauliRecord.lean), [Lem_QSampVerif_NativeMBQCOriginalSelectedObserverFactor](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedObserverFactor.lean), [Lem_QSampVerif_ProtocolNativeGraphRecordedCrossBound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGraphRecordedCrossBound.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCActualHorizontal.lean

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

import Definitions.hex_a1.hex_40.Def_CVQC_GraphState_dd5779bfc5
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_23.hex_28.Def_CVQC_GraphState_0ae491a5fc
import Mathlib.Algebra.Module.LinearMap.Basic
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCActualHorizontal


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate1_W := Fin 1 → ZMod 2

/-- Decode the one original transcript reply at its actual position before
the rest of the verifier uses the successor key and private trap check. -/
def originalHorizontalResultAt (cap index : ℕ) (mode : MBQCHorizontalMode)
    (left right : Key) (mask : Bool) (tr : Transcript) : Key × Bool :=
  let raw := (tr.getD index ([],[])).2
  let b := (raw.take cap).getD 0 false
  mbqcHorizontalResult mode left right mask b

def originalHorizontalNext (history : Transcript) (cap : ℕ) (mode : MBQCHorizontalMode)
    (left right : Key) (mask : Bool) (next : Key → Transcript → Str) (tr : Transcript) : Str :=
  if tr.length = history.length then List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask))
  else next (originalHorizontalResultAt cap history.length mode left right mask tr).1 tr

def originalHorizontalOutput {O : Type*} (index cap : ℕ) (mode : MBQCHorizontalMode)
    (left right : Key) (mask : Bool) (output : Key → Transcript → Option O) (tr : Transcript) : Option O :=
  let result := originalHorizontalResultAt cap index mode left right mask tr
  if result.2 then output result.1 tr else none

private theorem cvqcPrivate1_originalHorizontalResultAt_append {m : ℕ} (history tail : Transcript) (msg : Str)
    (a : Qubits m) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool) :
    originalHorizontalResultAt cap history.length mode left right mask
      ((history ++ [(msg,List.ofFn a)]) ++ tail) =
      mbqcHorizontalResult mode left right mask (nativeMBQCClippedFirst cap a) := by
  unfold originalHorizontalResultAt nativeMBQCClippedFirst
  rw [List.append_assoc,List.getD_append_right _ _ _ _ (le_refl _),Nat.sub_self]
  rfl

private theorem cvqcPrivate1_originalHorizontalSuffix {O : Type*} [DecidableEq O]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O)
    (a : Qubits s.outW.length) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let msg := List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask))
    let branchHistory := history ++ [(msg,List.ofFn a)]
    let result := mbqcHorizontalResult mode left right mask (nativeMBQCClippedFirst cap a)
    nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
      (originalHorizontalOutput history.length cap mode left right mask output) start rounds branchHistory ρ =
      if result.2 then nativeAcceptedOutput P (next result.1) (output result.1) start rounds branchHistory ρ else 0 := by
  intro msg branchHistory result
  let G := originalHorizontalNext history cap mode left right mask next
  let F := originalHorizontalOutput history.length cap mode left right mask output
  have hReplay (tail : Transcript) :
      originalHorizontalResultAt cap history.length mode left right mask (branchHistory++tail) = result :=
    cvqcPrivate1_originalHorizontalResultAt_append history tail msg a cap mode left right mask
  have hSend (tail : Transcript) : G (branchHistory++tail) = next result.1 (branchHistory++tail) := by
    have hLen : (branchHistory++tail).length ≠ history.length := by simp [branchHistory]
    rw [show G (branchHistory++tail) = next
      (originalHorizontalResultAt cap history.length mode left right mask (branchHistory++tail)).1 (branchHistory++tail) by
        simp only [G,originalHorizontalNext,hLen,if_false],hReplay]
  funext o
  cases h : result.2 with
  | false =>
    simp only [Bool.false_eq_true,if_false,Pi.zero_apply]
    change (adaptiveEffect P G (fun tr => decide (F tr = some o)) start rounds branchHistory * ρ).trace = 0
    have hZero := adaptiveEffect_zero_of_terminal_rejection P G (fun tr => decide (F tr = some o)) start rounds branchHistory
      (fun tail _ => by simp [F,originalHorizontalOutput,hReplay,h])
    rw [hZero,Matrix.zero_mul,Matrix.trace_zero]
  | true =>
    simp only [if_true]
    change (adaptiveEffect P G (fun tr => decide (F tr = some o)) start rounds branchHistory * ρ).trace =
      (adaptiveEffect P (next result.1) (fun tr => decide (output result.1 tr = some o)) start rounds branchHistory * ρ).trace
    rw [adaptiveEffect_congr_prefix P G (next result.1) (fun tr => decide (F tr = some o))
      (fun tr => decide (output result.1 tr = some o)) start rounds branchHistory branchHistory
      (fun tail _ => hSend tail) (fun tail _ => by simp [F,originalHorizontalOutput,hReplay,h])]

/-- The unexpanded horizontal cross term runs the actual first native
response and then the verifier's replayed continuation. Summing the
two clipped-bit candidates has exactly the same value as the original
native execution, because each full raw reply selects its only valid
clipped bit. -/
theorem nativeMBQCOriginalHorizontal_accepted_of_rawCore {O R : Type*} [DecidableEq O] [Fintype R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool)
    (K L : Matrix (Qubits P.n) (cvqcPrivate1_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : cvqcPrivate1_W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O)
    (hRaw : ∀ (send : Transcript → Str) (finish : Transcript → Option O)
      (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O),
      let msg := send history
      nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
        ∑ a : Qubits s.outW.length, let A := answerOperator s msg a
          nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o) :
    let chart := nativeMBQCMeasuredChart R
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ := Matrix.vecMulVec ((K * old) *ᵥ ψ) (star ((L * old) *ᵥ φ))
    (∑ raw : Bool, originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,raw⟩ K L rest ψ φ
      history (start+1) rounds next output) =
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history ρ := by
  intro chart old ρ
  let msg := List.ofFn (phaseBits (mbqcHorizontalInstruction mode left right mask))
  let G := originalHorizontalNext history cap mode left right mask next
  let F := originalHorizontalOutput history.length cap mode left right mask output
  let term (b : Bool) (a : Qubits s.outW.length) :=
    let result := mbqcHorizontalResult mode left right mask b
    let M := answerOperator s msg a
    if result.2 then nativeAcceptedOutput P (next result.1) (output result.1) (start+1) rounds
      (history ++ [(msg,List.ofFn a)]) (M*ρ*Mᴴ) else 0
  have hTerm (b : Bool) : originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,b⟩ K L rest ψ φ
      history (start+1) rounds next output =
      ∑ a : Qubits s.outW.length, if nativeMBQCClippedFirst cap a = b then term b a else 0 := by
    unfold originalHorizontalAcceptedCross
    dsimp only
    by_cases hAccept : (mbqcHorizontalResult mode left right mask b).2 = true
    · rw [if_pos hAccept]
      apply Finset.sum_congr rfl
      intro a _
      by_cases ha : nativeMBQCClippedFirst cap a = b
      · simp only [ha,if_true,term,hAccept]
        congr 1
        unfold ρ
        simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.mulVec_mulVec,
          Matrix.mul_assoc,old,chart,msg]
      · simp [ha]
    · have hReject := Bool.eq_false_of_not_eq_true hAccept
      simp [hReject,term]
  simp_rw [hTerm]
  rw [Finset.sum_comm]
  funext o
  have hCore := hRaw G F ρ o
  have hMsg : G history = msg := by simp [G,originalHorizontalNext,msg]
  dsimp only at hCore
  rw [hMsg] at hCore
  rw [hCore]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (nativeMBQCClippedFirst cap a)]
  · rw [if_pos rfl]
    exact congrFun (cvqcPrivate1_originalHorizontalSuffix P s cap mode left right mask history (start+1) rounds next output a
      (answerOperator s msg a * ρ * (answerOperator s msg a)ᴴ)).symm o
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

/-- The unexpanded horizontal cross term runs the actual first native
response and then the verifier's replayed continuation. Summing the
two clipped-bit candidates has exactly the same value as the original
native execution, because each full raw reply selects its only valid
clipped bit. -/
theorem nativeMBQCOriginalHorizontal_accepted_actual {O R : Type*} [DecidableEq O] [Fintype R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (mode : MBQCHorizontalMode) (left right : Key) (mask : Bool)
    (K L : Matrix (Qubits P.n) (cvqcPrivate1_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : cvqcPrivate1_W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (hStep : P.steps[start]? = some s)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let chart := nativeMBQCMeasuredChart R
    let old := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ := Matrix.vecMulVec ((K * old) *ᵥ ψ) (star ((L * old) *ᵥ φ))
    (∑ raw : Bool, originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,raw⟩ K L rest ψ φ
      history (start+1) rounds next output) =
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history ρ := by
  apply nativeMBQCOriginalHorizontal_accepted_of_rawCore P s cap mode left right mask K L rest ψ φ history start rounds next output
  intro send finish ρ o
  exact nativeAcceptedOutput_measuredRawCore P send finish start rounds history s hStep ρ o

/-- The original native execution averaged over the actual old pad keys
and verifier mask equals its factored public-command, updated-key, and
measured-Pauli history at this edge. -/
theorem nativeMBQCWholeHorizontal_accepted_actual {O R A : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    [Fintype A] (P : Prover) (s : RoundStep P.n) (cap : ℕ) (physical : cvqcPrivate1_W × A ≃ Qubits P.n)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (cvqcPrivate1_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : cvqcPrivate1_W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ) (hStep : P.steps[start]? = some s)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let chart := nativeMBQCMeasuredChart R
    let old (left right : Key) := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ (left right : Key) := Matrix.vecMulVec ((K * old left right) *ᵥ ψ)
      (star ((L * old left right) *ᵥ φ))
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalAcceptedCross P s cap physical mode δ key K L rest ψ φ history (start+1) rounds next output := by
  intro chart old ρ
  calc
    _ = (512 : ℂ)⁻¹ • ∑ left : Key, ∑ right : Key, ∑ mask : Bool, ∑ raw : Bool,
        originalHorizontalAcceptedCross P s cap mode ⟨left,right,mask,raw⟩ K L rest ψ φ
          history (start+1) rounds next output := by
      apply congrArg ((512 : ℂ)⁻¹ • ·)
      apply Finset.sum_congr rfl
      intro left _
      apply Finset.sum_congr rfl
      intro right _
      apply Finset.sum_congr rfl
      intro mask _
      exact (nativeMBQCOriginalHorizontal_accepted_actual P s cap mode left right mask K L rest ψ φ
        history start rounds hStep next output).symm
    _ = _ := nativeMBQCWholeHorizontal_accepted P s cap physical mode K L rest ψ φ history (start+1) rounds next output


end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTerminalPauliAction


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity PauliBinary
open scoped Matrix Classical

noncomputable section

def terminalFrameX {n : ℕ} (keys : Fin n → RealCopyWireKey) : Fin n → ZMod 2 := fun i => (keys i).1

def terminalFrameZ {n : ℕ} (keys : Fin n → RealCopyWireKey) : Fin n → ZMod 2 :=
  fun i => downgradePhase (keys i).1 (keys i).2

private theorem cvqcPrivate2_terminalPauli_matrix {n : ℕ} (keys : Fin n → RealCopyWireKey) :
    terminalPauli keys = (xString (terminalFrameX keys)).toMatrix * (zString (terminalFrameZ keys)).toMatrix := by
  unfold terminalPauli
  rw [← rowTensor_mul]
  congr 1
  · ext a b
    simp only [rowTensor,Matrix.of_apply,xString,Stabilizer.PauliString.toMatrix]
    change (∏ i, (pauliX ^ (keys i).1.val) (a i) (b i)) = Complex.I ^ (0 : ℕ) *
      ∏ i, (if terminalFrameX keys i = 1 then Stabilizer.Pauli.X else Stabilizer.Pauli.I).mat (a i) (b i)
    rw [pow_zero,one_mul]
    apply Finset.prod_congr rfl
    intro i _
    change (pauliX ^ (keys i).1.val) (a i) (b i) = (if (keys i).1 = 1 then Stabilizer.Pauli.X else Stabilizer.Pauli.I).mat (a i) (b i)
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h (keys i).1 with hx | hx <;> simp [hx,ZMod.val_one,Stabilizer.Pauli.mat]
  · ext a b
    simp only [rowTensor,Matrix.of_apply,zString,Stabilizer.PauliString.toMatrix]
    change (∏ i, (pauliZ ^ (terminalFrameZ keys i).val) (a i) (b i)) = Complex.I ^ (0 : ℕ) *
      ∏ i, (if terminalFrameZ keys i = 1 then Stabilizer.Pauli.Z else Stabilizer.Pauli.I).mat (a i) (b i)
    rw [pow_zero,one_mul]
    apply Finset.prod_congr rfl
    intro i _
    have h : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    rcases h (terminalFrameZ keys i) with hz | hz <;> simp [hz,ZMod.val_one,Stabilizer.Pauli.mat]

/-- The physical terminal downgrade applies the original X word and the
classically recorded Z word to the full jointly prepared state. -/
theorem terminalPauli_amplitude {n : ℕ} (keys : Fin n → RealCopyWireKey) (ψ : QState n) (a : Fin n → ZMod 2) :
    (terminalPauli keys *ᵥ ψ) (bitsOfZMod a) =
      sign (terminalFrameZ keys ⬝ᵥ (a + terminalFrameX keys)) * ψ (bitsOfZMod (a + terminalFrameX keys)) := by
  simp only [Matrix.mulVec,dotProduct]
  rw [← (bitsEquiv n).sum_comp]
  simp only [bitsEquiv_apply,cvqcPrivate2_terminalPauli_matrix,← binaryPad_entry,binaryPad,Matrix.of_apply]
  rw [Finset.sum_eq_single (a + terminalFrameX keys)]
  · rw [if_pos rfl]
    rfl
  · intro b _ h
    rw [if_neg h,zero_mul]
  · simp

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCLiveSuffixReplay


set_option autoImplicit false

namespace QSampVerif.MBQCCopyReplay

/-- The state of a copy partway across a column keeps the already updated
successors for earlier rows, and the post-vertical keys for unmeasured rows. -/
def liveColumnKey (B : MBQCCopyReplay) (column nextRow row : ℕ) : MBQCPadWord.Key :=
  if row < nextRow then B.enteringKey row (column+1) else B.horizontalKey row column

private theorem cvqcPrivate3_horizontalKey_congr_entering (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (column : ℕ)
    (hEnter : ∀ r, B.enteringKey r column = C.enteringKey r column) (r : ℕ) :
    B.horizontalKey r column = C.horizontalKey r column := by
  unfold horizontalKey
  rw [hRows]
  split <;> simp only [hEnter]

/-- Starting a new column with the same live keys identifies every
subsequent key update, command, and per-edge check. Earlier initial pads
and earlier raw outcomes can vary between the replays. -/
theorem futureColumns_congr (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (hMode : B.choice = C.choice) (column : ℕ)
    (hEnter : ∀ r, B.enteringKey r column = C.enteringKey r column)
    (hInitial : ∀ r c, column < c → B.initial r c = C.initial r c)
    (hMask : ∀ r c, column ≤ c → B.mask r c = C.mask r c)
    (hReport : ∀ r c, column ≤ c → B.report r c = C.report r c) :
    ∀ c ≥ column, ∀ r,
      B.enteringKey r c = C.enteringKey r c ∧
      B.horizontalKey r c = C.horizontalKey r c ∧
      B.horizontalMessage r c = C.horizontalMessage r c ∧
      mbqcHorizontalResult (B.choice.mode r c) (B.horizontalKey r c) (B.initial r (c+1))
        (B.mask r c) (B.report r c) =
      mbqcHorizontalResult (C.choice.mode r c) (C.horizontalKey r c) (C.initial r (c+1))
        (C.mask r c) (C.report r c) := by
  have hEnterAll (j : ℕ) : ∀ r, B.enteringKey r (column+j) = C.enteringKey r (column+j) := by
    induction j with
    | zero => simpa using hEnter
    | succ j ih =>
      intro r
      change B.enteringKey r (column+j+1) = C.enteringKey r (column+j+1)
      rw [B.enteringKey_horizontal,C.enteringKey_horizontal,cvqcPrivate3_horizontalKey_congr_entering B C hRows _ ih,
        hMode,hInitial r _ (by omega),hMask r _ (by omega),hReport r _ (by omega)]
  intro c hc r
  have hE (i : ℕ) : B.enteringKey i c = C.enteringKey i c := by
    simpa only [Nat.add_sub_of_le hc] using hEnterAll (c-column) i
  have hK := cvqcPrivate3_horizontalKey_congr_entering B C hRows c hE r
  refine ⟨hE r,hK,?_,?_⟩
  · unfold horizontalMessage
    rw [hK,hMode,hInitial r _ (by omega),hMask r _ hc]
  · rw [hK,hMode,hInitial r _ (by omega),hMask r _ hc,hReport r _ hc]

/-- The future replay depends only on the live state at the row cut,
the unread source keys, and the future mask and raw reply records. This
also identifies the actual terminal key used for pad downgrade. -/
theorem liveColumn_future_congr (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (hMode : B.choice = C.choice) (column nextRow : ℕ)
    (hLive : ∀ r, B.liveColumnKey column nextRow r = C.liveColumnKey column nextRow r)
    (hInitial : ∀ r c, column < c → B.initial r c = C.initial r c)
    (hMask : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.mask r c = C.mask r c)
    (hReport : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.report r c = C.report r c) :
    (∀ r ≥ nextRow,
      B.horizontalMessage r column = C.horizontalMessage r column ∧
      mbqcHorizontalResult (B.choice.mode r column) (B.horizontalKey r column) (B.initial r (column+1))
        (B.mask r column) (B.report r column) =
      mbqcHorizontalResult (C.choice.mode r column) (C.horizontalKey r column) (C.initial r (column+1))
        (C.mask r column) (C.report r column)) ∧
    (∀ c > column, ∀ r, B.horizontalMessage r c = C.horizontalMessage r c ∧
      mbqcHorizontalResult (B.choice.mode r c) (B.horizontalKey r c) (B.initial r (c+1))
        (B.mask r c) (B.report r c) =
      mbqcHorizontalResult (C.choice.mode r c) (C.horizontalKey r c) (C.initial r (c+1))
        (C.mask r c) (C.report r c)) ∧
    (∀ columns, column < columns-1 → ∀ r, B.outputKey columns r = C.outputKey columns r) := by
  have hCurrent (r : ℕ) (hr : nextRow ≤ r) :
      B.horizontalMessage r column = C.horizontalMessage r column ∧
      mbqcHorizontalResult (B.choice.mode r column) (B.horizontalKey r column) (B.initial r (column+1))
        (B.mask r column) (B.report r column) =
      mbqcHorizontalResult (C.choice.mode r column) (C.horizontalKey r column) (C.initial r (column+1))
        (C.mask r column) (C.report r column) := by
    have hK : B.horizontalKey r column = C.horizontalKey r column := by
      simpa only [liveColumnKey,if_neg (Nat.not_lt.mpr hr)] using hLive r
    have hM := hMask r column (Or.inr ⟨rfl,hr⟩)
    have hR := hReport r column (Or.inr ⟨rfl,hr⟩)
    constructor
    · unfold horizontalMessage
      rw [hK,hMode,hInitial r _ (by omega),hM]
    · rw [hK,hMode,hInitial r _ (by omega),hM,hR]
  have hNext (r : ℕ) : B.enteringKey r (column+1) = C.enteringKey r (column+1) := by
    by_cases hr : r < nextRow
    · simpa only [liveColumnKey,if_pos hr] using hLive r
    · rw [B.enteringKey_horizontal,C.enteringKey_horizontal,(hCurrent r (Nat.le_of_not_gt hr)).2]
  have hFuture := futureColumns_congr B C hRows hMode (column+1) hNext
    (fun r c h => hInitial r c (by omega)) (fun r c h => hMask r c (Or.inl (by omega)))
    (fun r c h => hReport r c (Or.inl (by omega)))
  refine ⟨hCurrent,?_,?_⟩
  · intro c hc r
    exact (hFuture c (by omega) r).2.2
  · intro columns hc r
    exact (hFuture (columns-1) (by omega) r).2.1

/-- Reading the next horizontal result overwrites exactly its live row
key, while the other live rows retain their previous ciphertext keys. -/
theorem liveColumnKey_succ (B : MBQCCopyReplay) (column row : ℕ) :
    B.liveColumnKey column (row+1) =
      Function.update (B.liveColumnKey column row) row
        (mbqcHorizontalResult (B.choice.mode row column) (B.horizontalKey row column) (B.initial row (column+1))
          (B.mask row column) (B.report row column)).1 := by
  funext r
  by_cases h : r = row
  · subst r
    rw [Function.update_self,liveColumnKey,if_pos (Nat.lt_succ_self row),B.enteringKey_horizontal]
  · have hr : r < row+1 ↔ r < row := by omega
    rw [Function.update_of_ne h]
    simp only [liveColumnKey,hr]

private def cvqcPrivate3_priorSite (column nextRow : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.2 < column ∨ (p.2 = column ∧ p.1 < nextRow))

private def cvqcPrivate3_checkedHorizontalSites (rows columns : ℕ) : List (ℕ × ℕ) :=
  (List.range (columns-1)).flatMap fun c => (List.range rows).map fun r => (r,c)

private def cvqcPrivate3_horizontalPass (B : MBQCCopyReplay) (p : ℕ × ℕ) : Bool :=
  (mbqcHorizontalResult (B.choice.mode p.1 p.2) (B.horizontalKey p.1 p.2)
    (B.initial p.1 (p.2+1)) (B.mask p.1 p.2) (B.report p.1 p.2)).2

/-- The prefix's complete trap decision is stored in a single Boolean
alongside the live keys. Future key transport never reads retired pads. -/
def liveColumnAccept (B : MBQCCopyReplay) (columns column nextRow : ℕ) : Bool :=
  ((cvqcPrivate3_checkedHorizontalSites B.rows columns).filter (cvqcPrivate3_priorSite column nextRow)).all B.cvqcPrivate3_horizontalPass

private theorem cvqcPrivate3_all_filter_partition {A : Type*} (xs : List A) (p f : A → Bool) :
    xs.all f = ((xs.filter p).all f && (xs.filter fun x => !p x).all f) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : p x <;>
      simp [List.all_cons,h,ih,Bool.and_assoc,Bool.and_left_comm]

/-- The verifier's total copy check is unchanged when the live state and
prefix check agree and both runs use the same future keys and replies. -/
theorem liveColumn_accepts_congr (B C : MBQCCopyReplay)
    (hRows : B.rows = C.rows) (hMode : B.choice = C.choice) (columns column nextRow : ℕ)
    (hLive : ∀ r, B.liveColumnKey column nextRow r = C.liveColumnKey column nextRow r)
    (hPrior : B.liveColumnAccept columns column nextRow = C.liveColumnAccept columns column nextRow)
    (hInitial : ∀ r c, column < c → B.initial r c = C.initial r c)
    (hMask : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.mask r c = C.mask r c)
    (hReport : ∀ r c, column < c ∨ (column = c ∧ nextRow ≤ r) → B.report r c = C.report r c) :
    B.accepts columns = C.accepts columns := by
  let sites := cvqcPrivate3_checkedHorizontalSites B.rows columns
  let past := cvqcPrivate3_priorSite column nextRow
  have hB : B.accepts columns = (B.liveColumnAccept columns column nextRow &&
      (sites.filter (fun p => !past p)).all B.cvqcPrivate3_horizontalPass) :=
    cvqcPrivate3_all_filter_partition sites past B.cvqcPrivate3_horizontalPass
  have hC : C.accepts columns = (C.liveColumnAccept columns column nextRow &&
      (sites.filter (fun p => !past p)).all C.cvqcPrivate3_horizontalPass) := by
    dsimp only [sites]
    rw [hRows]
    exact cvqcPrivate3_all_filter_partition _ past C.cvqcPrivate3_horizontalPass
  rw [hB,hC,hPrior]
  congr 1
  have hFuture := liveColumn_future_congr B C hRows hMode column nextRow hLive hInitial hMask hReport
  have he (p : ℕ × ℕ) (hp : p ∈ sites.filter (fun p => !past p)) : B.cvqcPrivate3_horizontalPass p = C.cvqcPrivate3_horizontalPass p := by
    have hAfter : ¬ (p.2 < column ∨ (p.2 = column ∧ p.1 < nextRow)) := by
      intro hThen
      have hpast : past p = true := decide_eq_true hThen
      have h := (List.mem_filter.mp hp).2
      simp [hpast] at h
    rcases lt_trichotomy column p.2 with h | h | h
    · exact congrArg Prod.snd (hFuture.2.1 p.2 h p.1).2
    · subst h
      exact congrArg Prod.snd (hFuture.1 p.1 (by omega)).2
    · exact False.elim (hAfter (Or.inl h))
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h p hp
  · rw [← he p hp]
    exact h p hp
  · rw [he p hp]
    exact h p hp

end QSampVerif.MBQCCopyReplay

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalEdgeOrder


set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 8800

namespace QSampVerif

/-- The chronological column order, with each column's vertical
matching before its outgoing horizontal measurements. -/
def brickworkEdgeOrder : BrickworkEdge → ℕ
  | .vertical _ col => 2*col
  | .horizontal _ col => 2*col+1

private theorem cvqcPrivate4_column_order_bounds {rows cols col : ℕ} {e : BrickworkEdge}
    (h : e ∈ brickworkColumnEdges rows cols col) : 2*col ≤ brickworkEdgeOrder e ∧ brickworkEdgeOrder e ≤ 2*col+1 := by
  rw [brickworkColumnEdges,List.mem_append] at h
  rcases h with hv | hh
  · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hv
    simp only [brickworkEdgeOrder]
    omega
  · split at hh
    · obtain ⟨r,_,rfl⟩ := List.mem_map.mp hh
      simp only [brickworkEdgeOrder]
      omega
    · cases hh

private theorem cvqcPrivate4_column_order_pairwise (rows cols col : ℕ) :
    (brickworkColumnEdges rows cols col).Pairwise (fun a b => brickworkEdgeOrder a ≤ brickworkEdgeOrder b) := by
  unfold brickworkColumnEdges
  have hV : ((List.range (rows-1)).filter (fun r => brickworkVertical r col)).Pairwise (fun _ _ => True) :=
    List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => trivial)
  have hH : (List.range rows).Pairwise (fun _ _ => True) :=
    List.pairwise_iff_getElem.mpr (fun _ _ _ _ _ => trivial)
  rw [List.pairwise_append]
  refine ⟨List.pairwise_map.mpr (hV.imp (fun _ => le_rfl)),?_,?_⟩
  · split
    · exact List.pairwise_map.mpr (hH.imp (fun _ => le_rfl))
    · exact List.Pairwise.nil
  · intro a ha b hb
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp ha
    split at hb
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp hb
      simp only [brickworkEdgeOrder]
      omega
    · cases hb

theorem brickworkEdges_order_pairwise (rows cols : ℕ) :
    (brickworkEdges rows cols).Pairwise (fun a b => brickworkEdgeOrder a ≤ brickworkEdgeOrder b) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun c _ => cvqcPrivate4_column_order_pairwise rows cols c,?_⟩
  apply (List.pairwise_lt_range (n := cols)).imp
  intro a b hab p hp q hq
  obtain ⟨_,hp'⟩ := cvqcPrivate4_column_order_bounds hp
  obtain ⟨hq',_⟩ := cvqcPrivate4_column_order_bounds hq
  omega

/-- All instructions in a strictly earlier column phase are already
in the original live prefix at the current native edge. -/
theorem brickworkEdge_mem_take_of_order_lt {rows cols k : ℕ} {old current : BrickworkEdge}
    (hCurrent : (brickworkEdges rows cols)[k]? = some current)
    (hOld : old ∈ brickworkEdges rows cols) (hBefore : brickworkEdgeOrder old < brickworkEdgeOrder current) :
    old ∈ (brickworkEdges rows cols).take k := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hOld
  obtain ⟨hJ,heJ⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hK,heK⟩ := List.getElem?_eq_some_iff.mp hCurrent
  have hjk : j < k := by
    by_contra! hLe
    obtain he | hLt := eq_or_lt_of_le hLe
    · subst j
      exact hBefore.ne (congrArg brickworkEdgeOrder (heJ.symm.trans heK))
    · have hOrder := (List.pairwise_iff_getElem.mp (brickworkEdges_order_pairwise rows cols)) k j hK hJ hLt
      rw [heJ,heK] at hOrder
      omega
  exact List.mem_iff_getElem?.mpr ⟨j,by rw [List.getElem?_take_of_lt hjk,hj]⟩

/-- No instruction in a later column phase has yet changed a key at
the current original native edge. -/
theorem brickworkEdge_not_mem_take_of_order_gt {rows cols k : ℕ} {later current : BrickworkEdge}
    (hCurrent : (brickworkEdges rows cols)[k]? = some current)
    (hAfter : brickworkEdgeOrder current < brickworkEdgeOrder later) :
    later ∉ (brickworkEdges rows cols).take k := by
  intro hl
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hl
  have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by rw [List.length_take]; exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  obtain ⟨hJ,heJ⟩ := List.getElem?_eq_some_iff.mp hj
  obtain ⟨hK,heK⟩ := List.getElem?_eq_some_iff.mp hCurrent
  have hOrder := (List.pairwise_iff_getElem.mp (brickworkEdges_order_pairwise rows cols)) j k hJ hK hjk
  rw [heJ,heK] at hOrder
  omega

/-- The current original instruction has not been processed before
its own native round. -/
theorem brickworkEdge_current_not_mem_take {rows cols k : ℕ} {current : BrickworkEdge}
    (hCurrent : (brickworkEdges rows cols)[k]? = some current) : current ∉ (brickworkEdges rows cols).take k := by
  intro hm
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by rw [List.length_take]; exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  have he := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hCurrent).1 (brickworkEdges_nodup rows cols)).mp (hCurrent.trans hj.symm)
  omega

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCCharacterCross


set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif

open QAlgorithms
open scoped Matrix Classical Kronecker

noncomputable section

/-- Lift the measured equatorial character to the actual local wire with
an arbitrary entangled input and residual register. The public angle
factor acts in the ciphertext operator, while the bounded private angle
component and Pauli stay in the measured copy. -/
theorem equatorCharacter_absorbed_onCopy {R A B : Type*} [Fintype R]
    (ν γ t : ZMod 8) (x r : ZMod 2) (M : Matrix B (Bool × R) ℂ) (L : Matrix (Bool × R) A ℂ) :
    let pad := measurementPauliPad r x ⊗ₖ (1 : Matrix R R ℂ)
    let κ := equatorCharacter ν (-teleportInstruction γ x t r)
    let Q (e : Bool) := anglePauli ν e ⊗ₖ (1 : Matrix R R ℂ)
    equatorCharacter ν (equatorPadExponent x t) • (M * pad * L) =
      ∑ e : Bool, (κ • (M * Q e)) * pad * (angleComponent ν γ e • (Q e * L)) := by
  intro pad κ Q
  have hGauge (e : Bool) : Q e * pad * Q e =
      (PauliBinary.sign (equatorParity ν * r) * (if e then PauliBinary.sign x else 1)) • pad := by
    dsimp only [Q,pad]
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,
      anglePauli_gauge,Matrix.smul_kronecker]
  have hOne (e : Bool) : (κ • (M * Q e)) * pad * (angleComponent ν γ e • (Q e * L)) =
      (κ * angleComponent ν γ e * (PauliBinary.sign (equatorParity ν * r) * (if e then PauliBinary.sign x else 1))) •
        (M * pad * L) := by
    simp only [Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    rw [show M * Q e * pad * (Q e * L) = M * (Q e * pad * Q e) * L by simp only [Matrix.mul_assoc],
      hGauge,Matrix.mul_smul,Matrix.smul_mul,smul_smul]
    congr 1
    ring
  simp only [hOne,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,mul_one]
  rw [equatorCharacter_measurement,← add_smul]
  congr 1
  dsimp only [κ]
  ring

/-- Absorb both Fourier characters of a coherent source contribution
before exposing its output to a native adaptive effect. The same unknown
incoming state and all spectators are retained on both sides. -/
theorem equatorCharacter_absorbed_onCopy_cross {R A B : Type*} [Fintype R] [Fintype A] [Fintype B]
    (ν μ γ t : ZMod 8) (x r : ZMod 2) (M N : Matrix B (Bool × R) ℂ) (L K : Matrix (Bool × R) A ℂ)
    (ρ : Matrix A A ℂ) :
    let pad := measurementPauliPad r x ⊗ₖ (1 : Matrix R R ℂ)
    let P := equatorCharacter ν (equatorPadExponent x t) • (M * pad * L)
    let Q := equatorCharacter μ (equatorPadExponent x t) • (N * pad * K)
    let split (κ : ZMod 8) (outer : Matrix B (Bool × R) ℂ) (U : Matrix (Bool × R) A ℂ) (e : Bool) :=
      let S := anglePauli κ e ⊗ₖ (1 : Matrix R R ℂ)
      (equatorCharacter κ (-teleportInstruction γ x t r) • (outer * S)) * pad * (angleComponent κ γ e • (S * U))
    P * ρ * Qᴴ = ∑ e : Bool, ∑ f : Bool, split ν M L e * ρ * (split μ N K f)ᴴ := by
  intro pad P Q split
  have hP : P = ∑ e : Bool, split ν M L e := equatorCharacter_absorbed_onCopy ν γ t x r M L
  have hQ : Q = ∑ e : Bool, split μ N K e := equatorCharacter_absorbed_onCopy μ γ t x r N K
  rw [hP,hQ,Matrix.conjTranspose_sum,Matrix.sum_mul,Matrix.sum_mul]
  simp only [Matrix.mul_sum]

/-- The chronological X feedback preserves the signed equatorial
coordinate. A character on the surviving neighbor is unchanged
when its predecessor is consumed. -/
theorem teleportOutputKeyEquiv_preserves_equatorExponent (β x : ZMod 2) (t : ZMod 8) :
    let k := teleportOutputKeyEquiv β (x,t)
    equatorPadExponent k.1 k.2 = equatorPadExponent x t := by
  revert β x t
  decide

/-- The actual terminal pad-downgrade command absorbs every remaining
output character with one local Pauli insertion and one public phase,
with the tracked spectator record left intact. -/
theorem equatorCharacter_absorbed_atNativeDowngrade {A B R : Type*} [Fintype R]
    (ν t : ZMod 8) (x : ZMod 2) (M : Matrix B (Bool × R) ℂ) (L : Matrix (Bool × R) A ℂ) :
    let z := downgradePhase x t
    let pad := measurementPauliPad x z ⊗ₖ (1 : Matrix R R ℂ)
    let bare := anglePauli 0 (decide (equatorParity ν = 1))
    let Q := bare ⊗ₖ (1 : Matrix R R ℂ)
    let κ := equatorCharacter ν (-(downgradeCommand x t).val)
    equatorCharacter ν (equatorPadExponent x t) • (M * pad * L) = (κ • (M * Q)) * pad * (Q * L) := by
  intro z pad bare Q κ
  have hz : Q * pad * Q = PauliBinary.sign (equatorParity ν * z) • pad := by
    dsimp only [Q,pad]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul]
    have hq := anglePauli_gauge 0 (decide (equatorParity ν = 1)) x z
    have hSign : PauliBinary.sign (equatorParity 0 * x) *
         (if decide (equatorParity ν = 1) then PauliBinary.sign z else 1) = PauliBinary.sign (equatorParity ν*z) := by
      obtain h|h := (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) (equatorParity ν)
      · simp [h,show equatorParity 0 = 0 by rfl]
      · simp [h,show equatorParity 0 = 0 by rfl]
    rw [hSign] at hq
    rw [show bare * measurementPauliPad x z * bare = _ from hq,Matrix.smul_kronecker]
  have hProduct : M * Q * pad * (Q * L) = M * (Q * pad * Q) * L := by simp only [Matrix.mul_assoc]
  rw [equatorCharacter_downgrade,Matrix.smul_mul,Matrix.smul_mul,hProduct,hz,Matrix.mul_smul,Matrix.smul_mul,smul_smul]

theorem anglePauli_unitary (ν : ZMod 8) (e : Bool) :
    (anglePauli ν e)ᴴ * anglePauli ν e = (1 : Matrix Bool Bool ℂ) := by
  by_cases h : equatorParity ν = 0 <;> cases e <;>
    ext i j <;> cases i <;> cases j <;>
    simp [anglePauli,h,pauliX,pauliY,pauliZ,Matrix.mul_apply,Complex.I_mul_I]

/-- The local Fourier coefficient multiplies only a unitary Pauli copy
operation. It preserves the bound on the unnormalized local vector's
Born weight, even with earlier private records retained. -/
theorem bornWeight_anglePauli_component_le {R : Type*} [Fintype R]
    (ν γ : ZMod 8) (e : Bool) (u : Bool × R → ℂ) :
    let Q := anglePauli ν e ⊗ₖ (1 : Matrix R R ℂ)
    bornWeight (angleComponent ν γ e • (Q *ᵥ u)) ≤ bornWeight u := by
  intro Q
  have hPauli := anglePauli_unitary ν e
  have hQ : Qᴴ * Q = 1 := by
    dsimp only [Q]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,hPauli,
      Matrix.one_mul,Matrix.one_kronecker_one]
  have hPreserve : bornWeight (Q *ᵥ u) = bornWeight u := by
    change (∑ x, ‖(Q *ᵥ u) x‖ ^ 2) = ∑ x, ‖u x‖ ^ 2
    rw [← refMass_ket,refMass,Matrix.trace_mul_cycle,hQ,Matrix.one_mul]
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,Complex.re_sum,
      Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.ofReal_re]
  rw [← hPreserve]
  simp only [bornWeight,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow]
  apply Finset.sum_le_sum
  intro p _
  apply mul_le_of_le_one_left (by positivity)
  nlinarith [norm_nonneg (angleComponent ν γ e),norm_angleComponent_le_one ν γ e]

/-- A computational-source key character is absorbed by a local Z on
both sides of the pad. It needs no two-term measurement split and
its spectator coordinates are unchanged. -/
theorem computationalCharacter_absorbed_onCopy {A B R : Type*} [Fintype R]
    (ν x : ZMod 2) (t : ZMod 8) (M : Matrix B (Bool × R) ℂ) (L : Matrix (Bool × R) A ℂ) :
    let pad := padXT x t ⊗ₖ (1 : Matrix R R ℂ)
    let Q := (pauliZ ^ ν.val) ⊗ₖ (1 : Matrix R R ℂ)
    PauliBinary.sign (ν * x) • (M * pad * L) = (M * Q) * pad * (Q * L) := by
  intro pad Q
  have hQ : pauliZ ^ ν.val * padXT x t * pauliZ ^ ν.val = (PauliBinary.sign (ν*x)) • padXT x t := by
    have hBit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hBit ν with rfl|rfl
    · simp [PauliBinary.sign]
    · rcases hBit x with rfl|rfl <;> ext i j <;> cases i <;> cases j <;>
        simp [ZMod.val_one,PauliBinary.sign,padXT,pauliX,pauliZ,gateT,Matrix.diagonal_pow,Matrix.mul_apply]
  have hLift : Q * pad * Q = PauliBinary.sign (ν*x) • pad := by
    dsimp only [Q,pad]
    rw [← Matrix.mul_kronecker_mul,← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.one_mul,hQ,Matrix.smul_kronecker]
  rw [show M * Q * pad * (Q * L) = M * (Q * pad * Q) * L by simp only [Matrix.mul_assoc],
    hLift,Matrix.mul_smul,Matrix.smul_mul]

/-- Moving an angle character to the public ciphertext operator costs
no reference mass. It preserves the maximally mixed consumed wire and
any joint state of the remaining auxiliary registers. -/
theorem refMass_anglePauli_publicPhase {R B : Type*} [Fintype R] [Fintype B]
    (ν : ZMod 8) (e : Bool) (δ : ZMod 8) (aux : Matrix R R ℂ) (K : Matrix B (Bool × R) ℂ) :
    let Ω := ((1/2 : ℂ) • (1 : Matrix Bool Bool ℂ)) ⊗ₖ aux
    let Q := anglePauli ν e ⊗ₖ (1 : Matrix R R ℂ)
    refMass Ω (equatorCharacter ν δ • (K * Q)) = refMass Ω K := by
  intro Ω Q
  let c := equatorCharacter ν δ
  have hC : star c * c = 1 := by
    rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_equatorCharacter,one_pow,Complex.ofReal_one]
  have hQu : anglePauli ν e * (anglePauli ν e)ᴴ = (1 : Matrix Bool Bool ℂ) :=
    mul_eq_one_comm.mp (anglePauli_unitary ν e)
  have hKeep : Q * Ω * Qᴴ = Ω := by
    dsimp only [Q,Ω]
    rw [Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul,Matrix.mul_one,hQu]
  unfold refMass
  change (((c • (K*Q)) * Ω * (c • (K*Q))ᴴ).trace).re = _
  simp only [Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hC,one_smul,Matrix.conjTranspose_mul]
  rw [show K * Q * Ω * (Qᴴ * Kᴴ) = K * (Q * Ω * Qᴴ) * Kᴴ by simp only [Matrix.mul_assoc],hKeep]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCMeasuredCharacterGauge


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate6_W := Fin 1 → ZMod 2

private theorem cvqcPrivate6_add_self (a : cvqcPrivate6_W) : a+a = 0 := by
  funext i
  exact (by decide : ∀ x : ZMod 2, x+x = 0) (a i)

private theorem cvqcPrivate6_add_cancel (a b : cvqcPrivate6_W) : a+b+b = a := by
  rw [add_assoc,cvqcPrivate6_add_self,add_zero]

private theorem cvqcPrivate6_add_eq (r c a : cvqcPrivate6_W) : r = c+a ↔ c = r+a := by
  constructor <;> intro h <;> [rw [h,cvqcPrivate6_add_cancel]; rw [h,cvqcPrivate6_add_cancel]]

private theorem cvqcPrivate6_sign_star (t : ZMod 2) : star (PauliBinary.sign t) = PauliBinary.sign t := by
  obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t <;> simp [h]

private def cvqcPrivate6_wordPauli (p : cvqcPrivate6_W × cvqcPrivate6_W) : Matrix cvqcPrivate6_W cvqcPrivate6_W ℂ :=
  Matrix.of fun r c => if r = c+p.1 then PauliBinary.sign (p.2 ⬝ᵥ c) else 0

private theorem cvqcPrivate6_wordPauli_mul_left {S : Type*} (p : cvqcPrivate6_W × cvqcPrivate6_W) (M : Matrix cvqcPrivate6_W S ℂ) (r : cvqcPrivate6_W) (s : S) :
    (cvqcPrivate6_wordPauli p * M) r s = PauliBinary.sign (p.2 ⬝ᵥ (r+p.1)) * M (r+p.1) s := by
  simp only [Matrix.mul_apply,cvqcPrivate6_wordPauli,Matrix.of_apply,cvqcPrivate6_add_eq r _ p.1,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem cvqcPrivate6_wordPauli_mul_right {S : Type*} (M : Matrix S cvqcPrivate6_W ℂ) (p : cvqcPrivate6_W × cvqcPrivate6_W) (s : S) (c : cvqcPrivate6_W) :
    (M * cvqcPrivate6_wordPauli p) s c = M s (c+p.1) * PauliBinary.sign (p.2 ⬝ᵥ c) := by
  simp only [Matrix.mul_apply,cvqcPrivate6_wordPauli,Matrix.of_apply,mul_ite,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

private theorem cvqcPrivate6_wordPauli_adjoint_mul (p : cvqcPrivate6_W × cvqcPrivate6_W) : (cvqcPrivate6_wordPauli p)ᴴ * cvqcPrivate6_wordPauli p = 1 := by
  ext r c
  rw [cvqcPrivate6_wordPauli_mul_right]
  simp only [Matrix.conjTranspose_apply,cvqcPrivate6_wordPauli,Matrix.of_apply,apply_ite star,star_zero,cvqcPrivate6_sign_star,
    Matrix.one_apply,add_left_inj,ite_mul,zero_mul]
  by_cases h : c = r
  · subst c
    rw [if_pos rfl,if_pos rfl,← PauliBinary.sign_add,CharTwo.add_self_eq_zero,PauliBinary.sign_zero]
  · rw [if_neg h,if_neg (Ne.symm h)]

private theorem cvqcPrivate6_wordPauli_commute (q p : cvqcPrivate6_W × cvqcPrivate6_W) :
    cvqcPrivate6_wordPauli q * cvqcPrivate6_wordPauli p = padCharacter q p • (cvqcPrivate6_wordPauli p * cvqcPrivate6_wordPauli q) := by
  ext r c
  rw [cvqcPrivate6_wordPauli_mul_left,Matrix.smul_apply,cvqcPrivate6_wordPauli_mul_right]
  simp only [cvqcPrivate6_wordPauli,Matrix.of_apply,smul_eq_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  have h : c+q.1+p.1 = c+p.1+q.1 := add_right_comm c q.1 p.1
  have h' : r+q.1 = c+p.1 ↔ r = c+p.1+q.1 := by
    exact eq_comm.trans (cvqcPrivate6_add_eq (c+p.1) r q.1)
  by_cases e : r = c+p.1+q.1
  · have e' : r = c+q.1+p.1 := e.trans h.symm
    rw [if_pos (h'.mpr e),if_pos e',e,cvqcPrivate6_add_cancel]
    simp only [padCharacter,dotProduct_add,← PauliBinary.sign_add]
    congr 1
    rw [show q.2 ⬝ᵥ p.1 + q.1 ⬝ᵥ p.2 + (p.2 ⬝ᵥ c + p.2 ⬝ᵥ q.1 + q.2 ⬝ᵥ c) =
        (q.2 ⬝ᵥ c + q.2 ⬝ᵥ p.1) + p.2 ⬝ᵥ c by
      rw [dotProduct_comm q.1 p.2]
      calc
        _ = (p.2 ⬝ᵥ q.1 + p.2 ⬝ᵥ q.1) + ((q.2 ⬝ᵥ c + q.2 ⬝ᵥ p.1) + p.2 ⬝ᵥ c) := by abel
        _ = _ := by rw [CharTwo.add_self_eq_zero,zero_add]]
  · exact Eq.trans (if_neg (fun x => e (h'.mp x))) (if_neg (fun x => e (x.trans h))).symm

/-- The physical measured-word Pauli lifted by the identity on the
entire original unmeasured joint register. -/
def mbqcMeasuredCharacterGauge {A : Type*} [DecidableEq A] (q : cvqcPrivate6_W × cvqcPrivate6_W) : Matrix (cvqcPrivate6_W × A) (cvqcPrivate6_W × A) ℂ :=
  cvqcPrivate6_wordPauli q ⊗ₖ (1 : Matrix A A ℂ)

/-- An uncharged measured vertex carries the ordinary original read. -/
theorem mbqcMeasuredCharacterGauge_zero {A : Type*} [DecidableEq A] :
    mbqcMeasuredCharacterGauge (A := A) 0 = 1 := by
  have h : cvqcPrivate6_wordPauli 0 = 1 := by
    ext i j
    simp only [cvqcPrivate6_wordPauli,Matrix.of_apply,Prod.fst_zero,Prod.snd_zero,add_zero,zero_dotProduct,
      PauliBinary.sign_zero,Matrix.one_apply]
  rw [mbqcMeasuredCharacterGauge,h,Matrix.one_kronecker_one]

/-- The character gauge changes neither the reference mass nor the
norm of any joint vertex and spectator vector. -/
theorem mbqcMeasuredCharacterGauge_isometry {A : Type*} [Fintype A] [DecidableEq A] (q : cvqcPrivate6_W × cvqcPrivate6_W) :
    let Q := mbqcMeasuredCharacterGauge (A := A) q
    Qᴴ * Q = 1 := by
  simp only [mbqcMeasuredCharacterGauge,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul,cvqcPrivate6_wordPauli_adjoint_mul,Matrix.one_mul,Matrix.one_kronecker_one]

private theorem cvqcPrivate6_mbqcMeasuredCharacterGauge_conjugates {A : Type*} [Fintype A] [DecidableEq A] (q p : cvqcPrivate6_W × cvqcPrivate6_W) :
    let Q := mbqcMeasuredCharacterGauge (A := A) q
    let P := mbqcMeasuredCharacterGauge (A := A) p
    Q * P * Qᴴ = padCharacter q p • P := by
  intro Q P
  have h : Q * P = padCharacter q p • (P * Q) := by
    simp only [Q,P,mbqcMeasuredCharacterGauge,← Matrix.mul_kronecker_mul,Matrix.one_mul,
      cvqcPrivate6_wordPauli_commute q p,Matrix.smul_kronecker]
  rw [h,Matrix.smul_mul,Matrix.mul_assoc,mul_eq_one_comm.mp (mbqcMeasuredCharacterGauge_isometry (A := A) q),Matrix.mul_one]

private theorem cvqcPrivate6_retainedPaddedBranch_eq_gaugedRead {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (cvqcPrivate6_W × B) (cvqcPrivate6_W × A) ℂ) (d : cvqcPrivate6_W) (p : cvqcPrivate6_W × cvqcPrivate6_W) :
    retainedPaddedBranch M d p =
      (M * mbqcMeasuredCharacterGauge p).submatrix (fun j => (d+p.1,j)) id := by
  have hEntry (r : cvqcPrivate6_W × B) (j : cvqcPrivate6_W × A) :
      (M * mbqcMeasuredCharacterGauge (A := A) p) r j =
        M r (j.1+p.1,j.2) * PauliBinary.sign (p.2 ⬝ᵥ j.1) := by
    rw [Matrix.mul_apply,Fintype.sum_prod_type]
    simp only [mbqcMeasuredCharacterGauge,Matrix.kroneckerMap_apply,cvqcPrivate6_wordPauli,Matrix.of_apply,Matrix.one_apply]
    rw [Finset.sum_eq_single (j.1+p.1)]
    · rw [Finset.sum_eq_single j.2]
      · simp only [if_true,mul_one]
      · intro b _ h
        simp only [h,if_false,mul_zero]
      · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
    · intro a _ h
      simp only [h,if_false,zero_mul,mul_zero,Finset.sum_const_zero]
    · simp only [Finset.mem_univ,not_true_eq_false,IsEmpty.forall_iff]
  ext i j
  exact (hEntry (d+p.1,i) j).symm

/-- At a fixed complete physical raw measurement, a consumed key
character can be moved to the two measured-word gauges without acting
on any live spectator. The original read index is identical. -/
theorem retainedPaddedBranch_absorbCharacter {A B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (cvqcPrivate6_W × B) (cvqcPrivate6_W × A) ℂ) (d : cvqcPrivate6_W) (p q : cvqcPrivate6_W × cvqcPrivate6_W) (P : Matrix A A ℂ) :
    let Q := mbqcMeasuredCharacterGauge (A := A) q
    let prior := (1 : Matrix cvqcPrivate6_W cvqcPrivate6_W ℂ) ⊗ₖ P
    padCharacter q p • (retainedPaddedBranch M d p * prior) =
      retainedPaddedBranch (M * Q) d p * prior * Qᴴ := by
  intro Q prior
  let select := fun j : B => (d+p.1,j)
  let D := mbqcMeasuredCharacterGauge (A := A) p
  have hComm : prior * Qᴴ = Qᴴ * prior := by
    simp only [prior,Q,mbqcMeasuredCharacterGauge,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul,Matrix.one_mul,Matrix.mul_one]
  rw [cvqcPrivate6_retainedPaddedBranch_eq_gaugedRead,cvqcPrivate6_retainedPaddedBranch_eq_gaugedRead,Matrix.mul_assoc,hComm,
    ← Matrix.mul_assoc]
  change padCharacter q p • ((M * D).submatrix select id * prior) =
    (((M * Q) * D).submatrix select id * Qᴴ) * prior
  have hSub : (((M*Q)*D).submatrix select id) * Qᴴ =
      ((((M*Q)*D)*Qᴴ).submatrix select id) :=
    by simpa only [Matrix.submatrix_id_id] using
      (Matrix.submatrix_mul ((M*Q)*D) Qᴴ select id id Function.bijective_id).symm
  rw [hSub,Matrix.mul_assoc M Q D,Matrix.mul_assoc M (Q*D) Qᴴ,cvqcPrivate6_mbqcMeasuredCharacterGauge_conjugates q p,
    Matrix.mul_smul,Matrix.submatrix_smul]
  change padCharacter q p • ((M*D).submatrix select id * prior) =
    (padCharacter q p • (M*D).submatrix select id) * prior
  rw [Matrix.smul_mul]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCharacterKeys


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate7_W := Fin 1 → ZMod 2

/-- Original equatorial and binary Fourier coordinates on one live
source pad. The binary coordinate includes signs transferred by CZ. -/
abbrev MBQCOriginalKeyCharacter := ZMod 8 × ZMod 2

/-- Evaluate a carried source character on the exact original long pad. -/
def mbqcOriginalKeyCharacter (χ : MBQCOriginalKeyCharacter) (key : Key) : ℂ :=
  equatorCharacter χ.1 (equatorPadExponent key.1 key.2) * PauliBinary.sign (χ.2 * key.1)

/-- CZ carries the equatorial characters to the two original updated
long pads and adds their parity to the neighboring binary coordinates. -/
def mbqcOriginalCZCharacter (left right : MBQCOriginalKeyCharacter) :
    MBQCOriginalKeyCharacter × MBQCOriginalKeyCharacter :=
  ((left.1,left.2+equatorParity right.1),(right.1,right.2+equatorParity left.1))

theorem mbqcOriginalKeyCharacter_CZ (χ τ : MBQCOriginalKeyCharacter) (a b : Key) :
    let keys := mbqcCZKeys a b
    let chars := mbqcOriginalCZCharacter χ τ
    mbqcOriginalKeyCharacter χ a * mbqcOriginalKeyCharacter τ b =
      mbqcOriginalKeyCharacter chars.1 keys.1 * mbqcOriginalKeyCharacter chars.2 keys.2 := by
  obtain ⟨x,t⟩ := a
  obtain ⟨y,u⟩ := b
  obtain ⟨ν,ξ⟩ := χ
  obtain ⟨μ,ζ⟩ := τ
  change _ = mbqcOriginalKeyCharacter (ν,ξ+equatorParity μ) (x,t+4*(y.val : ZMod 8)) *
    mbqcOriginalKeyCharacter (μ,ζ+equatorParity ν) (y,u+4*(x.val : ZMod 8))
  unfold mbqcOriginalKeyCharacter
  simp only [add_mul,PauliBinary.sign_add]
  nth_rw 1 [equatorCharacter_CZ_update ν t x y,equatorCharacter_CZ_update μ u y x]
  ring

private theorem cvqcPrivate7_teleportCharacter_feedback (χ : MBQCOriginalKeyCharacter) (k : Key) (d : ZMod 2) :
    mbqcOriginalKeyCharacter χ k =
      mbqcOriginalKeyCharacter χ (teleportOutputKeyEquiv d k) * PauliBinary.sign (χ.2*d) := by
  obtain ⟨x,t⟩ := k
  let next := teleportOutputKeyEquiv d (x,t)
  have hExp : equatorPadExponent next.1 next.2 = equatorPadExponent x t :=
    teleportOutputKeyEquiv_preserves_equatorExponent d x t
  have hx : x = next.1+d := by
    change x = (x+d)+d
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold mbqcOriginalKeyCharacter
  rw [hExp]
  have hSign : PauliBinary.sign (χ.2*x) = PauliBinary.sign (χ.2*next.1) * PauliBinary.sign (χ.2*d) := by
    rw [hx,mul_add,PauliBinary.sign_add]
  rw [hSign,mul_assoc]

private def cvqcPrivate7_usesFeedback : MBQCHorizontalMode → Bool
  | .real _ => true
  | .trap _ => false

/-- The private scalar from transporting the binary character through
actual real teleportation feedback, or through a trap without feedback. -/
def mbqcOriginalCharacterFeedback (mode : MBQCHorizontalMode) (χ : MBQCOriginalKeyCharacter) (d : cvqcPrivate7_W) : ℂ :=
  if cvqcPrivate7_usesFeedback mode then PauliBinary.sign (χ.2 * d 0) else 1

/-- At the original horizontal read, the removed key contributes one
public character and two bounded angle components. The fixed measured
Pauli bits and copied strict decoder bit are retained explicitly while
the surviving character uses exactly the original next long key. -/
theorem mbqcOriginalHorizontalOpening_character (mode : MBQCHorizontalMode) (δ : ZMod 8)
    (new : Key) (p : cvqcPrivate7_W × cvqcPrivate7_W) (d : cvqcPrivate7_W) (χ τ : MBQCOriginalKeyCharacter) :
    let o := mbqcOriginalHorizontalOpening mode δ new p d
    let chars := mbqcOriginalCZCharacter χ τ
    let outer := equatorCharacter χ.1 (-δ)
    let branch (b : Bool) := angleComponent χ.1 mode.angle b *
      PauliBinary.sign ((chars.1.2 + if b then 1 else 0) * p.2 0)
    mbqcOriginalKeyCharacter χ o.left * mbqcOriginalKeyCharacter τ o.right =
      mbqcOriginalKeyCharacter chars.2 new * (outer * PauliBinary.sign (equatorParity χ.1 * p.1 0)) *
        mbqcOriginalCharacterFeedback mode chars.2 d * ∑ b : Bool, branch b := by
  intro o chars outer branch
  let keys := mbqcCZKeys o.left o.right
  let mask : ZMod 2 := o.mask.toNat
  obtain ⟨hSend,hPads,hRaw,hResult⟩ := mbqcOriginalHorizontalOpening_data mode δ new p d
  have hX : keys.1.1 = p.2 0 := congrFun (congrArg Prod.snd hPads) 0
  have hm : mask = p.1 0 := congrFun (congrArg Prod.fst hPads) 0
  have hδ : teleportInstruction mode.angle keys.1.1 keys.1.2 mask = δ := hSend
  have hDecode : decodedTeleportBit o.raw mask = d 0 := by
    have hUnmask : ∀ (a : Bool) (k : ZMod 2), decodedTeleportBit a k = (a.toNat : ZMod 2)+k := by decide
    rw [hUnmask,hRaw,hm,Pi.add_apply]
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  have hNext : (if cvqcPrivate7_usesFeedback mode then teleportOutputKeyEquiv (d 0) keys.2 else keys.2) = new := by
    have h := congrArg Prod.fst hResult
    cases mode with
    | real γ =>
      change teleportOutputKeyEquiv (decodedTeleportBit o.raw mask) keys.2 = new at h
      rw [hDecode] at h
      exact h
    | trap checked => exact h
  have hRight : mbqcOriginalKeyCharacter chars.2 keys.2 =
      mbqcOriginalKeyCharacter chars.2 new * mbqcOriginalCharacterFeedback mode chars.2 d := by
    unfold mbqcOriginalCharacterFeedback
    cases hMode : mode with
    | real γ =>
      have hEq : teleportOutputKeyEquiv (d 0) keys.2 = new := by
        simpa only [hMode,cvqcPrivate7_usesFeedback,if_true] using hNext
      rw [cvqcPrivate7_teleportCharacter_feedback chars.2 keys.2 (d 0),hEq]
      rfl
    | trap checked =>
      have hEq : keys.2 = new := by
        simpa only [hMode,cvqcPrivate7_usesFeedback,Bool.false_eq_true,if_false] using hNext
      rw [hEq]
      simp only [cvqcPrivate7_usesFeedback,Bool.false_eq_true,if_false,mul_one]
  have hLeft : mbqcOriginalKeyCharacter chars.1 keys.1 =
      (outer * PauliBinary.sign (equatorParity χ.1 * p.1 0)) * ∑ b : Bool, branch b := by
    unfold mbqcOriginalKeyCharacter
    change equatorCharacter χ.1 (equatorPadExponent keys.1.1 keys.1.2) * PauliBinary.sign (chars.1.2 * keys.1.1) = _
    rw [equatorCharacter_measurement χ.1 mode.angle keys.1.2 keys.1.1 mask,hδ,hm,hX]
    unfold branch outer
    simp only [Fintype.sum_bool,Bool.false_eq_true,if_false,if_true,add_mul,zero_mul,one_mul,PauliBinary.sign_add,PauliBinary.sign_zero,mul_one]
    ring
  rw [mbqcOriginalKeyCharacter_CZ χ τ o.left o.right]
  change mbqcOriginalKeyCharacter chars.1 keys.1 * mbqcOriginalKeyCharacter chars.2 keys.2 = _
  rw [hLeft,hRight]
  ring

/-- The surviving original terminal coordinate has only a public
correction character and a binary character of its actual terminal pad. -/
theorem mbqcOriginalKeyCharacter_terminal (χ : MBQCOriginalKeyCharacter) (x : ZMod 2) (t : ZMod 8) :
    mbqcOriginalKeyCharacter χ (x,t) = equatorCharacter χ.1 (-(downgradeCommand x t).val) *
      PauliBinary.sign (χ.2*x + equatorParity χ.1 * downgradePhase x t) := by
  unfold mbqcOriginalKeyCharacter
  rw [equatorCharacter_downgrade,PauliBinary.sign_add]
  ring

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealPauliRecord


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker

noncomputable section

/-- The real local teleported branch with the isolated measured-register
Pauli, followed by the original decoded-outcome X correction. -/
def realTeleportPauliRecord (γ : ZMod 8) (flip sign : Bool) (ψ : Bool → ℂ) : Bool × Bool → ℂ :=
  let before := (((hadamard * gateT ^ γ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
    (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2)
  let measured := (TrapCopy.measuredTrapPauli flip sign ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ before
  fun p => measured (p.1,xor p.2 p.1)

/-- The measured X component gives the surviving plaintext X fault. The Z
component is entirely a scalar on the decoded record and is retained in
cross terms. -/
theorem realTeleportPauliRecord_factor (γ : ZMod 8) (flip sign : Bool) (ψ : Bool → ℂ) (d b : Bool) :
    realTeleportPauliRecord γ flip sign ψ (d,b) =
      ((if sign && xor d flip then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) *
        ((pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) *ᵥ ψ) b := by
  unfold realTeleportPauliRecord
  rw [TrapCopy.measuredTrapPauli_mulVec, teleport_before_measurement]
  let U := hadamard * gateT ^ γ.val
  let w := U *ᵥ ψ
  have hX (b : Bool) : ((pauliX * U) *ᵥ ψ) b = w (!b) := by
    rw [← Matrix.mulVec_mulVec]
    cases b <;> simp [w, Matrix.mulVec, dotProduct, pauliX]
  change (if sign && xor d flip then (-1 : ℂ) else 1) *
      ((Real.sqrt 2 : ℂ)⁻¹ * ((pauliX ^ (xor d flip).toNat * U) *ᵥ ψ) (xor b d)) = _
  cases flip <;> cases d <;> cases b <;>
    simp [U, w, hX]

/-- Through arbitrary entangled spectator fibers the benign measured
Pauli leaves exactly the intended logical gate and a common private-record
scalar. -/
theorem realTeleportPauliRecord_noFlip_with_reference {R : Type*}
    (γ : ZMod 8) (sign : Bool) (ψ : Bool × R → ℂ) (d b : Bool) (r : R) :
    realTeleportPauliRecord γ false sign (fun u => ψ (u,r)) (d,b) =
      ((if sign && d then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹) *
        ((hadamard * gateT ^ γ.val) *ᵥ fun u => ψ (u,r)) b := by
  simpa using realTeleportPauliRecord_factor γ false sign (fun u => ψ (u,r)) d b

/-- For a common measured Pauli, forgetting the private decoded result
leaves the exact coherent logical gate with its isolated X fault. The
input vectors on both sides may be independently entangled with the
remaining live register. -/
theorem realTeleportPauliRecord_cross_marginal {R : Type*}
    (γ : ZMod 8) (flip sign : Bool) (ψ φ : Bool × R → ℂ) :
    let L (a : Bool × R) := ((pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) *ᵥ fun b => ψ (b,a.2)) a.1
    let K (a : Bool × R) := ((pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) *ᵥ fun b => φ (b,a.2)) a.1
    let u (p : Bool × (Bool × R)) := realTeleportPauliRecord γ flip sign (fun b => ψ (b,p.2.2)) (p.1,p.2.1)
    let v (p : Bool × (Bool × R)) := realTeleportPauliRecord γ flip sign (fun b => φ (b,p.2.2)) (p.1,p.2.1)
    traceExtracted (Matrix.vecMulVec u (star v)) = Matrix.vecMulVec L (star K) := by
  intro L K u v
  let scale (d : Bool) : ℂ := (if sign && xor d flip then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹
  have hU (d : Bool) (p : Bool × R) : u (d,p) = scale d * L p := realTeleportPauliRecord_factor _ _ _ _ _ _
  have hV (d : Bool) (p : Bool × R) : v (d,p) = scale d * K p := realTeleportPauliRecord_factor _ _ _ _ _ _
  have hHalf (d : Bool) : scale d * star (scale d) = (2 : ℂ)⁻¹ := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have hs : ‖scale d‖ = (Real.sqrt 2)⁻¹ := by
      simp only [scale,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
      split_ifs <;> simp
    rw [hs,inv_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
    norm_num
  ext a b
  simp only [traceExtracted,Matrix.of_apply,Matrix.vecMulVec_apply,Pi.star_apply,hU,hV,star_mul]
  have hTerm (d : Bool) : scale d * L a * (star (K b) * star (scale d)) = (2 : ℂ)⁻¹ * (L a * star (K b)) := by
    rw [← hHalf d]
    ring
  simp only [hTerm,Fintype.sum_bool]
  ring

/-- Read one decoded outcome in a live real-copy row, retaining the other
rows as arbitrary quantum spectators. -/
def realPauliRowResponse {rows : ℕ} (γ : ZMod 8) (flip sign decoded : Bool)
    (r : Fin rows) (ψ : QState rows) : QState rows :=
  fun x => realTeleportPauliRecord γ flip sign (fun b => ψ (Function.update x r b)) (decoded,x r)

/-- The decoded real-copy branch scalar has modulus `1/√2`, independently
of the state and of the chosen Pauli. -/
def realPauliRowScalar (flip sign decoded : Bool) : ℂ :=
  (if sign && xor decoded flip then (-1 : ℂ) else 1) * (Real.sqrt 2 : ℂ)⁻¹

theorem norm_realPauliRowScalar_sq (flip sign decoded : Bool) : ‖realPauliRowScalar flip sign decoded‖ ^ 2 = 1/2 := by
  have h : ‖realPauliRowScalar flip sign decoded‖ = (Real.sqrt 2)⁻¹ := by
    simp only [realPauliRowScalar,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
    split_ifs <;> simp
  rw [h,inv_pow,Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ)),one_div]

theorem realPauliRowResponse_factor {rows : ℕ} (γ : ZMod 8) (flip sign decoded : Bool)
    (r : Fin rows) (ψ : QState rows) :
    realPauliRowResponse γ flip sign decoded r ψ = realPauliRowScalar flip sign decoded •
      apply1 (pauliX ^ flip.toNat * (hadamard * gateT ^ γ.val)) r ψ := by
  funext x
  exact realTeleportPauliRecord_factor γ flip sign (fun b => ψ (Function.update x r b)) decoded (x r)

private theorem cvqcPrivate8_realPauliRowResponse_scale {rows : ℕ} (γ : ZMod 8) (flip sign decoded : Bool)
    (r : Fin rows) (c : ℂ) (ψ : QState rows) :
    realPauliRowResponse γ flip sign decoded r (c • ψ) = c • realPauliRowResponse γ flip sign decoded r ψ := by
  rw [realPauliRowResponse_factor,realPauliRowResponse_factor]
  funext x
  simp only [apply1,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

/-- All measured rows in their native chronological order produce one
common record scalar and carry the corresponding local corrected gates
on the live real-copy register. -/
theorem realPauliHorizontalSweep_factor {rows : ℕ} (rs : List (Fin rows)) (γ : Fin rows → ZMod 8)
    (flip sign decoded : Fin rows → Bool) (ψ : QState rows) :
    rs.foldl (fun u r => realPauliRowResponse (γ r) (flip r) (sign r) (decoded r) r u) ψ =
      (rs.map (fun r => realPauliRowScalar (flip r) (sign r) (decoded r))).prod •
        rs.foldl (fun u r => apply1 (pauliX ^ (flip r).toNat * (hadamard * gateT ^ (γ r).val)) r u) ψ := by
  have hScale (xs : List (Fin rows)) (c : ℂ) (u : QState rows) :
      xs.foldl (fun u r => realPauliRowResponse (γ r) (flip r) (sign r) (decoded r) r u) (c • u) =
        c • xs.foldl (fun u r => realPauliRowResponse (γ r) (flip r) (sign r) (decoded r) r u) u := by
    induction xs generalizing u with
    | nil => rfl
    | cons r xs ih => simp only [List.foldl_cons,cvqcPrivate8_realPauliRowResponse_scale,ih]
  induction rs generalizing ψ with
  | nil => simp
  | cons r rs ih =>
    simp only [List.foldl_cons,List.map_cons,List.prod_cons,realPauliRowResponse_factor (γ r) (flip r) (sign r) (decoded r) r ψ]
    rw [hScale,ih,smul_smul]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedObserverFactor


set_option autoImplicit false

namespace QSampVerif

open scoped Classical

/-- A common linear observer exists on the retained labels whenever
all admitted originals with the same label have the same effect. Rows
of zero density make no contribution to this observation. -/
theorem mbqcOriginalSelectedObserver_factor {F I A X Y H : Type*} [Semiring F]
    [AddCommMonoid X] [Module F X] [AddCommMonoid Y] [Module F Y]
    (admitted : I → Prop) (label : I → A) (read : I → X →ₗ[F] Y) (state : I → H → X)
    (agree : ∀ i j, admitted i → admitted j → label i = label j → read i = read j)
    (cancel : ∀ i, ¬ admitted i → ∀ h, state i h = 0) :
    ∃ observer : A → X →ₗ[F] Y,
      (∀ a, observer a = 0 ∨ ∃ i, admitted i ∧ label i = a ∧ observer a = read i) ∧
      ∀ i h, read i (state i h) = observer (label i) (state i h) := by
  let observer (a : A) : X →ₗ[F] Y := if h : ∃ i, admitted i ∧ label i = a then read h.choose else 0
  refine ⟨observer,?_,?_⟩
  · intro a
    unfold observer
    split
    · rename_i h
      exact Or.inr ⟨h.choose,h.choose_spec.1,h.choose_spec.2,rfl⟩
    · exact Or.inl rfl
  · intro i a
    by_cases hi : admitted i
    · have h : ∃ j, admitted j ∧ label j = label i := ⟨i,hi,rfl⟩
      unfold observer
      rw [dif_pos h,agree i h.choose hi h.choose_spec.1 h.choose_spec.2.symm]
    · rw [cancel i hi a,map_zero,map_zero]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGraphRecordedCrossBound


set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 11500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation
open scoped Matrix Classical

noncomputable section

/-- The weighted average of the literal record readers,
with each secret's original private record type retained. -/
def graphRecordedTensorAverage {Θ I Q O Z : Type*} [Fintype Θ] {R : Θ → I → Type*}
    (w : Θ → ℝ)
    (read : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ))) :
    ((θ : Θ) → Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ) →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)) :=
  ∑ θ, (w θ : ℂ) • (read θ).comp (LinearMap.proj θ)

theorem graphRecordedTensorAverage_apply {Θ I Q O Z : Type*} [Fintype Θ] {R : Θ → I → Type*}
    (w : Θ → ℝ)
    (read : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)))
    (X : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ) (Y : Matrix (O × Q) (O × Q) ℂ) :
    graphRecordedTensorAverage w read X Y = ∑ θ, (w θ : ℂ) • read θ (X θ) Y := by
  simp only [graphRecordedTensorAverage,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.comp_apply,LinearMap.proj_apply]

/-- The normalized original all-live ciphertext reference, after
attaching the fixed spectator. -/
def graphEffectiveCipherMass {Q O : Type*} [Fintype Q] [Fintype O] (G : Matrix O Q ℂ) : ℝ :=
  (Fintype.card Q : ℝ)⁻¹ * bornWeight (ciphertextCoefficients G)

/-- The effective ciphertext has precisely the original normalized
live reference after the fixed spectator is attached. -/
theorem graphEffectiveCipherMass_attach {Q O S : Type*} [Fintype Q] [DecidableEq Q] [Fintype O] [Fintype S]
    (G : Matrix O (Q × S) ℂ) (η : S → ℂ) :
    graphEffectiveCipherMass (G * ciphertextAuxAttach Q η) =
      refMass (liveReference Q (Matrix.vecMulVec η (star η))) G := by
  have h := ciphertextCoefficients_aux_reference G η
  dsimp only at h
  rw [bornWeight_scaleSqrt _ (by positivity)] at h
  simpa only [graphEffectiveCipherMass,liveReference,Complex.ofReal_inv,Complex.ofReal_natCast] using h

private theorem cvqcPrivate10_coefficientCol_refMass {Q O : Type*} [Fintype Q] [Fintype O] (G : Matrix O Q ℂ) :
    refMass (1 : Matrix Unit Unit ℂ) (Matrix.replicateCol Unit (ciphertextCoefficients G)) =
      bornWeight (ciphertextCoefficients G) := by
  let u : Unit → ℂ := fun _ => 1
  have hU : Matrix.vecMulVec u (star u) = 1 := by
    ext ⟨⟩ ⟨⟩
    simp [u,Matrix.vecMulVec_apply]
  rw [← hU,refMass_ket]
  simp [u,bornWeight,Matrix.mulVec,dotProduct]

private theorem cvqcPrivate10_coefficientCol_cross {Q O : Type*} (G H : Matrix O Q ℂ) :
    Matrix.replicateCol Unit (ciphertextCoefficients G) * (Matrix.replicateCol Unit (ciphertextCoefficients H))ᴴ =
      Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H)) := by
  ext a b
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,Fintype.sum_unique,Matrix.replicateCol_apply,
    Matrix.vecMulVec_apply,Pi.star_apply]

/-- Apply the original source cross-term estimate to the shared raw
ciphertext row and the two bounded private copy products. It suffices
to bound the actual positive polarized rows on the same low event. -/
theorem graphRecordedTensorAverage_cross_le {Θ I Q O Z : Type*} [Fintype Θ] [Fintype I] [Fintype Q] [Fintype O]
    [Fintype Z] [DecidableEq I] {R : Θ → I → Type*} [∀ θ i, Fintype (R θ i)]
    (w : Θ → ℝ)
    (read : ∀ θ, Matrix (∀ i, R θ i) (∀ i, R θ i) ℂ →ₗ[ℂ] (Matrix (O × Q) (O × Q) ℂ →ₗ[ℂ] (Z → ℂ)))
    (S U : Finset I) (d : ℕ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ θ : Θ, ∀ i, EuclideanSpace ℂ (R θ i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (G H : Matrix O Q ℂ) (target : Z → ℂ) (ε : ℝ) (hε : 0 ≤ ε) :
    let T := graphRecordedTensorAverage w read
    (∀ (phase : (S ∪ U : Finset I) → Fin 4) (N : Matrix O Q ℂ),
      let u (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) phase
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ))
        (Matrix.vecMulVec (ciphertextCoefficients N) (star (ciphertextCoefficients N))))) ≤
          2 * ε * graphEffectiveCipherMass N) →
    acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (a θ) (b θ))
      (Matrix.vecMulVec (ciphertextCoefficients G) (star (ciphertextCoefficients H))))) ≤
        4 * 16 ^ d * ε * Real.sqrt (graphEffectiveCipherMass G * graphEffectiveCipherMass H) := by
  intro T hPositive
  let D : ℝ := (Fintype.card Q : ℝ)⁻¹
  have hD : 0 ≤ D := by positivity
  let F : Matrix Unit Unit ℂ := 1
  let K (N : Matrix O Q ℂ) := Matrix.replicateCol Unit (ciphertextCoefficients N)
  have hF : Fᴴ * F = 1 := by simp [F]
  have hIdentity : Fᴴ * F * F = 1 := by simp [F]
  have hPolar : ∀ (phase : (S ∪ U : Finset I) → Fin 4) (M : Matrix (O × Q) Unit ℂ),
      let u (θ : Θ) := copywisePolarizedVector (S ∪ U) (a θ) (b θ) phase
      acceptedL1 (centerAccepted target (T (fun θ => copywiseOuterProduct (u θ) (u θ)) (M * (Fᴴ * F * F) * Mᴴ))) ≤
        2 * (ε * D) * refMass (Fᴴ * F) M := by
    intro phase M u
    let N : Matrix O Q ℂ := Matrix.of fun o q => M (o,q) ()
    have hM : M = K N := by ext ⟨o,q⟩ ⟨⟩; rfl
    rw [hM,hIdentity,hF,Matrix.mul_one,cvqcPrivate10_coefficientCol_cross,cvqcPrivate10_coefficientCol_refMass]
    exact (hPositive phase N).trans (le_of_eq (by unfold graphEffectiveCipherMass D; ring))
  have h := acceptedPreparationCross_dependentCopies_le S U d hS hU a b ha hb hAgree F F (K G) (K H) target T
    (ε*D) (mul_nonneg hε hD) hPolar
  rw [hIdentity,hF,Matrix.mul_one,cvqcPrivate10_coefficientCol_cross,cvqcPrivate10_coefficientCol_refMass,cvqcPrivate10_coefficientCol_refMass] at h
  convert h using 1
  have hMass : Real.sqrt (graphEffectiveCipherMass G * graphEffectiveCipherMass H) =
      D * Real.sqrt (bornWeight (ciphertextCoefficients G) * bornWeight (ciphertextCoefficients H)) := by
    change Real.sqrt ((D * _) * (D * _)) = _
    rw [show (D * bornWeight (ciphertextCoefficients G)) * (D * bornWeight (ciphertextCoefficients H)) =
      D^2 * (bornWeight (ciphertextCoefficients G) * bornWeight (ciphertextCoefficients H)) by ring,
      Real.sqrt_mul (sq_nonneg D),Real.sqrt_sq hD]
  rw [hMass]
  ring

end

end QSampVerif

end


