-- Prove2me | Definitions.hex_cb.hex_1d.Def_CVQC_GraphState_6b7063d1db
-- name    : CVQC_GraphState_6b7063d1db
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:01:48.779119+00:00
-- url     : https://prove2.me/theorems/cb1dc4b9-dd62-5585-80be-0eaa71442abd
-- title:
--   MBQC Original Path
-- statement:
--   - **MBQC Original Path.** The original private measured label is either empty or precisely one binary Pauli pair at a horizontal command.
--   - **MBQC Direct Horizontal Accepted.** The factored real or trap measurement sends the actual raw reply to the same continuation, with the measured Pauli label kept private.
--   - **MBQC Original Horizontal Pair Pads.** The old survivor pad on the original successor wire before the horizontal read and the actual controller's feedback update.
--   - **MBQC Original Key Cut.** Reindex the entire original live MBQC pad table across a horizontal cut. The surviving pad table, public angle, measured-pad label and decoded bit are complete independent coordinates of the old keys, mask and projected raw reply, with all untouched pads carried identically.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalPath](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalPath.lean), [Lem_QSampVerif_NativeMBQCDirectHorizontalAccepted](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCDirectHorizontalAccepted.lean), [Lem_QSampVerif_NativeMBQCOriginalHorizontalPairPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalHorizontalPairPads.lean), [Lem_QSampVerif_NativeMBQCOriginalKeyCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalKeyCut.lean), [Lem_QSampVerif_NativeMBQCOriginalCopyKeyTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyKeyTape.lean), [Lem_QSampVerif_NativeMBQCOriginalClearRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalClearRows.lean), [Lem_QSampVerif_NativeMBQCOriginalDeferredPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalDeferredPads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalPath.lean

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

import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d
import Definitions.hex_cb.hex_fd.Def_CVQC_Authentication_f32d006b1a
import Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd
import Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalPath


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7700

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity CCZInjection
open scoped Matrix

namespace NativeMBQCReferenceLayout

/-- The original private measured label is either empty or precisely one
binary Pauli pair at a horizontal command. -/
def measuredWidth {A B : Type*} : NativeMBQCReferenceLayout A B → ℕ
  | .raw _ => 0
  | .measured _ => 1

/-- Empty raw-only labels and horizontal one-bit labels inhabit the
same chronological pad-history representation. -/
def labelWordEquiv {A B : Type*} (L : NativeMBQCReferenceLayout A B) :
    L.Label ≃ NativeMeasuredWord L.measuredWidth × NativeMeasuredWord L.measuredWidth :=
  match L with
  | .raw _ => ⟨fun _ => (Fin.elim0,Fin.elim0),fun _ => (),fun _ => rfl,
      fun _ => Prod.ext (funext fun i => i.elim0) (funext fun i => i.elim0)⟩
  | .measured _ => Equiv.refl _

end NativeMBQCReferenceLayout

/-- Reindex complete raw and Pauli records of the literal MBQC chronology.
Each physical raw word stays in its original prover reply type. -/
def nativeMBQCInterleavedPauliHistory {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k ≃
      NativePacketPauliHistory (fun j => (layout j).measuredWidth) step k
  | 0 => Equiv.refl _
  | k+1 => (nativeMBQCInterleavedPauliHistory step layout k).prodCongr
      (((layout k).labelWordEquiv.prodCongr (Equiv.refl _)).trans (Equiv.prodComm _ _))

/-- The chronological MBQC and native prover path models give exactly
the same classical transcript. Internal labels are invisible to the
adaptive controller. -/
theorem nativeMBQCInterleavedPauliHistory_transcript {n : ℕ} {D : ℕ → Type*} (step : ℕ → RoundStep n)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (initial : Transcript)
    (k : ℕ) (path : NativeMBQCInterleavedHistory step layout k) :
    nativeMBQCInterleavedTranscript step layout next initial k path =
      nativePacketPauliTranscript (fun j => (layout j).measuredWidth) step next initial k
        (nativeMBQCInterleavedPauliHistory step layout k path) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨past,q,raw⟩ := path
    change nativeMBQCInterleavedTranscript step layout next initial (k+1) (past,q,raw) =
      nativePacketPauliTranscript (fun j => (layout j).measuredWidth) step next initial (k+1)
        (nativeMBQCInterleavedPauliHistory step layout k past,raw,(layout k).labelWordEquiv q)
    rw [nativeMBQCInterleavedTranscript,nativePacketPauliTranscript,ih past]

/-- The original MBQC Pauli history is exactly a native prover path and
its private measured tape, including genuinely omitted prover steps. -/
def nativeMBQCOriginalProverPathEquiv {D : ℕ → Type*} (P : Prover) (start : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (k : ℕ) :
    (Path P start k × FutureUseMasks (fun j => (layout j).measuredWidth) 0 k) ≃
      NativeMBQCInterleavedHistory (fun j => nativePacketProverStep P (start+j)) layout k :=
  (nativePacketProverPauliPathEquiv P (fun j => (layout j).measuredWidth) start k).trans
    (nativeMBQCInterleavedPauliHistory (fun j => nativePacketProverStep P (start+j)) layout k).symm

/-- Every chart-free MBQC history replays the exact original submitted
messages and complete raw replies on its physical prover path. -/
theorem nativeMBQCOriginalProverPathEquiv_transcript {D : ℕ → Type*} (P : Prover) (start : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (initial : Transcript)
    (k : ℕ) (raw : Path P start k) (q : FutureUseMasks (fun j => (layout j).measuredWidth) 0 k) :
    nativeMBQCInterleavedTranscript (fun j => nativePacketProverStep P (start+j)) layout next initial k
      (nativeMBQCOriginalProverPathEquiv P start layout k (raw,q)) =
      initial ++ (adaptiveRecords P next start k raw initial).map Prod.snd := by
  rw [nativeMBQCInterleavedPauliHistory_transcript]
  rw [nativeMBQCOriginalProverPathEquiv,Equiv.trans_apply,Equiv.apply_symm_apply]
  exact nativePacketProverPauliPathEquiv_transcript P (fun j => (layout j).measuredWidth) start k next initial raw q

/-- Native MBQC can use the original optional step with its unique empty
report. The same accepted-output formula covers submitted measurements,
unmeasured replies and omitted prover rounds. -/
theorem nativeMBQCOriginalRawCore {O : Type*} [DecidableEq O] (P : Prover) (start rounds : ℕ)
    (history : Transcript) (send : Transcript → Str) (finish : Transcript → Option O)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let s := nativePacketProverStep P start
    let msg := send history
    nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
      ∑ a : Qubits s.outW.length, let A := answerOperator s msg a
        nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o := by
  intro s msg
  classical
  let Goal (t : RoundStep P.n) : Prop :=
    nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
      ∑ a : Qubits t.outW.length, let A := answerOperator t msg a
        nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o
  change Goal s
  cases h : P.steps[start]? with
  | some step =>
    have hStep : s = step := by simp [s,nativePacketProverStep,h]
    have hh : Goal step := nativeAcceptedOutput_measuredRawCore P send finish start rounds history step h ρ o
    exact hStep.symm ▸ hh
  | none =>
    let idle : RoundStep P.n := ⟨[],[],[]⟩
    have hIdle : s = idle := by simp [s,nativePacketProverStep,h,idle]
    refine hIdle.symm ▸ (show Goal idle from ?_)
    unfold Goal
    have hIdentity (a : Qubits idle.outW.length) : answerOperator idle msg a = 1 := by
      apply Matrix.mulVec_injective
      funext ψ
      rw [answerOperator_apply,Matrix.one_mulVec]
      funext y
      simp [idle,project,loadX,runLayered,xmask]
    have hWord (a : Qubits idle.outW.length) : List.ofFn a = [] := List.ofFn_zero
    let _ : Unique (Qubits idle.outW.length) := inferInstanceAs (Unique (Fin 0 → Bool))
    simp only [hIdentity,hWord,Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one,Fintype.sum_unique]
    change (adaptiveEffect P send (fun z => decide (finish z = some o)) start (rounds+1) history * ρ).trace = _
    rw [adaptiveEffect,h]
    rfl

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCDirectHorizontalAccepted


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate2_W := Fin 1 → ZMod 2

/-- The factored real or trap measurement sends the actual raw reply to
the same continuation, with the measured Pauli label kept private. -/
def factoredHorizontalDirectAcceptedCross {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key)
    (K L : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : cvqcPrivate2_W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    O → ℂ :=
  let chart := nativeMBQCMeasuredChart R
  let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
  let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
  let msg := List.ofFn (phaseBits δ)
  let S := padXT key.1 key.2 ⊗ₖ rest
  let pass (d : cvqcPrivate2_W) : Bool := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
  let localPart (F : cvqcPrivate2_W × (Bool × R) → ℂ) (q : cvqcPrivate2_W × cvqcPrivate2_W) :=
    let input := U *ᵥ F
    decodedCopyVector pass (match mode with
      | .real _ => teleportCopyBranch q input
      | .trap _ => TrapCopy.trapDecodedPauliBranch q input)
  ∑ a : Qubits s.outW.length, ∑ q : cvqcPrivate2_W × cvqcPrivate2_W,
    nativeAcceptedOutput P (next key) (output key) start rounds (history ++ [(msg,List.ofFn a)])
      ((nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (K * V) a q * S) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (L * V) a q * S)ᴴ)

private theorem cvqcPrivate2_reindexedHorizontalDirectAcceptedCross {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key)
    (K L : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : cvqcPrivate2_W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    (Fintype.card (cvqcPrivate2_W × cvqcPrivate2_W) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate2_W × cvqcPrivate2_W, ∑ d : cvqcPrivate2_W, originalHorizontalAcceptedCross P s cap mode
        (mbqcOriginalHorizontalOpening mode δ key p d) K L rest ψ φ history start rounds next output) =
      factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history start rounds next output := by
  let chart := nativeMBQCMeasuredChart R
  let msg := List.ofFn (phaseBits δ)
  let pass (d : cvqcPrivate2_W) : Bool := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
  let accept (a : Qubits s.outW.length) := nativeAcceptedOutput P (next key) (output key) start rounds
    (history ++ [(msg,List.ofFn a)])
  let original (M : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (a : Qubits s.outW.length) (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) :=
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
    (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0) * old
  let term (a : Qubits s.outW.length) (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) :=
    accept a (Matrix.vecMulVec (original K a p d *ᵥ ψ) (star (original L a p d *ᵥ φ)))
  have hOriginal (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) :
      originalHorizontalAcceptedCross P s cap mode (mbqcOriginalHorizontalOpening mode δ key p d)
        K L rest ψ φ history start rounds next output =
        if pass d then ∑ a, term a p d else 0 := by
    have h := mbqcOriginalHorizontalOpening_data mode δ key p d
    unfold originalHorizontalAcceptedCross
    dsimp only
    rw [h.1,h.2.2.2]
    rfl
  have hSwap (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) : (if pass d then ∑ a, term a p d else 0) =
      ∑ a, if pass d then term a p d else 0 := by
    cases pass d <;> simp
  simp_rw [hOriginal,hSwap]
  have hReorder :
      (∑ p : cvqcPrivate2_W × cvqcPrivate2_W, ∑ d : cvqcPrivate2_W, ∑ a : Qubits s.outW.length, if pass d then term a p d else 0) =
        ∑ a : Qubits s.outW.length, ∑ p : cvqcPrivate2_W × cvqcPrivate2_W, ∑ d : cvqcPrivate2_W, if pass d then term a p d else 0 := by
    calc
      _ = ∑ p : cvqcPrivate2_W × cvqcPrivate2_W, ∑ a : Qubits s.outW.length, ∑ d : cvqcPrivate2_W, if pass d then term a p d else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hReorder, Finset.smul_sum]
  unfold factoredHorizontalDirectAcceptedCross
  dsimp only
  apply Finset.sum_congr rfl
  intro a _
  let I (M : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) :=
    nativeMBQCOriginalDirectHorizontalBranch s cap M a mode δ key p d rest
  have hBranch (M : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (p : cvqcPrivate2_W × cvqcPrivate2_W) (d : cvqcPrivate2_W) :
      original M a p d = I M p d := by
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
    have hRaw : ((fun _ : Fin 1 => (o.raw.toNat : ZMod 2)) = nativeMBQCDirectClippedWord cap a) ↔
        nativeMBQCClippedFirst cap a = o.raw := by
      unfold nativeMBQCDirectClippedWord
      exact ⟨fun h => (by decide : ∀ x y : Bool, (x.toNat : ZMod 2) = y.toNat → y = x) _ _ (congrFun h 0),
        fun h => by rw [h]⟩
    have hSelect : (nativeMBQCDirectRound s cap msg M a).submatrix
        (fun y => ((fun _ => (o.raw.toNat : ZMod 2)),y)) id =
        if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0 := by
      ext i j
      simp only [Matrix.submatrix_apply,id_eq,nativeMBQCDirectRound_apply,hRaw]
      split <;> rfl
    change _ * old = ((nativeMBQCDirectRound s cap msg M a) * old).submatrix _ id
    rw [Matrix.submatrix_mul _ old _ id id Function.bijective_id,Matrix.submatrix_id_id,hSelect]
  have h := nativeMBQCOriginalDirectHorizontal_twirl s cap K L a mode δ key rest ψ φ pass
  dsimp only at h
  have hA := congrArg (accept a) h
  simp only [map_smul,map_sum,Finset.sum_filter,apply_ite,map_zero] at hA
  simp only [term,hBranch]
  exact hA

/-- Averaging all original X/T pads and the verifier's mask gives the
uniform public-angle and updated-key average of the exact factored
accepted cross term. The raw reply itself is summed as part of its
physical instrument. -/
theorem nativeMBQCWholeDirectHorizontal_accepted {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : cvqcPrivate2_W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let f o := originalHorizontalAcceptedCross P s cap mode o K L rest ψ φ history start rounds next output
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool, ∑ raw : Bool, f ⟨left,right,mask,raw⟩) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history start rounds next output := by
  intro f
  rw [mbqcOriginalHorizontalOpening_sum]
  have h δ key := cvqcPrivate2_reindexedHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ
    history start rounds next output
  simp_rw [← h, ← Finset.smul_sum,smul_smul]
  congr 1
  have hCard : Fintype.card (cvqcPrivate2_W × cvqcPrivate2_W) = 4 := by decide
  rw [hCard]
  norm_num
private theorem cvqcPrivate2_nativeMBQCWholeDirectHorizontal_accepted_of_rawCore {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : cvqcPrivate2_W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O)
    (hRaw : ∀ (send : Transcript → Str) (finish : Transcript → Option O)
      (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O),
      let msg := send history
      nativeAcceptedOutput P send finish start (rounds+1) history ρ o =
        ∑ a : Qubits s.outW.length, let A := answerOperator s msg a
          nativeAcceptedOutput P send finish (start+1) rounds (history++[(msg,List.ofFn a)]) (A*ρ*Aᴴ) o) :
    let chart := nativeMBQCMeasuredChart R
    let old (left right : Key) := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ (left right : Key) := Matrix.vecMulVec ((K * old left right) *ᵥ ψ)
      (star ((L * old left right) *ᵥ φ))
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history (start+1) rounds next output := by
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
      exact (nativeMBQCOriginalHorizontal_accepted_of_rawCore P s cap mode left right mask K L rest ψ φ
        history start rounds next output hRaw).symm
    _ = _ := nativeMBQCWholeDirectHorizontal_accepted P s cap mode K L rest ψ φ history (start+1) rounds next output

/-- The original native execution averaged over the actual old pad keys
and verifier mask equals its factored public-command, updated-key, and
measured-Pauli history at this edge. -/
theorem nativeMBQCWholeDirectHorizontal_accepted_actual {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : cvqcPrivate2_W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ) (hStep : P.steps[start]? = some s)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let chart := nativeMBQCMeasuredChart R
    let old (left right : Key) := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ (left right : Key) := Matrix.vecMulVec ((K * old left right) *ᵥ ψ)
      (star ((L * old left right) *ᵥ φ))
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history (start+1) rounds next output :=
  cvqcPrivate2_nativeMBQCWholeDirectHorizontal_accepted_of_rawCore P s cap mode K L rest ψ φ history start rounds next output
    (fun send finish ρ o => nativeAcceptedOutput_measuredRawCore P send finish start rounds history s hStep ρ o)

/-- The original arbitrary prover may omit a physical round. Its unique
empty reply still gives the exact public-command and updated-key average. -/
theorem nativeMBQCWholeDirectHorizontal_accepted_originalProverStep {O R : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    (P : Prover) (cap : ℕ)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (cvqcPrivate2_W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : cvqcPrivate2_W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let s := nativePacketProverStep P start
    let chart := nativeMBQCMeasuredChart R
    let old (left right : Key) := ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) ⊗ₖ rest).submatrix chart chart
    let ρ (left right : Key) := Matrix.vecMulVec ((K * old left right) *ᵥ ψ)
      (star ((L * old left right) *ᵥ φ))
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ key K L rest ψ φ history (start+1) rounds next output :=
  cvqcPrivate2_nativeMBQCWholeDirectHorizontal_accepted_of_rawCore P (nativePacketProverStep P start) cap mode K L rest ψ φ
    history start rounds next output (nativeMBQCOriginalRawCore P start rounds history)

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPairPads


set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 9400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate3_Key := MBQCPadWord.Key
private abbrev cvqcPrivate3_Before (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev cvqcPrivate3_After (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1))

/-- The old survivor pad on the original successor wire before the
horizontal read and the actual controller's feedback update. -/
noncomputable def mbqcOriginalHorizontalRightKey {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : cvqcPrivate3_Before rows cols k → cvqcPrivate3_Key) : cvqcPrivate3_Key :=
  mbqcOriginalHorizontalSurvivorKeys h key (mbqcOriginalHorizontalRight h)

/-- The exact two endpoint pads and unchanged joint spectator matrix in
the physical chart used by the original native horizontal proof. -/
theorem mbqcOriginalPadBank_horizontalPair {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : cvqcPrivate3_Before rows cols k → cvqcPrivate3_Key)
    (M : Matrix S S ℂ) :
    let e := (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S))
    let l := key (mbqcOriginalHorizontalLeft h)
    let rKey := mbqcOriginalHorizontalRightKey h key
    let rest : Matrix (MBQCOriginalHorizontalRest h S) (MBQCOriginalHorizontalRest h S) ℂ :=
      mbqcOriginalPadBank (fun j => mbqcOriginalHorizontalSurvivorKeys h key j.val) M
    mbqcOriginalPadBank key M =
      ((padXT l.1 l.2 ⊗ₖ padXT rKey.1 rKey.2) ⊗ₖ rest).submatrix e e := by
  intro e l rKey rest
  have h0 := mbqcOriginalPadBank_horizontal h key M
  dsimp only at h0
  rw [h0]
  have h1 := mbqcOriginalPadBank_focus (mbqcOriginalHorizontalRight h) (mbqcOriginalHorizontalSurvivorKeys h key) M
  dsimp only at h1
  rw [h1]
  ext x y
  simp only [Matrix.submatrix_apply,Matrix.kroneckerMap_apply]
  exact (mul_assoc ..).symm

/-- Pull an original ciphertext matrix and pad action through a live
basis equivalence without changing their state in the prover's basis. -/
theorem mbqcPad_mulVec_pullback {D E O : Type*} [Fintype D] [Fintype E]
    (e : D ≃ E) (G : Matrix O D ℂ) (M : Matrix D D ℂ) (ψ : D → ℂ) :
    (G.submatrix id e.symm * M.submatrix e.symm e.symm) *ᵥ (ψ ∘ e.symm) = (G * M) *ᵥ ψ := by
  rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mulVec_equiv]
  have h : (ψ ∘ e.symm) ∘ e = ψ := funext (fun i => congrArg ψ (e.symm_apply_apply i))
  simp only [Equiv.symm_symm,h,Function.comp_id]

/-- Change the two endpoint keys in a fixed original live key table. -/
noncomputable def mbqcOriginalHorizontalOpeningKeys {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (prior : cvqcPrivate3_Before rows cols k → cvqcPrivate3_Key)
    (left right : cvqcPrivate3_Key) : cvqcPrivate3_Before rows cols k → cvqcPrivate3_Key :=
  Function.update (Function.update prior (mbqcOriginalHorizontalLeft h) left)
    ((mbqcOriginalHorizontalSurvivors h) (mbqcOriginalHorizontalRight h)).val right

/-- All three coordinate projections for the original independent
horizontal opening, including every untouched live pad. -/
theorem mbqcOriginalHorizontalOpeningKeys_projections {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (prior : cvqcPrivate3_Before rows cols k → cvqcPrivate3_Key)
    (left right : cvqcPrivate3_Key) :
    let key := mbqcOriginalHorizontalOpeningKeys h prior left right
    key (mbqcOriginalHorizontalLeft h) = left ∧ mbqcOriginalHorizontalRightKey h key = right ∧
      ∀ i : {v : cvqcPrivate3_After rows cols k // v ≠ mbqcOriginalHorizontalRight h},
        mbqcOriginalHorizontalSurvivorKeys h key i.val = mbqcOriginalHorizontalSurvivorKeys h prior i.val := by
  intro key
  let A := mbqcOriginalHorizontalSurvivors h
  let r' := mbqcOriginalHorizontalRight h
  let l := mbqcOriginalHorizontalLeft h
  have hL : ∀ i, (A i).val ≠ l := fun i e => (A i).property (congrArg Subtype.val e)
  have hR (i : {v : cvqcPrivate3_After rows cols k // v ≠ r'}) : (A i.val).val ≠ (A r').val :=
    fun e => i.property (A.injective (Subtype.ext e))
  refine ⟨?_,?_,?_⟩
  · change Function.update (Function.update prior l left) (A r').val right l = _
    rw [Function.update_of_ne (hL r').symm,Function.update_self]
  · change Function.update (Function.update prior l left) (A r').val right (A r').val = _
    rw [Function.update_self]
  · intro i
    change Function.update (Function.update prior l left) (A r').val right (A i.val).val = prior (A i.val).val
    rw [Function.update_of_ne (hR i),Function.update_of_ne (hL i.val)]

/-- Averaging one literal original horizontal round on the actual live
graph chart gives its exact native fixed-command Pauli expansion. The
matrix handed to the arbitrary prover contains every original ciphertext
and reference coordinate. -/
theorem nativeMBQCOriginalHorizontal_placed_accepted {O S : Type*} [DecidableEq O] [Fintype S] [DecidableEq S]
    {rows cols k r c : ℕ} (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c))
    (P : Prover) (cap : ℕ) (mode : MBQCHorizontalMode)
    (key : cvqcPrivate3_Key → cvqcPrivate3_Key → cvqcPrivate3_Before rows cols k → cvqcPrivate3_Key)
    (hLeft : ∀ l rKey, key l rKey (mbqcOriginalHorizontalLeft h) = l)
    (hRight : ∀ l rKey, mbqcOriginalHorizontalRightKey h (key l rKey) = rKey)
    (spectator : {i : cvqcPrivate3_After rows cols k // i ≠ mbqcOriginalHorizontalRight h} → cvqcPrivate3_Key)
    (hSpectator : ∀ l rKey i, mbqcOriginalHorizontalSurvivorKeys h (key l rKey) i.val = spectator i)
    (M : Matrix S S ℂ) (G H : Matrix (Qubits P.n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ψ φ : MBQCOriginalCopyBasis rows cols S k → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : cvqcPrivate3_Key → Transcript → Str) (output : cvqcPrivate3_Key → Transcript → Option O) :
    let R := MBQCOriginalHorizontalRest h S
    let _ : Fintype R := Fintype.ofFinite _
    let e := mbqcOriginalHorizontalInputChart h S
    let ξ (l rKey : cvqcPrivate3_Key) := mbqcOriginalPadBank (key l rKey) M
    let ρ (l rKey : cvqcPrivate3_Key) := Matrix.vecMulVec ((G * ξ l rKey) *ᵥ ψ) (star ((H * ξ l rKey) *ᵥ φ))
    let s := nativePacketProverStep P start
    let rest : Matrix R R ℂ := mbqcOriginalPadBank spectator M
    (512 : ℂ)⁻¹ • (∑ left : cvqcPrivate3_Key, ∑ right : cvqcPrivate3_Key, ∑ mask : Bool,
      nativeAcceptedOutput P (originalHorizontalNext history cap mode left right mask next)
        (originalHorizontalOutput history.length cap mode left right mask output) start (rounds+1) history (ρ left right)) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ surviving : cvqcPrivate3_Key,
        factoredHorizontalDirectAcceptedCross P s cap mode δ surviving (G.submatrix id e.symm) (H.submatrix id e.symm)
          rest (ψ ∘ e.symm) (φ ∘ e.symm) history (start+1) rounds next output := by
  intro R _ e ξ ρ s rest
  let chart := nativeMBQCMeasuredChart R
  let old (l rKey : cvqcPrivate3_Key) := ((padXT l.1 l.2 ⊗ₖ padXT rKey.1 rKey.2) ⊗ₖ rest).submatrix chart chart
  have hOld (l rKey : cvqcPrivate3_Key) : (ξ l rKey).submatrix e.symm e.symm = old l rKey := by
    have hPad := mbqcOriginalPadBank_horizontalPair h (key l rKey) M
    dsimp only at hPad
    have hSpect : (fun j => mbqcOriginalHorizontalSurvivorKeys h (key l rKey) j.val) = spectator :=
      funext (hSpectator l rKey)
    change ξ l rKey =
      (((padXT (key l rKey (mbqcOriginalHorizontalLeft h)).1 (key l rKey (mbqcOriginalHorizontalLeft h)).2 ⊗ₖ
        padXT (mbqcOriginalHorizontalRightKey h (key l rKey)).1 (mbqcOriginalHorizontalRightKey h (key l rKey)).2) ⊗ₖ
        mbqcOriginalPadBank (fun j => mbqcOriginalHorizontalSurvivorKeys h (key l rKey) j.val) M).submatrix
          (e.trans chart) (e.trans chart)) at hPad
    rw [hLeft,hRight,hSpect] at hPad
    rw [hPad]
    ext x y
    simp only [old,rest,Matrix.submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  have hρ (l rKey : cvqcPrivate3_Key) : ρ l rKey =
      Matrix.vecMulVec (((G.submatrix id e.symm) * old l rKey) *ᵥ (ψ ∘ e.symm))
        (star (((H.submatrix id e.symm) * old l rKey) *ᵥ (φ ∘ e.symm))) := by
    rw [← hOld,mbqcPad_mulVec_pullback,mbqcPad_mulVec_pullback]
  simp only [hρ]
  exact nativeMBQCWholeDirectHorizontal_accepted_originalProverStep P cap mode (G.submatrix id e.symm)
    (H.submatrix id e.symm) rest (ψ ∘ e.symm) (φ ∘ e.symm) history start rounds next output

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalKeyCut


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Classical

private abbrev cvqcPrivate4_W := Fin 1 → ZMod 2
private abbrev cvqcPrivate4_Old (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev cvqcPrivate4_New (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1))
private abbrev cvqcPrivate4_Rest {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :=
  {v : cvqcPrivate4_New rows cols k // v ≠ mbqcOriginalHorizontalRight h}

private noncomputable def cvqcPrivate4_horizontalOldKeySplit {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    (cvqcPrivate4_Old rows cols k → Key) ≃ Key × Key × (cvqcPrivate4_Rest h → Key) :=
  let left := mbqcOriginalHorizontalLeft h
  let j := mbqcOriginalHorizontalRight h
  let vertices := (mbqcOriginalHorizontalSurvivors h).trans
    (Equiv.subtypeEquivRight fun _ => not_congr Subtype.val_injective.eq_iff)
  let e := (Equiv.arrowCongr vertices.symm (Equiv.refl Key)).trans (Equiv.funSplitAt j Key)
  (Equiv.funSplitAt left Key).trans ((Equiv.refl Key).prodCongr e)

private def cvqcPrivate4_openingWithReference (S : Type*) :
    ((Key × Key × S) × Bool × Bool) ≃ MBQCHorizontalOpening × S where
  toFun p := (⟨p.1.1,p.1.2.1,p.2.1,p.2.2⟩,p.1.2.2)
  invFun p := ((p.1.left,p.1.right,p.2),p.1.mask,p.1.raw)
  left_inv := by rintro ⟨⟨l,r,s⟩,m,a⟩; rfl
  right_inv := by rintro ⟨⟨l,r,m,a⟩,s⟩; rfl

private def cvqcPrivate4_regroupOpening (S : Type*) :
    ((ZMod 8 × Key × (cvqcPrivate4_W × cvqcPrivate4_W) × cvqcPrivate4_W) × S) ≃ ((Key × S) × ZMod 8 × (cvqcPrivate4_W × cvqcPrivate4_W) × cvqcPrivate4_W) where
  toFun x := ((x.1.2.1,x.2),x.1.1,x.1.2.2)
  invFun x := ((x.2.1,x.1.1,x.2.2),x.1.2)
  left_inv := by rintro ⟨⟨δ,k,p,d⟩,s⟩; rfl
  right_inv := by rintro ⟨⟨k,s⟩,δ,p,d⟩; rfl

/-- Reindex the entire original live MBQC pad table across a horizontal
cut. The surviving pad table, public angle, measured-pad label and
decoded bit are complete independent coordinates of the old keys, mask
and projected raw reply, with all untouched pads carried identically. -/
noncomputable def mbqcOriginalHorizontalKeyCut {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode) :
    ((cvqcPrivate4_Old rows cols k → Key) × Bool × Bool) ≃
      ((cvqcPrivate4_New rows cols k → Key) × ZMod 8 × (cvqcPrivate4_W × cvqcPrivate4_W) × cvqcPrivate4_W) :=
  let S := cvqcPrivate4_Rest h → Key
  ((cvqcPrivate4_horizontalOldKeySplit h).prodCongr (Equiv.refl _)).trans
    ((cvqcPrivate4_openingWithReference S).trans (((mbqcOriginalHorizontalOpeningEquiv mode).symm.prodCongr (Equiv.refl S)).trans
      ((cvqcPrivate4_regroupOpening S).trans (((Equiv.funSplitAt (mbqcOriginalHorizontalRight h) Key).symm).prodCongr (Equiv.refl _)))))

/-- The inverse cut exposes exactly the original private opening of its
two physical endpoints, and every untouched pad is the actual same
entry of the surviving live table. -/
theorem mbqcOriginalHorizontalKeyCut_inverse {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (p : cvqcPrivate4_New rows cols k → Key) (δ : ZMod 8) (q : cvqcPrivate4_W × cvqcPrivate4_W) (d : cvqcPrivate4_W) :
    let old := (mbqcOriginalHorizontalKeyCut h mode).symm (p,δ,q,d)
    let opening := mbqcOriginalHorizontalOpening mode δ (p (mbqcOriginalHorizontalRight h)) q d
    old.1 (mbqcOriginalHorizontalLeft h) = opening.left ∧
      mbqcOriginalHorizontalRightKey h old.1 = opening.right ∧
      old.2 = (opening.mask,opening.raw) ∧
      ∀ i : cvqcPrivate4_Rest h, mbqcOriginalHorizontalSurvivorKeys h old.1 i.val = p i.val := by
  intro old opening
  let A := mbqcOriginalHorizontalSurvivors h
  let l := mbqcOriginalHorizontalLeft h
  let right := mbqcOriginalHorizontalRight h
  let e := cvqcPrivate4_horizontalOldKeySplit h
  have hOld : old.1 = e.symm (opening.left,opening.right,fun j => p j.val) := rfl
  have hData : old.2 = (opening.mask,opening.raw) := rfl
  have he : e old.1 = (opening.left,opening.right,fun j => p j.val) := by
    rw [hOld,e.apply_symm_apply]
  change (old.1 l,mbqcOriginalHorizontalRightKey h old.1,(fun j : cvqcPrivate4_Rest h => old.1 (A j.val).val)) =
    (opening.left,opening.right,fun j => p j.val) at he
  exact ⟨congrArg Prod.fst he,congrArg (fun t => t.2.1) he,hData,
    fun i => congrFun (congrArg (fun t => t.2.2) he) i⟩

/-- The actual whole original key rearrangement sends the same command
and updates the live key and private check used by the controller. -/
theorem mbqcOriginalHorizontalKeyCut_replay {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (mode : MBQCHorizontalMode)
    (p : cvqcPrivate4_New rows cols k → Key) (δ : ZMod 8) (q : cvqcPrivate4_W × cvqcPrivate4_W) (d : cvqcPrivate4_W) :
    let old := (mbqcOriginalHorizontalKeyCut h mode).symm (p,δ,q,d)
    let left := old.1 (mbqcOriginalHorizontalLeft h)
    let right := mbqcOriginalHorizontalRightKey h old.1
    let pass := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
    mbqcHorizontalInstruction mode left right old.2.1 = δ ∧
      (old.2.2.toNat : ZMod 2) = (d+q.1) 0 ∧
      mbqcHorizontalResult mode left right old.2.1 old.2.2 = (p (mbqcOriginalHorizontalRight h),pass) := by
  intro old left right pass
  obtain ⟨hL,hR,hRaw,_⟩ := mbqcOriginalHorizontalKeyCut_inverse h mode p δ q d
  change left = _ at hL
  change right = _ at hR
  change old.2 = _ at hRaw
  rw [hL,hR,hRaw]
  have he := mbqcOriginalHorizontalOpening_data mode δ (p (mbqcOriginalHorizontalRight h)) q d
  exact ⟨he.1,he.2.2.1,he.2.2.2⟩

/-- Every live terminal key downgrades by a bijective coordinate change
to the original binary pad and its independent public correction. -/
noncomputable def mbqcOriginalTerminalKeyCut (I : Type*) :
    (I → Key) ≃ (I → ZMod 2 × ZMod 2) × (I → ZMod 4) :=
  (Equiv.piCongrRight (fun _ : I => downgradeKeyEquiv)).trans
    { toFun := fun v => (fun i => ((v i).1,(v i).2.1),fun i => (v i).2.2)
      invFun := fun v i => ((v.1 i).1,(v.1 i).2,v.2 i)
      left_inv := fun v => funext (fun i => Prod.ext rfl (Prod.eta (v i).2))
      right_inv := fun v => Prod.ext (funext (fun i => Prod.eta (v.1 i))) rfl }

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyKeyTape


set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 9200

namespace QSampVerif

open MBQCPadWord
open scoped Classical

private abbrev cvqcPrivate5_W := Fin 1 → ZMod 2
private abbrev cvqcPrivate5_At (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev cvqcPrivate5_Keys (rows cols k : ℕ) := cvqcPrivate5_At rows cols k → Key

/-- The original private mask and projected raw bit exist exactly at
the actual original measured horizontal turns. -/
def mbqcOriginalCopyOpening (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => Bool × Bool
  | _ => Unit

/-- The three private refinement coordinates are ordered at exactly
the same original graph turns and leave every unmeasured turn raw-only. -/
def mbqcOriginalCopyRefinement (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => ZMod 8 × (cvqcPrivate5_W × cvqcPrivate5_W) × cvqcPrivate5_W
  | _ => Unit

private def cvqcPrivate5_lastColumnKeep {rows cols k : ℕ}
    (h : (brickworkEdges rows cols)[k]? = none) : cvqcPrivate5_Keys rows cols k ≃ cvqcPrivate5_Keys rows cols (k+1) :=
  have hk := List.getElem?_eq_none_iff.mp h
  have hEq : (brickworkEdges rows cols).take k = (brickworkEdges rows cols).take (k+1) :=
    (List.take_of_length_le hk).trans (List.take_of_length_le (hk.trans (Nat.le_succ k))).symm
  Equiv.cast (congrArg (fun t => MBQCOriginalLiveVertex rows cols t → Key) hEq)

/-- The actual original live key update at a graph turn, including
the matched horizontal opening and unmeasured vertical rekey. -/
noncomputable def mbqcOriginalCopyKeyStep (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ) :
    (cvqcPrivate5_Keys rows cols k × mbqcOriginalCopyOpening rows cols k) ≃
      cvqcPrivate5_Keys rows cols (k+1) × mbqcOriginalCopyRefinement rows cols k := by
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    simpa only [mbqcOriginalCopyOpening,mbqcOriginalCopyRefinement,h] using mbqcOriginalHorizontalKeyCut h (mode r c)
  | some (.vertical r c) =>
    simpa only [mbqcOriginalCopyOpening,mbqcOriginalCopyRefinement,h] using
      (mbqcOriginalVerticalKeyCut h).prodCongr (Equiv.refl Unit)
  | none =>
    simpa only [mbqcOriginalCopyOpening,mbqcOriginalCopyRefinement,h] using
      (cvqcPrivate5_lastColumnKeep h).prodCongr (Equiv.refl Unit)

private def cvqcPrivate5_swapLast {A B C : Type*} : (A × B) × C ≃ (A × C) × B :=
  (Equiv.prodAssoc _ _ _).trans
    (((Equiv.refl A).prodCongr (Equiv.prodComm B C)).trans (Equiv.prodAssoc _ _ _).symm)

private def cvqcPrivate5_emptyTable {A B : Fin 0 → Type*} : (∀ i, A i) ≃ ∀ i, B i where
  toFun _ i := i.elim0
  invFun _ i := i.elim0
  left_inv _ := funext fun i => i.elim0
  right_inv _ := funext fun i => i.elim0

/-- The complete original graph key tape is an exact finite coordinate
change from all initial pads and horizontal openings to all surviving
live pads and the original chronological refinements. -/
noncomputable def mbqcOriginalCopyKeyTape (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) :
    (k : ℕ) → (cvqcPrivate5_Keys rows cols 0 × (∀ i : Fin k, mbqcOriginalCopyOpening rows cols i.val)) ≃
      cvqcPrivate5_Keys rows cols k × (∀ i : Fin k, mbqcOriginalCopyRefinement rows cols i.val)
  | 0 => (Equiv.refl _).prodCongr cvqcPrivate5_emptyTable
  | k+1 =>
    let openLast := (Fin.snocEquiv (fun i : Fin (k+1) => mbqcOriginalCopyOpening rows cols i.val)).symm
    let refineLast := Fin.snocEquiv (fun i : Fin (k+1) => mbqcOriginalCopyRefinement rows cols i.val)
    let prior := mbqcOriginalCopyKeyTape rows cols mode k
    let current := mbqcOriginalCopyKeyStep rows cols mode k
    ((((Equiv.refl _).prodCongr openLast).trans
      ((Equiv.prodAssoc _ _ _).symm.trans
        (cvqcPrivate5_swapLast.trans (prior.prodCongr (Equiv.refl _))))).trans
      (cvqcPrivate5_swapLast.trans (current.prodCongr (Equiv.refl _)))).trans
      ((Equiv.prodAssoc _ _ _).trans ((Equiv.refl _).prodCongr refineLast))

/-- Appending a chronological original opening appends exactly its
refinement to the existing original record and updates only its next
live pad table. -/
theorem mbqcOriginalCopyKeyTape_succ (rows cols : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ)
    (key : cvqcPrivate5_Keys rows cols 0) (op : ∀ i : Fin (k+1), mbqcOriginalCopyOpening rows cols i.val) :
    let previous := mbqcOriginalCopyKeyTape rows cols mode k (key,Fin.init op)
    let current := mbqcOriginalCopyKeyStep rows cols mode k (previous.1,op (Fin.last k))
    mbqcOriginalCopyKeyTape rows cols mode (k+1) (key,op) =
      (current.1,Fin.snoc previous.2 current.2) := rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalClearRows


set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 9000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate6_W := Fin 1 → ZMod 2

/-- The exact original hidden row check in the factored native MBQC
round. Real teleportation keeps both private rows. -/
def nativeMBQCOriginalHorizontalPass (mode : MBQCHorizontalMode) (d : cvqcPrivate6_W) : Bool :=
  match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)

/-- The current copy's prescribed plaintext and one original Pauli and
decoded row give the next actual clear survivor. The public masking
instruction and arbitrary prover operator are separate inputs. -/
noncomputable def nativeMBQCOriginalHorizontalClearRow {R : Type*} [Fintype R] [DecidableEq R]
    (mode : MBQCHorizontalMode) (ψ : cvqcPrivate6_W × (Bool × R) → ℂ) (q : cvqcPrivate6_W × cvqcPrivate6_W) : cvqcPrivate6_W → Bool × R → ℂ :=
  let e := nativeMBQCMeasuredChart R
  let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix e e
  match mode with
  | .real _ => teleportCopyBranch q (U *ᵥ ψ)
  | .trap _ => TrapCopy.trapDecodedPauliBranch q (U *ᵥ ψ)

/-- The original raw and Pauli label specify the entire next outer
coefficient independently of the hidden clear row and copy choice. -/
noncomputable def nativeMBQCOriginalHorizontalOuter {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (δ : ZMod 8) (K : Matrix (Qubits n) (cvqcPrivate6_W × (Bool × R)) ℂ)
    (a : Qubits s.outW.length) (q : cvqcPrivate6_W × cvqcPrivate6_W) : Matrix (Qubits n) (Bool × R) ℂ :=
  let chart := nativeMBQCMeasuredChart R
  let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
  nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) (List.ofFn (phaseBits δ)) (K * V) a q

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalDeferredPads


set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 9000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection MBQCPadWord
open scoped Classical

private abbrev cvqcPrivate7_Keys (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → MBQCPadWord.Key

/-- The actual original MBQC native measured width is one only at a
horizontal graph edge. Vertical responses have their entire raw word
but consume no analytical plaintext coordinate. -/
def mbqcOriginalCopyMeasuredWidth (rows cols k : ℕ) : ℕ :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => 1
  | _ => 0

/-- The public angle occurs at the actual horizontal clocks. The
original vertical evaluation is a fixed public instruction. -/
def mbqcOriginalCopyPublicAngle (rows cols k : ℕ) : Type :=
  match (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) => ZMod 8
  | _ => Unit

private abbrev cvqcPrivate7_W (rows cols k : ℕ) := NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
private abbrev cvqcPrivate7_Pad (rows cols k : ℕ) := cvqcPrivate7_W rows cols k × cvqcPrivate7_W rows cols k

/-- The original horizontal cut measures exactly the one-bit graph word. -/
def mbqcOriginalCopyHorizontalWord {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : cvqcPrivate7_W rows cols k ≃ NativeMeasuredWord 1 :=
  Equiv.cast (congrArg NativeMeasuredWord (show mbqcOriginalCopyMeasuredWidth rows cols k = 1 by
    simp only [mbqcOriginalCopyMeasuredWidth,h]))

private theorem cvqcPrivate7_emptyWord_eq (a : NativeMeasuredWord 0) : (Fin.elim0 : NativeMeasuredWord 0) = a :=
  funext (fun i => i.elim0)

private def cvqcPrivate7_blankRoundEquiv : Unit ≃ Unit × (NativeMeasuredWord 0 × NativeMeasuredWord 0) × NativeMeasuredWord 0 where
  toFun _ := ((),(Fin.elim0,Fin.elim0),Fin.elim0)
  invFun _ := ()
  left_inv _ := rfl
  right_inv := by
    rintro ⟨u,⟨a,b⟩,c⟩
    cases u
    exact Prod.ext rfl (Prod.ext (Prod.ext (cvqcPrivate7_emptyWord_eq a) (cvqcPrivate7_emptyWord_eq b)) (cvqcPrivate7_emptyWord_eq c))

/-- The exact original refinement at a graph position separates its
public instruction, consumed mask and decoded plaintext word. -/
def mbqcOriginalCopyRefinementSplit (rows cols k : ℕ) :
    mbqcOriginalCopyRefinement rows cols k ≃
      mbqcOriginalCopyPublicAngle rows cols k × cvqcPrivate7_Pad rows cols k × cvqcPrivate7_W rows cols k := by
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal _ _) =>
    simp only [mbqcOriginalCopyRefinement,mbqcOriginalCopyPublicAngle,cvqcPrivate7_Pad,cvqcPrivate7_W,mbqcOriginalCopyMeasuredWidth,h]
    exact Equiv.refl _
  | some (.vertical _ _) =>
    simp only [mbqcOriginalCopyRefinement,mbqcOriginalCopyPublicAngle,cvqcPrivate7_Pad,cvqcPrivate7_W,mbqcOriginalCopyMeasuredWidth,h]
    exact cvqcPrivate7_blankRoundEquiv
  | none =>
    simp only [mbqcOriginalCopyRefinement,mbqcOriginalCopyPublicAngle,cvqcPrivate7_Pad,cvqcPrivate7_W,mbqcOriginalCopyMeasuredWidth,h]
    exact cvqcPrivate7_blankRoundEquiv

/-- The original clock at the selected position gets exactly the
original clipped raw bit, or the unique empty plaintext coordinate
at an unmeasured position. -/
def mbqcOriginalCopyProjectedRaw {n : ℕ} (rows cols cap k : ℕ) (s : RoundStep n) (a : Qubits s.outW.length) :
    cvqcPrivate7_W rows cols k := by
  change NativeMeasuredWord (mbqcOriginalCopyMeasuredWidth rows cols k)
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) =>
    rw [show mbqcOriginalCopyMeasuredWidth rows cols k = 1 by simp [mbqcOriginalCopyMeasuredWidth,h]]
    exact nativeMBQCDirectClippedWord cap a
  | some (.vertical r c) =>
    rw [show mbqcOriginalCopyMeasuredWidth rows cols k = 0 by simp [mbqcOriginalCopyMeasuredWidth,h]]
    exact 0
  | none =>
    rw [show mbqcOriginalCopyMeasuredWidth rows cols k = 0 by simp [mbqcOriginalCopyMeasuredWidth,h]]
    exact 0

/-- The inverse of the literal one-turn rekey supplies its old live
pads and original private opening from the public instruction and
the next live pads. -/
noncomputable def mbqcOriginalCopyInverseKeyStep (rows cols : ℕ)
    (mode : ℕ → ℕ → MBQCHorizontalMode) (k : ℕ)
    (angle : mbqcOriginalCopyPublicAngle rows cols k) (pad : cvqcPrivate7_Pad rows cols k) (word : cvqcPrivate7_W rows cols k)
    (next : cvqcPrivate7_Keys rows cols (k+1)) :
    cvqcPrivate7_Keys rows cols k × mbqcOriginalCopyOpening rows cols k :=
  (mbqcOriginalCopyKeyStep rows cols mode k).symm
    (next,(mbqcOriginalCopyRefinementSplit rows cols k).symm (angle,pad,word))

/-- Reconstruct the native pad table backward along the fixed original
raw path. At each measured cut the corresponding decoded word is
exactly the clipped raw word shifted by the consumed measured pad. -/
noncomputable def mbqcOriginalCopyDeferredKeys {n : ℕ}
    (rows cols cap : ℕ) (mode : ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (raw : ∀ k, Qubits (step k).outW.length)
    (angle : ∀ k, mbqcOriginalCopyPublicAngle rows cols k) (finish : ∀ k, cvqcPrivate7_Keys rows cols k) :
    (k h : ℕ) → FutureUseMasks (mbqcOriginalCopyMeasuredWidth rows cols) k h → cvqcPrivate7_Keys rows cols k
  | k,0,_ => finish k
  | k,h+1,(pad,tail) =>
    let survivor := mbqcOriginalCopyDeferredKeys rows cols cap mode step raw angle finish (k+1) h tail
    (mbqcOriginalCopyInverseKeyStep rows cols mode k (angle k) pad
      (mbqcOriginalCopyProjectedRaw rows cols cap k (step k) (raw k)+pad.1) survivor).1

end QSampVerif

end


