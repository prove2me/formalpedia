-- Prove2me | Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d
-- name    : CVQC_GraphState_270b30585d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:57:46.420617+00:00
-- url     : https://prove2.me/theorems/c333a0ab-23e5-5650-9a69-9514d3896615
-- title:
--   MBQC Direct Horizontal
-- statement:
--   - **MBQC Direct Horizontal.** The verifier reads only the first clipped bit, with the literal zero default. A native prover can have an empty workspace or reply.
--   - **MBQC Direct Interleave.** The complete raw response and (when consumed) the selected bit's private Pauli refinement on the unrestricted native prover workspace.
--   - **MBQC Original Live Vertex.** A native graph vertex remains in the plaintext chart until its own horizontal report. Its physical address is never renumbered.
--   - **MBQC Original Vertical Chart.** Both ends of a literal vertical edge are still live because the original controller sends all vertical commands before measuring that column.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCDirectHorizontal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCDirectHorizontal.lean), [Lem_QSampVerif_NativeMBQCDirectInterleave](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCDirectInterleave.lean), [Lem_QSampVerif_NativeMBQCOriginalLiveVertex](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalLiveVertex.lean), [Lem_QSampVerif_NativeMBQCOriginalVerticalChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalVerticalChart.lean), [Lem_QSampVerif_NativeMBQCOriginalHorizontalChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalHorizontalChart.lean), [Lem_QSampVerif_NativeMBQCOriginalPadBank](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalPadBank.lean), [Lem_QSampVerif_NativeMBQCOriginalHorizontalPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalHorizontalPads.lean), [Lem_QSampVerif_NativeMBQCOriginalVerticalTransport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalVerticalTransport.lean), [Lem_QSampVerif_NativeMBQCOriginalVerticalKeyCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalVerticalKeyCut.lean), [Lem_QSampVerif_NativeMBQCJointReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCJointReference.lean), [Lem_QSampVerif_NativeMBQCOriginalFixedRawVertical](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalFixedRawVertical.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterProgress](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterProgress.lean), [Lem_QSampVerif_NativeMBQCFramedHistories](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCFramedHistories.lean), [Lem_QSampVerif_NativeMBQCOriginalCopyReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalCopyReference.lean), [Lem_QSampVerif_NativeMBQCDiscardedResource](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCDiscardedResource.lean), [Lem_QSampVerif_NativeMBQCOriginalRealFrontier](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRealFrontier.lean), [Lem_QSampVerif_NativeMBQCFramedTraceArray](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCFramedTraceArray.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCDirectHorizontal.lean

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

import Definitions.hex_23.hex_28.Def_CVQC_GraphState_0ae491a5fc
import Definitions.hex_a3.hex_5b.Def_CVQC_QuantumCircuits_5604721827
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_f3.hex_53.Def_CVQC_GraphState_a477dbf934
import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_86.hex_3d.Def_CVQC_QuantumCircuits_24f3c66b91
import Definitions.hex_61.hex_a9.Def_CVQC_CCZ_7fe4c759c7
import Definitions.hex_0f.hex_28.Def_CVQC_CCZ_c90487902f
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_b1.hex_62.Def_CVQC_GraphState_f82d5645bd


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCDirectHorizontal


set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate1_W := Fin 1 → ZMod 2

/-- The verifier reads only the first clipped bit, with the literal
zero default. A native prover can have an empty workspace or reply. -/
def nativeMBQCDirectClippedWord {m : ℕ} (cap : ℕ) (a : Qubits m) : cvqcPrivate1_W :=
  fun _ => ((nativeMBQCClippedFirst cap a).toNat : ZMod 2)

/-- Split the output bit label separately from the native prover basis. -/
def nativeMBQCDirectRound {n : ℕ} {C : Type*}
    (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (cvqcPrivate1_W × C) ℂ) (a : Qubits s.outW.length) : Matrix (cvqcPrivate1_W × Qubits n) (cvqcPrivate1_W × C) ℂ :=
  (nativePacketResponse s (nativeMBQCDirectClippedWord cap) msg * K).submatrix
    (fun p => (p.1,p.2,a)) id

theorem nativeMBQCDirectRound_apply {n : ℕ} {C : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (cvqcPrivate1_W × C) ℂ) (a : Qubits s.outW.length) (b : cvqcPrivate1_W) (y : Qubits n) (p : cvqcPrivate1_W × C) :
    nativeMBQCDirectRound s cap msg K a (b,y) p =
      if b = nativeMBQCDirectClippedWord cap a then (answerOperator s msg a * K) y p else 0 :=
  nativePacketResponse_raw_mul s (nativeMBQCDirectClippedWord cap) msg K a b y p

theorem nativeMBQCDirectRound_comp {n : ℕ} {C D : Type*} [Fintype C] (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (cvqcPrivate1_W × C) ℂ) (M : Matrix (cvqcPrivate1_W × C) (cvqcPrivate1_W × D) ℂ) (a : Qubits s.outW.length) :
    nativeMBQCDirectRound s cap msg (K * M) a = nativeMBQCDirectRound s cap msg K a * M := by
  unfold nativeMBQCDirectRound
  rw [← Matrix.mul_assoc, Matrix.submatrix_mul _ M _ id id Function.bijective_id,Matrix.submatrix_id_id]

theorem nativeMBQCDirectRound_measuredPauliCoeff {n : ℕ} {C : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) (cvqcPrivate1_W × C) ℂ) (a : Qubits s.outW.length) (q : cvqcPrivate1_W × cvqcPrivate1_W) :
    measuredPauliCoeff (nativeMBQCDirectRound s cap msg K a) q =
      nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg K a q := rfl

/-- The literal private opening applies the original X/T pads, invokes
the prover on the published command, and selects the compatible raw
response. A conflicting copied report has zero amplitude. -/
def nativeMBQCOriginalDirectHorizontalBranch {n : ℕ} {R : Type*} [Fintype R]
    (s : RoundStep n) (cap : ℕ)
    (K : Matrix (Qubits n) (cvqcPrivate1_W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : cvqcPrivate1_W × cvqcPrivate1_W) (d : cvqcPrivate1_W) (rest : Matrix R R ℂ) :
    Matrix (Qubits n) (cvqcPrivate1_W × (Bool × R)) ℂ :=
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  let chart := nativeMBQCMeasuredChart R
  let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
  let msg := List.ofFn (phaseBits δ)
  (nativeMBQCDirectRound s cap msg K a * old).submatrix (fun y => ((fun _ => (o.raw.toNat : ZMod 2)),y)) id

/-- The original pad opening and its measured form differ by a single
phase shared by all carried ciphertext operators. -/
theorem nativeMBQCOriginalDirectHorizontalBranch_factor {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (p : cvqcPrivate1_W × cvqcPrivate1_W) (d : cvqcPrivate1_W) (rest : Matrix R R ℂ) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let P := (match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest
    let oldP := (1 : Matrix cvqcPrivate1_W cvqcPrivate1_W ℂ) ⊗ₖ P
    let msg := List.ofFn (phaseBits δ)
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ K : Matrix (Qubits n) (cvqcPrivate1_W × (Bool × R)) ℂ,
      nativeMBQCOriginalDirectHorizontalBranch s cap K a mode δ key p d rest =
        c • (retainedPaddedBranch (nativeMBQCDirectRound s cap msg (K * V) a) d p * oldP * U) := by
  intro chart V U P oldP msg
  let o := mbqcOriginalHorizontalOpening mode δ key p d
  have h := mbqcOriginalHorizontalOpening_data mode δ key p d
  rcases h with ⟨hCommand,hPads,hRaw,_⟩
  have hPad := mbqcOriginalHorizontalOpening_survivingPad mode δ key p d
  have hRaw' : (fun _ : Fin 1 => (o.raw.toNat : ZMod 2)) = d+p.1 := by
    funext j
    rw [Fin.eq_zero j]
    exact hRaw
  obtain ⟨c,hc,h⟩ := nativeMBQCOriginalXT_branch (B := Qubits n) mode o.left o.right o.mask rest
  refine ⟨c,hc,fun K => ?_⟩
  specialize h (nativeMBQCDirectRound s cap msg K a) d
  dsimp only at h
  rw [hCommand,hPads,hPad] at h
  have hMask : (fun _ : Fin 1 => (o.mask.toNat : ZMod 2)) = p.1 := congrArg Prod.fst hPads
  rw [hMask] at h
  dsimp only [nativeMBQCOriginalDirectHorizontalBranch]
  rw [hRaw',nativeMBQCDirectRound_comp]
  exact h

private theorem cvqcPrivate1_phaseDyad {A : Type*} (u v : A → ℂ) (c : ℂ) (hc : ‖c‖ = 1) :
    Matrix.vecMulVec (c • u) (star (c • v)) = Matrix.vecMulVec u (star v) := by
  have hNorm : c * star c = 1 := by
    rw [Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,hc,one_pow,Complex.ofReal_one]
  ext i j
  simp only [Matrix.vecMulVec_apply,Pi.smul_apply,smul_eq_mul,Pi.star_apply,star_mul]
  rw [show c * u i * (star (v j) * star c) = (c * star c) * (u i * star (v j)) by ring,hNorm,one_mul]

/-- Average the physical original-key cross term for any actual raw response.
The private decoded branches become a common measured Pauli history,
while the public inverse and the updated key remain in the carried operator.
This holds with distinct incoming operators and arbitrary entangled or faulty
plaintext on the two sides, for both real and trap copies. -/
theorem nativeMBQCOriginalDirectHorizontal_twirl {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (s : RoundStep n) (cap : ℕ)
    (K L : Matrix (Qubits n) (cvqcPrivate1_W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key) (rest : Matrix R R ℂ)
    (ψ φ : cvqcPrivate1_W × (Bool × R) → ℂ) (pass : cvqcPrivate1_W → Bool) :
    let chart := nativeMBQCMeasuredChart R
    let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
    let msg := List.ofFn (phaseBits δ)
    let P := padXT key.1 key.2 ⊗ₖ rest
    let localPart (F : cvqcPrivate1_W × (Bool × R) → ℂ) (q : cvqcPrivate1_W × cvqcPrivate1_W) :=
      let input := U *ᵥ F
      decodedCopyVector pass (match mode with
        | .real _ => teleportCopyBranch q input
        | .trap _ => TrapCopy.trapDecodedPauliBranch q input)
    let physicalBranch (M : Matrix (Qubits n) (cvqcPrivate1_W × (Bool × R)) ℂ) (p : cvqcPrivate1_W × cvqcPrivate1_W) (d : cvqcPrivate1_W) :=
      nativeMBQCOriginalDirectHorizontalBranch s cap M a mode δ key p d rest
    (Fintype.card (cvqcPrivate1_W × cvqcPrivate1_W) : ℂ)⁻¹ • (∑ p : cvqcPrivate1_W × cvqcPrivate1_W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ))) =
      ∑ q : cvqcPrivate1_W × cvqcPrivate1_W, (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (K * V) a q * P) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg (L * V) a q * P)ᴴ := by
  intro chart V U msg P localPart physicalBranch
  let oldP (d : cvqcPrivate1_W) := (1 : Matrix cvqcPrivate1_W cvqcPrivate1_W ℂ) ⊗ₖ
    ((match mode with
      | .real _ => survivingPadBeforeFeedback key.1 (d 0) key.2
      | .trap _ => padXT key.1 key.2) ⊗ₖ rest)
  let B (M : Matrix (Qubits n) (cvqcPrivate1_W × (Bool × R)) ℂ) (p : cvqcPrivate1_W × cvqcPrivate1_W) (d : cvqcPrivate1_W) :=
    retainedPaddedBranch (nativeMBQCDirectRound s cap msg (M * V) a) d p * oldP d
  have hc (p : cvqcPrivate1_W × cvqcPrivate1_W) (d : cvqcPrivate1_W) :
      Matrix.vecMulVec (physicalBranch K p d *ᵥ ψ) (star (physicalBranch L p d *ᵥ φ)) =
        Matrix.vecMulVec (B K p d *ᵥ (U *ᵥ ψ)) (star (B L p d *ᵥ (U *ᵥ φ))) := by
    obtain ⟨c,hc,h⟩ := nativeMBQCOriginalDirectHorizontalBranch_factor s cap a mode δ key p d rest
    have hK : physicalBranch K p d = c • (B K p d * U) := h K
    have hL : physicalBranch L p d = c • (B L p d * U) := h L
    rw [hK,hL]
    simp only [Matrix.smul_mulVec,← Matrix.mulVec_mulVec,cvqcPrivate1_phaseDyad _ _ c hc]
  simp_rw [hc]
  let M := nativeMBQCDirectRound s cap msg (K * V) a
  let N := nativeMBQCDirectRound s cap msg (L * V) a
  cases hMode : mode with
  | real γ =>
    have h := teleportation_retainedReport_copyRecord_cross M N (U *ᵥ ψ) (U *ᵥ φ) key.1 key.2 rest pass
    dsimp only at h
    simp_rw [traceExtracted_decodedCopyVector_apply_cross] at h
    simpa only [B,oldP,localPart,P,hMode,M,N,nativeMBQCDirectRound_measuredPauliCoeff] using h
  | trap checked =>
    have h := TrapCopy.trap_retainedReport_copyRecord_cross M N P (U *ᵥ ψ) (U *ᵥ φ) pass
    simpa only [B,oldP,localPart,P,hMode,M,N,nativeMBQCDirectRound_measuredPauliCoeff] using h

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCDirectInterleave


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 8000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate2_W := Fin 1 → ZMod 2

namespace NativeMBQCReferenceLayout

variable {A B : Type*}

/-- The complete raw response and (when consumed) the selected bit's
private Pauli refinement on the unrestricted native prover workspace. -/
noncomputable def directBranch {n : ℕ} [Fintype A]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ)
    (q : L.Label) (a : Qubits s.outW.length) : Matrix (Qubits n) B ℂ :=
  match L with
  | .raw e => answerOperator s msg a * (K * undo).submatrix id e
  | .measured e => nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg ((K * undo).submatrix id e) a q

/-- The exact reference pulled through a raw or measured native step.
Keeping the public inverse on the reference permits arbitrary terminal
reference matrices as well as a maximally mixed live reference. -/
theorem directBranch_reference {n : ℕ} [Fintype A] [DecidableEq A] [Fintype B]
    (L : NativeMBQCReferenceLayout A B) (s : RoundStep n) (cap : ℕ) (msg : Str)
    (K : Matrix (Qubits n) A ℂ) (undo : Matrix A A ℂ) (Ω : Matrix B B ℂ) :
    (∑ q : L.Label, ∑ a : Qubits s.outW.length, refMass Ω (L.directBranch s cap msg K undo q a)) =
      refMass (undo * L.prior Ω * undoᴴ) K := by
  have hTransfer : refMass (L.prior Ω) (K * undo) = refMass (undo * L.prior Ω * undoᴴ) K := by
    simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  refine Eq.trans ?_ hTransfer
  cases L with
  | raw e =>
    change (∑ _ : Unit, ∑ a, refMass Ω (answerOperator s msg a * (K * undo).submatrix id e)) = _
    rw [Fintype.sum_unique]
    simpa only [prior,Matrix.mul_one,Matrix.one_mul,Matrix.conjTranspose_one] using
      nativeMBQCUnmeasuredRaw_reference s msg (K * undo) 1 Ω e (by simp)
  | measured e =>
    change (∑ q : cvqcPrivate2_W × cvqcPrivate2_W, ∑ a, refMass Ω (nativePacketResponsePauli s (nativeMBQCDirectClippedWord cap) msg
      ((K * undo).submatrix id e) a q)) = _
    rw [Finset.sum_comm]
    exact (nativePacketResponsePauli_reference s (nativeMBQCDirectClippedWord cap) msg ((K * undo).submatrix id e) Ω).trans
      (refMass_reindex_columns (K * undo) _ e)

end NativeMBQCReferenceLayout

/-- Replay one common public ciphertext history through arbitrary
measured and unmeasured original preparation rounds. -/
noncomputable def nativeMBQCInterleavedDirectOperator {n : ℕ} {D : ℕ → Type*} [∀ k, Fintype (D k)]
    (step : ℕ → RoundStep n) (cap : ℕ) (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (next : Transcript → Str) (history : Transcript)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ) :
    (k : ℕ) → NativeMBQCInterleavedHistory step layout k → Matrix (Qubits n) (D k) ℂ
  | 0, _ => initial
  | k+1, (h,q,a) =>
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    let K := nativeMBQCInterleavedDirectOperator step cap layout next history undo initial k h
    (layout k).directBranch (step k) cap (next tr) K (undo k tr) q a

/-- The complete original raw and Pauli history preserves the reference
obtained by pulling the terminal reference through the public cuts. -/
theorem nativeMBQCInterleavedDirectOperator_reference {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1))) (next : Transcript → Str) (history : Transcript)
    (undo : (k : ℕ) → Transcript → Matrix (D k) (D k) ℂ) (initial : Matrix (Qubits n) (D 0) ℂ)
    (Ω : (k : ℕ) → Matrix (D k) (D k) ℂ) (limit : ℕ)
    (hRef : ∀ k < limit, ∀ tr, undo k tr * (layout k).prior (Ω (k+1)) * (undo k tr)ᴴ = Ω k)
    (k : ℕ) (hk : k ≤ limit) :
    ∑ h : NativeMBQCInterleavedHistory step layout k,
      refMass (Ω k) (nativeMBQCInterleavedDirectOperator step cap layout next history undo initial k h) =
        refMass (Ω 0) initial := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) initial) = _
    exact Fintype.sum_unique _
  | succ k ih =>
    have hlt : k < limit := by omega
    rw [← ih hlt.le]
    change (∑ p : NativeMBQCInterleavedHistory step layout k × ((layout k).Label × Qubits (step k).outW.length), _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type]
    let tr := nativeMBQCInterleavedTranscript step layout next history k h
    let K := nativeMBQCInterleavedDirectOperator step cap layout next history undo initial k h
    change (∑ q : (layout k).Label, ∑ a : Qubits (step k).outW.length,
      refMass (Ω (k+1)) ((layout k).directBranch (step k) cap (next tr) K (undo k tr) q a)) =
      refMass (Ω k) K
    rw [(layout k).directBranch_reference _ _ _ K (undo k tr) (Ω (k+1)),hRef k hlt tr]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalLiveVertex


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- A native graph vertex remains in the plaintext chart until its own
horizontal report. Its physical address is never renumbered. -/
def MBQCOriginalLiveVertex (rows cols : ℕ) (done : List BrickworkEdge) :=
  {v : Fin rows × Fin cols // BrickworkEdge.horizontal v.1.val v.2.val ∉ done}

instance (rows cols : ℕ) (done : List BrickworkEdge) : Finite (MBQCOriginalLiveVertex rows cols done) := by
  unfold MBQCOriginalLiveVertex
  infer_instance

private theorem cvqcPrivate3_originalMBQCEdge_prev {edges : List BrickworkEdge} {k : ℕ} {e : BrickworkEdge}
    (h : e ∈ edges.take k) : ∃ j < k, edges[j]? = some e := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
  have hIdx := (List.getElem?_eq_some_iff.mp hj).1
  have hjk : j < k := hIdx.trans_le (by rw [List.length_take]; exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  exact ⟨j,hjk,hj⟩

private theorem cvqcPrivate3_originalMBQCEdge_now_index {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hr : r < rows) (hc : c+1 < cols) :
    k = brickworkHorizontalRound rows r c :=
  (List.getElem?_inj (List.getElem?_eq_some_iff.mp h).1 (brickworkEdges_nodup _ _)).mp
    (h.trans (brickworkHorizontalRound_getElem? hr hc).symm)

/-- The two vertices of an original horizontal edge are both still live
when its command is sent, including a right endpoint in the last column. -/
theorem mbqcOriginalHorizontal_live {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hr : r < rows) (hc : c+1 < cols) :
    let left : Fin rows × Fin cols := (⟨r,hr⟩,⟨c,by omega⟩)
    let right : Fin rows × Fin cols := (⟨r,hr⟩,⟨c+1,hc⟩)
    (BrickworkEdge.horizontal left.1.val left.2.val ∉ (brickworkEdges rows cols).take k) ∧
      (BrickworkEdge.horizontal right.1.val right.2.val ∉ (brickworkEdges rows cols).take k) := by
  intro left right
  constructor
  · intro hm
    obtain ⟨j,hj,hAt⟩ := cvqcPrivate3_originalMBQCEdge_prev hm
    have hjk : j = k := (List.getElem?_inj (List.getElem?_eq_some_iff.mp hAt).1 (brickworkEdges_nodup _ _)).mp
      (hAt.trans h.symm)
    omega
  · intro hm
    obtain ⟨j,hj,hAt⟩ := cvqcPrivate3_originalMBQCEdge_prev hm
    have hGrid := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨j,hAt⟩)
    have hRight : c+1+1 < cols := hGrid.2.2.2
    have hIdx : k = brickworkHorizontalRound rows r c := cvqcPrivate3_originalMBQCEdge_now_index h hr hc
    have hJ : j = brickworkHorizontalRound rows r (c+1) := cvqcPrivate3_originalMBQCEdge_now_index hAt hr hRight
    have hPrior := brickworkHorizontalRound_before hr (Nat.lt_succ_self c)
    unfold brickworkHorizontalRound at hJ
    change brickworkHorizontalRound rows r c < (brickworkEdges rows (c+1+1)).length at hPrior
    omega

/-- Extending the prefix by the literal horizontal edge deletes exactly
its left vertex from the live chart. -/
def mbqcOriginalLive_remove (rows cols : ℕ) (done : List BrickworkEdge) (left : Fin rows × Fin cols) :
    MBQCOriginalLiveVertex rows cols (done ++ [.horizontal left.1.val left.2.val]) ≃
      {v : MBQCOriginalLiveVertex rows cols done // v.val ≠ left} where
  toFun l := ⟨⟨l.val,fun h => l.property (List.mem_append_left _ h)⟩,fun h => by
    apply l.property
    apply List.mem_append_right done
    change l.val = left at h
    rw [h]
    exact List.mem_cons_self⟩
  invFun l := ⟨l.val.val,fun h => by
    rcases List.mem_append.mp h with he | he
    · exact l.val.property he
    · have hEdge := List.mem_singleton.mp he
      injection hEdge with hRow hCol
      exact l.property (Prod.ext (Fin.ext hRow) (Fin.ext hCol))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- An unmeasured vertical command changes no live vertex. -/
def mbqcOriginalLive_vertical (rows cols : ℕ) (done : List BrickworkEdge) (row col : ℕ) :
    MBQCOriginalLiveVertex rows cols (done ++ [.vertical row col]) ≃ MBQCOriginalLiveVertex rows cols done where
  toFun l := ⟨l.val,fun h => l.property (List.mem_append_left _ h)⟩
  invFun l := ⟨l.val,fun h => by simp [List.mem_append,l.property] at h⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- After the complete native graph edge sweep, the original terminal
basis consists of exactly one retained last-column vertex per row. -/
def mbqcOriginalLive_terminal (rows cols : ℕ) (hc : 0 < cols) :
    MBQCOriginalLiveVertex rows cols (brickworkEdges rows cols) ≃ Fin rows where
  toFun v := v.val.1
  invFun r := ⟨(r,⟨cols-1,by omega⟩),fun h => by
    have hGrid := brickworkEdges_inGrid rows cols h
    have hCol := hGrid.2.2.2
    change cols-1+1 < cols at hCol
    omega⟩
  left_inv v := by
    apply Subtype.ext
    change (v.val.1, ⟨cols-1,by omega⟩) = v.val
    apply Prod.ext
    · rfl
    apply Fin.ext
    change cols-1 = v.val.2.val
    have h : ¬ v.val.2.val+1 < cols := fun hj => v.property
      (List.mem_iff_getElem?.mpr ⟨_,brickworkHorizontalRound_getElem? v.val.1.isLt hj⟩)
    have hCol := v.val.2.isLt
    omega
  right_inv _ := rfl

private abbrev cvqcPrivate3_WordBit := Fin 1 → ZMod 2

/-- Removing the consumed vertex agrees with dropping its coordinate
from the original live table, including the unchanged spectator basis. -/
noncomputable def mbqcOriginalHorizontalSplit {rows cols : ℕ} {done : List BrickworkEdge}
    (left : MBQCOriginalLiveVertex rows cols done) (S : Type*) :
    ((MBQCOriginalLiveVertex rows cols done → Bool) × S) ≃ cvqcPrivate3_WordBit ×
      ((MBQCOriginalLiveVertex rows cols (done ++ [.horizontal left.val.1.val left.val.2.val]) → Bool) × S) :=
  let e := (mbqcOriginalLive_remove rows cols done left.val).trans
    (Equiv.subtypeEquivRight fun _ => not_congr Subtype.val_injective.eq_iff)
  (((Equiv.funSplitAt left Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)).trans
    (nativeMBQCMeasuredBit.symm.prodCongr ((Equiv.arrowCongr e.symm (Equiv.refl Bool)).prodCongr (Equiv.refl S)))

theorem mbqcOriginalHorizontalSplit_apply {rows cols : ℕ} {done : List BrickworkEdge}
    (left : MBQCOriginalLiveVertex rows cols done) (S : Type*)
    (s : (MBQCOriginalLiveVertex rows cols done → Bool) × S) :
    mbqcOriginalHorizontalSplit left S s =
      (nativeMBQCMeasuredBit.symm (s.1 left),fun a => s.1 ((mbqcOriginalLive_remove rows cols done left.val) a).val,s.2) := rfl

/-- The chronological live basis for an original copy, retaining any
arbitrary earlier ciphertext register and reference in `S`. -/
abbrev MBQCOriginalCopyBasis (rows cols : ℕ) (S : Type*) (k : ℕ) :=
  (MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → Bool) × S

noncomputable instance (rows cols : ℕ) (S : Type*) [Fintype S] (k : ℕ) : Fintype (MBQCOriginalCopyBasis rows cols S k) :=
  Fintype.ofFinite _

private theorem cvqcPrivate3_mbqcOriginal_edge_prefix {rows cols k : ℕ} {e : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some e) :
    (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k ++ [e] := by
  obtain ⟨hk,hEdge⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,hEdge]

/-- At each actual measured native copy edge, the physical plaintext
input has exactly the consumed bit plus the live successor chart. -/
noncomputable def mbqcOriginalCopyMeasuredEquiv {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    MBQCOriginalCopyBasis rows cols S k ≃ cvqcPrivate3_WordBit × MBQCOriginalCopyBasis rows cols S (k+1) := by
  have hIn := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  have hr : r < rows := hIn.1
  have hc : c+1 < cols := hIn.2.2.2
  let left : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) :=
    ⟨(⟨r,hr⟩,⟨c,by omega⟩),(mbqcOriginalHorizontal_live h hr hc).1⟩
  let hEdge := cvqcPrivate3_mbqcOriginal_edge_prefix h
  unfold MBQCOriginalCopyBasis
  rw [hEdge]
  exact mbqcOriginalHorizontalSplit left S

/-- A native vertical edge acts on the original basis without consuming
or renaming a live coordinate. -/
noncomputable def mbqcOriginalCopyVerticalEquiv {rows cols k r c : ℕ} (S : Type*)
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    MBQCOriginalCopyBasis rows cols S (k+1) ≃ MBQCOriginalCopyBasis rows cols S k := by
  unfold MBQCOriginalCopyBasis
  rw [cvqcPrivate3_mbqcOriginal_edge_prefix h]
  exact (Equiv.arrowCongr (mbqcOriginalLive_vertical rows cols _ r c) (Equiv.refl Bool)).prodCongr (Equiv.refl S)

/-- The complete public original copy layout, with zero measured width
on the vertical commands and on later terminal conversions. -/
noncomputable def mbqcOriginalCopyReferenceLayout (rows cols : ℕ) (S : Type*) (k : ℕ) :
    NativeMBQCReferenceLayout (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S (k+1)) := by
  match h : (brickworkEdges rows cols)[k]? with
  | some (.horizontal r c) => exact .measured (mbqcOriginalCopyMeasuredEquiv S h).symm
  | some (.vertical r c) => exact .raw (mbqcOriginalCopyVerticalEquiv S h)
  | none =>
    have hk : (brickworkEdges rows cols).length ≤ k := List.getElem?_eq_none_iff.mp h
    have hEq : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k :=
      (List.take_of_length_le (hk.trans (Nat.le_succ k))).trans (List.take_of_length_le hk).symm
    exact .raw (Equiv.cast (congrArg (fun l => (MBQCOriginalLiveVertex rows cols l → Bool) × S) hEq))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalChart


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 8100

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate4_At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

private theorem cvqcPrivate4_originalVerticalOnPrefix {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    BrickworkEdge.vertical r c ∈ brickworkEdges rows (c+1) := by
  have hm := List.mem_iff_getElem?.mpr ⟨k,h⟩
  obtain ⟨col,hCol,he⟩ := List.mem_flatMap.mp hm
  rw [brickworkColumnEdges,List.mem_append] at he
  rcases he with hv | hh
  · obtain ⟨j,hj,heq⟩ := List.mem_map.mp hv
    injection heq with hr hc
    subst j
    subst col
    apply List.mem_flatMap.mpr
    refine ⟨c,List.mem_range.mpr (Nat.lt_succ_self _),?_⟩
    apply List.mem_append_left
    exact List.mem_map.mpr ⟨r,hj,rfl⟩
  · split at hh
    · obtain ⟨row,_,eq⟩ := List.mem_map.mp hh
      cases eq
    · cases hh

/-- Both ends of a literal vertical edge are still live because the
original controller sends all vertical commands before measuring that column. -/
theorem mbqcOriginalVertical_live {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (a : ℕ) (ha : a < rows) :
    BrickworkEdge.horizontal a c ∉ (brickworkEdges rows cols).take k := by
  intro hm
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
  have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by
    rw [List.length_take]
    exact min_le_left ..)
  rw [List.getElem?_take_of_lt hjk] at hj
  have hc : c+1 < cols := (brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨j,hj⟩)).2.2.2
  have hHoriz : j = brickworkHorizontalRound rows a c := by
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.mp hj).1 (brickworkEdges_nodup _ _)).mp
      (hj.trans (brickworkHorizontalRound_getElem? ha hc).symm)
  obtain ⟨later,hSplit⟩ := brickworkEdges_split_horizontal rows cols c hc
  obtain ⟨p,hp⟩ := List.mem_iff_getElem?.mp (cvqcPrivate4_originalVerticalOnPrefix h)
  have hp' := (List.getElem?_eq_some_iff.mp hp).1
  have hVert : (brickworkEdges rows cols)[p]? = some (.vertical r c) := by
    rw [hSplit,List.append_assoc,List.getElem?_append_left hp']
    exact hp
  have hK : k = p := (List.getElem?_inj (List.getElem?_eq_some_iff.mp h).1 (brickworkEdges_nodup _ _)).mp
    (h.trans hVert.symm)
  unfold brickworkHorizontalRound at hHoriz
  omega

/-- The literal native positions of the upper and lower vertical endpoints. -/
def mbqcOriginalVerticalEndpoints {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) : Fin 2 → cvqcPrivate4_At rows cols k := by
  have hGrid := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  intro i
  have hRow : r+i.val < rows := by
    have hDown := hGrid.2.2.1
    change r+1 < rows at hDown
    have hi := i.isLt
    omega
  exact ⟨(⟨r+i.val,hRow⟩,⟨c,hGrid.2.1⟩),mbqcOriginalVertical_live h _ hRow⟩

private theorem cvqcPrivate4_verticalEndpoints_ne {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalVerticalEndpoints h 1 ≠ mbqcOriginalVerticalEndpoints h 0 := by
  intro same
  have hRow := congrArg (fun a : cvqcPrivate4_At rows cols k => a.val.1.val) same
  change r+1 = r+0 at hRow
  omega

/-- All original live words other than the vertical pair stay in their
exact positions beside the carried reference. -/
abbrev MBQCOriginalVerticalRest {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) :=
  ({v : {u : cvqcPrivate4_At rows cols k // u ≠ mbqcOriginalVerticalEndpoints h 0} //
    v ≠ ⟨mbqcOriginalVerticalEndpoints h 1,cvqcPrivate4_verticalEndpoints_ne h⟩} → Bool) × S

/-- The two physical endpoints and the joint spectator chart for the
original vertical round. -/
noncomputable def mbqcOriginalVerticalChart {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) :
    MBQCOriginalCopyBasis rows cols S k ≃ (Bool × Bool) × MBQCOriginalVerticalRest h S :=
  let top := mbqcOriginalVerticalEndpoints h 0
  let bottom : {u : cvqcPrivate4_At rows cols k // u ≠ top} := ⟨mbqcOriginalVerticalEndpoints h 1,cvqcPrivate4_verticalEndpoints_ne h⟩
  let two := (Equiv.funSplitAt top Bool).trans ((Equiv.refl Bool).prodCongr (Equiv.funSplitAt bottom Bool))
  ((two.trans (Equiv.prodAssoc _ _ _).symm).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)

/-- The inverse public CZ in the actual original vertical cut. -/
noncomputable def mbqcOriginalVerticalPlacedUndo {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) [DecidableEq S] :
    Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ :=
  let e := mbqcOriginalVerticalChart h S
  (controlled pauliZ ⊗ₖ (1 : Matrix (MBQCOriginalVerticalRest h S) (MBQCOriginalVerticalRest h S) ℂ)).submatrix e e

/-- The physical inverse vertical gate has unit Gram on the whole
original joint chart. -/
theorem mbqcOriginalVerticalPlacedUndo_isometry {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) [Fintype S] [DecidableEq S] :
    (mbqcOriginalVerticalPlacedUndo h S)ᴴ * mbqcOriginalVerticalPlacedUndo h S = 1 := by
  let R := MBQCOriginalVerticalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let e := mbqcOriginalVerticalChart h S
  let A : Matrix (Bool × Bool) (Bool × Bool) ℂ := controlled pauliZ
  let M : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ := A ⊗ₖ (1 : Matrix R R ℂ)
  have hA : Aᴴ * A = 1 := by
    ext ⟨a,b⟩ ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [A,controlled,pauliZ,Matrix.mul_apply,Fintype.sum_prod_type]
  change (M.submatrix e e)ᴴ * M.submatrix e e = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hM : Mᴴ * M = 1 := by
    simp only [M,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hA,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hM,Matrix.submatrix_one_equiv]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalChart


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate5_WordBit := Fin 1 → ZMod 2
private abbrev cvqcPrivate5_NextLive (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1))

/-- The successor word of the next original horizontal command keeps its
own initial coordinate in the unchanged live chart. -/
def mbqcOriginalHorizontalRight {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : cvqcPrivate5_NextLive rows cols k := by
  have hIn := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  have hr : r < rows := hIn.1
  have hc : c+1 < cols := hIn.2.2.2
  let a : Fin rows × Fin cols := (⟨r,hr⟩,⟨c+1,hc⟩)
  refine ⟨a,?_⟩
  have hk := (List.getElem?_eq_some_iff.mp h).1
  rw [List.take_succ_eq_append_getElem hk,(List.getElem?_eq_some_iff.mp h).2]
  intro hm
  rcases List.mem_append.mp hm with he | he
  · exact (mbqcOriginalHorizontal_live h hr hc).2 he
  · have heq := List.mem_singleton.mp he
    have hc := congrArg (fun e : BrickworkEdge => e.left.2) heq
    change c+1 = c at hc
    omega

/-- All native live coordinates other than the ordered left and right
horizontal endpoints remain in their original joint reference. -/
abbrev MBQCOriginalHorizontalRest {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) :=
  ({v : cvqcPrivate5_NextLive rows cols k // v ≠ mbqcOriginalHorizontalRight h} → Bool) × S

/-- Focus the surviving horizontal successor without changing the
placement of the other original live vertices. -/
noncomputable def mbqcOriginalHorizontalOutputChart {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) :
    MBQCOriginalCopyBasis rows cols S (k+1) ≃ Bool × MBQCOriginalHorizontalRest h S :=
  ((Equiv.funSplitAt (mbqcOriginalHorizontalRight h) Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)

/-- The actual before chart orders the measured bit, successor and
spectators exactly as the direct native horizontal Kraus theorem. -/
noncomputable def mbqcOriginalHorizontalInputChart {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) :
    MBQCOriginalCopyBasis rows cols S k ≃ cvqcPrivate5_WordBit × (Bool × MBQCOriginalHorizontalRest h S) :=
  (mbqcOriginalCopyMeasuredEquiv S h).trans ((Equiv.refl _).prodCongr (mbqcOriginalHorizontalOutputChart h S))

/-- The literal public inverse is unitary when placed at its original
horizontal endpoints with every remaining register untouched. -/
noncomputable def mbqcOriginalHorizontalPlacedUndo {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) [DecidableEq S] (δ : ZMod 8) :
    Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ :=
  let E := (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart (MBQCOriginalHorizontalRest h S))
  (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix (MBQCOriginalHorizontalRest h S) (MBQCOriginalHorizontalRest h S) ℂ)).submatrix E E

/-- The original physical horizontal inverse meets the exact joint
ciphertext Kraus budget premise on the full original live chart. -/
theorem mbqcOriginalHorizontalPlacedUndo_isometry {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*) [Fintype S] [DecidableEq S] (δ : ZMod 8) :
    (mbqcOriginalHorizontalPlacedUndo h S δ)ᴴ * mbqcOriginalHorizontalPlacedUndo h S δ = 1 := by
  let R := MBQCOriginalHorizontalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let e := (mbqcOriginalHorizontalInputChart h S).trans (nativeMBQCMeasuredChart R)
  let A := mbqcHorizontalKnownUndo δ
  let M : Matrix ((Bool × Bool) × R) ((Bool × Bool) × R) ℂ := A ⊗ₖ (1 : Matrix R R ℂ)
  have hA : Aᴴ * A = 1 := mul_eq_one_comm.mp (mbqcHorizontalKnownUndo_rightGram δ)
  change (M.submatrix e e)ᴴ * M.submatrix e e = 1
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv]
  have hM : Mᴴ * M = 1 := by
    simp only [M,Matrix.conjTranspose_kronecker,Matrix.conjTranspose_one,← Matrix.mul_kronecker_mul,
      hA,Matrix.one_mul,Matrix.one_kronecker_one]
  rw [hM,Matrix.submatrix_one_equiv]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalPadBank


set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate6_Key := MBQCPadWord.Key

noncomputable instance (rows cols : ℕ) (done : List BrickworkEdge) :
    Fintype (MBQCOriginalLiveVertex rows cols done) := Fintype.ofFinite _

/-- The original pads at each surviving graph coordinate tensor with
the unrestricted ciphertext operator on the carried spectator basis. -/
noncomputable def mbqcOriginalPadBank {I S : Type*} [Fintype I] (key : I → cvqcPrivate6_Key) (M : Matrix S S ℂ) :
    Matrix ((I → Bool) × S) ((I → Bool) × S) ℂ :=
  fun x y => (∏ j, padXT (key j).1 (key j).2 (x.1 j) (y.1 j)) * M x.2 y.2

/-- Split a finite coordinate product at the currently addressed wire. -/
theorem mbqcCoordinateProd_focus {I M : Type*} [Fintype I] [CommMonoid M] (j : I) (f : I → M) :
    (∏ i : I, f i) = f j * ∏ i : {a : I // a ≠ j}, f i.val := by
  calc
    _ = (∏ i ∈ ({j} : Finset I), f i) * ∏ i ∈ ({j} : Finset I)ᶜ, f i :=
      (Finset.prod_mul_prod_compl {j} f).symm
    _ = _ := by
      rw [Finset.prod_singleton,Finset.prod_subtype (p := fun i => i ≠ j) _ (fun i => by simp)]

/-- Focus a single literal native wire, retaining the original pad
coordinates on every other physical graph vertex. -/
theorem mbqcOriginalPadBank_focus {I S : Type*} [Fintype I] (j : I) (key : I → cvqcPrivate6_Key) (M : Matrix S S ℂ) :
    let e := ((Equiv.funSplitAt j Bool).prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)
    mbqcOriginalPadBank key M =
      (padXT (key j).1 (key j).2 ⊗ₖ mbqcOriginalPadBank (fun i : {a : I // a ≠ j} => key i.val) M).submatrix e e := by
  intro e
  ext ⟨x,s⟩ ⟨y,t⟩
  change (∏ i : I, padXT (key i).1 (key i).2 (x i) (y i)) * M s t =
    padXT (key j).1 (key j).2 (x j) (y j) *
      ((∏ i : {a : I // a ≠ j}, padXT (key i.val).1 (key i.val).2 (x i.val) (y i.val)) * M s t)
  rw [mbqcCoordinateProd_focus j,mul_assoc]

/-- Both active physical pads in the original vertical chart are the
literal original endpoint pads. Every other matrix factor remains in
the same spectator. -/
theorem mbqcOriginalPadBank_vertical {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (key : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k) → cvqcPrivate6_Key)
    (M : Matrix S S ℂ) :
    let e := mbqcOriginalVerticalChart h S
    let top := mbqcOriginalVerticalEndpoints h 0
    let bottom := mbqcOriginalVerticalEndpoints h 1
    let R := MBQCOriginalVerticalRest h S
    let rest : Matrix R R ℂ := mbqcOriginalPadBank (fun j => key j.val.val) M
    mbqcOriginalPadBank key M =
      ((padXT (key top).1 (key top).2 ⊗ₖ padXT (key bottom).1 (key bottom).2) ⊗ₖ rest).submatrix e e := by
  intro e top bottom R rest
  let I := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
  let J := {v : I // v ≠ top}
  have hJ : bottom ≠ top := by
    intro hj
    have hE := congrArg (fun v : I => v.val.1.val) hj
    change r+1 = r+0 at hE
    omega
  let second : J := ⟨bottom,hJ⟩
  ext ⟨x,s⟩ ⟨y,t⟩
  let a (i : I) := padXT (key i).1 (key i).2 (x i) (y i)
  change (∏ i : I, a i) * M s t =
    (a top * a bottom) * ((∏ j : {i : J // i ≠ second}, a j.val.val) * M s t)
  rw [mbqcCoordinateProd_focus top,mbqcCoordinateProd_focus second]
  change a top * (a bottom * _) * _ = _
  simp only [mul_assoc]
  apply congrArg (fun v : ℂ => a top * (a bottom * (v * M s t)))
  apply Finset.prod_congr
  · ext i
    simp only [Finset.mem_univ]
  · intro i _
    rfl

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalHorizontalPads


set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate7_Live (rows cols : ℕ) (done : List BrickworkEdge) := MBQCOriginalLiveVertex rows cols done
private abbrev cvqcPrivate7_Before (rows cols k : ℕ) := cvqcPrivate7_Live rows cols ((brickworkEdges rows cols).take k)
private abbrev cvqcPrivate7_After (rows cols k : ℕ) := cvqcPrivate7_Live rows cols ((brickworkEdges rows cols).take (k+1))
private abbrev cvqcPrivate7_Key := MBQCPadWord.Key

/-- The actual one-bit measurement removes this original physical
graph coordinate. -/
def mbqcOriginalHorizontalLeft {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) : cvqcPrivate7_Before rows cols k := by
  let hb := brickworkEdges_inGrid rows cols (List.mem_iff_getElem?.mpr ⟨k,h⟩)
  have hr : r < rows := hb.1
  have hc : c+1 < cols := hb.2.2.2
  exact ⟨(⟨r,hr⟩,⟨c,by omega⟩),(mbqcOriginalHorizontal_live h hr hc).1⟩

private theorem cvqcPrivate7_horizontal_after_prefix {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    (brickworkEdges rows cols).take (k+1) =
      (brickworkEdges rows cols).take k ++ [.horizontal r c] := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,he]

/-- Each surviving vertex preserves precisely the same original graph
address through the measured native horizontal round. -/
noncomputable def mbqcOriginalHorizontalSurvivors {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) :
    cvqcPrivate7_After rows cols k ≃ {v : cvqcPrivate7_Before rows cols k // v.val ≠ (mbqcOriginalHorizontalLeft h).val} :=
  (Equiv.cast (congrArg (cvqcPrivate7_Live rows cols) (cvqcPrivate7_horizontal_after_prefix h))).trans
    (mbqcOriginalLive_remove rows cols ((brickworkEdges rows cols).take k) (mbqcOriginalHorizontalLeft h).val)

theorem mbqcOriginalLiveCast_address {rows cols : ℕ} {a b : List BrickworkEdge} (h : a = b) (v : cvqcPrivate7_Live rows cols a) :
    ((Equiv.cast (congrArg (cvqcPrivate7_Live rows cols) h)) v).val = v.val := by
  subst b
  rfl

/-- The surviving original graph vertex retains its original physical
row and column through the horizontal deletion. -/
theorem mbqcOriginalHorizontalSurvivors_address {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (v : cvqcPrivate7_After rows cols k) :
    ((mbqcOriginalHorizontalSurvivors h v).val).val = v.val :=
  mbqcOriginalLiveCast_address (cvqcPrivate7_horizontal_after_prefix h) v

private theorem cvqcPrivate7_horizontalSplit_transport {rows cols : ℕ} {before after : List BrickworkEdge}
    (left : cvqcPrivate7_Live rows cols before) (S : Type*)
    (h : after = before ++ [.horizontal left.val.1.val left.val.2.val])
    (x : (cvqcPrivate7_Live rows cols before → Bool) × S) :
    let e : (cvqcPrivate7_Live rows cols before → Bool) × S ≃ (Fin 1 → ZMod 2) × ((cvqcPrivate7_Live rows cols after → Bool) × S) := by
      rw [h]
      exact mbqcOriginalHorizontalSplit left S
    let R := (Equiv.cast (congrArg (cvqcPrivate7_Live rows cols) h)).trans
      (mbqcOriginalLive_remove rows cols before left.val)
    e x = (nativeMBQCMeasuredBit.symm (x.1 left),(fun i => x.1 (R i).val),x.2) := by
  subst after
  intro e R
  exact mbqcOriginalHorizontalSplit_apply left S x

/-- The full measured-cut basis equivalence reads exactly the reported
physical vertex and keeps the other original coordinates unchanged. -/
theorem mbqcOriginalCopyMeasuredEquiv_value {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*)
    (x : MBQCOriginalCopyBasis rows cols S k) :
    mbqcOriginalCopyMeasuredEquiv S h x =
      (nativeMBQCMeasuredBit.symm (x.1 (mbqcOriginalHorizontalLeft h)),
        (fun i => x.1 ((mbqcOriginalHorizontalSurvivors h) i).val),x.2) := by
  exact cvqcPrivate7_horizontalSplit_transport (mbqcOriginalHorizontalLeft h) S (cvqcPrivate7_horizontal_after_prefix h) x

/-- The surviving original vertex table keeps the original physical pad
key at its original address. -/
noncomputable def mbqcOriginalHorizontalSurvivorKeys {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : cvqcPrivate7_Before rows cols k → cvqcPrivate7_Key) :
    cvqcPrivate7_After rows cols k → cvqcPrivate7_Key := fun i => key ((mbqcOriginalHorizontalSurvivors h) i).val

/-- On the exact original measured graph cut, the old pad table factors
as the original measured bit pad and the entire surviving key table. -/
theorem mbqcOriginalPadBank_horizontal {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (key : cvqcPrivate7_Before rows cols k → cvqcPrivate7_Key)
    (M : Matrix S S ℂ) :
    let e := (mbqcOriginalCopyMeasuredEquiv S h).trans ((nativeMBQCMeasuredBit).prodCongr (Equiv.refl _))
    let l := key (mbqcOriginalHorizontalLeft h)
    mbqcOriginalPadBank key M =
      (padXT l.1 l.2 ⊗ₖ mbqcOriginalPadBank (mbqcOriginalHorizontalSurvivorKeys h key) M).submatrix e e := by
  intro e l
  ext ⟨x,s⟩ ⟨y,t⟩
  let I := cvqcPrivate7_Before rows cols k
  let j := mbqcOriginalHorizontalLeft h
  let R := mbqcOriginalHorizontalSurvivors h
  let F (i : I) := padXT (key i).1 (key i).2 (x i) (y i)
  have hCut (z : MBQCOriginalCopyBasis rows cols S k) : e z = (z.1 j,(fun i => z.1 (R i).val),z.2) := by
    unfold e
    rw [Equiv.trans_apply,mbqcOriginalCopyMeasuredEquiv_value]
    exact congrArg (fun b => (b,(fun i => z.1 (R i).val),z.2)) (nativeMBQCMeasuredBit.apply_symm_apply (z.1 j))
  simp only [Matrix.submatrix_apply,hCut,Matrix.kronecker_apply]
  change (∏ i : I, F i) * M s t = F j * ((∏ i : cvqcPrivate7_After rows cols k, F (R i).val) * M s t)
  let hen : {v : I // v.val ≠ j.val} ≃ {v : I // v ≠ j} :=
    Equiv.subtypeEquivRight (fun _ => not_congr Subtype.val_injective.eq_iff)
  let P := R.trans hen
  have hSum : (∏ i : cvqcPrivate7_After rows cols k, F (R i).val) = ∏ i : {v : I // v ≠ j}, F i.val := by
    apply Fintype.prod_equiv P
    intro i
    change F (R i).val = F (hen (R i)).val
    unfold hen
    simp only [Equiv.subtypeEquivRight_apply]
  rw [hSum,mbqcCoordinateProd_focus j,mul_assoc]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalTransport


set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 9300

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Kronecker Classical

private abbrev cvqcPrivate8_Key := MBQCPadWord.Key
private abbrev cvqcPrivate8_At (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

private theorem cvqcPrivate8_originalVerticalPair_ne {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    mbqcOriginalVerticalEndpoints h 1 ≠ mbqcOriginalVerticalEndpoints h 0 := by
  intro hEq
  have he := congrArg (fun i : cvqcPrivate8_At rows cols k => i.val.1.val) hEq
  change r+1 = r+0 at he
  omega

/-- The original logical CZ updates only the two original live graph
pad addresses. No private coordinate of the carried register is read. -/
noncomputable def mbqcOriginalVerticalUpdatedKeys {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (key : cvqcPrivate8_At rows cols k → cvqcPrivate8_Key) :
    cvqcPrivate8_At rows cols k → cvqcPrivate8_Key :=
  let top := mbqcOriginalVerticalEndpoints h 0
  let bottom := mbqcOriginalVerticalEndpoints h 1
  let K := mbqcCZKeys (key top) (key bottom)
  Function.update (Function.update key top K.1) bottom K.2

private theorem cvqcPrivate8_originalPadBank_verticalUpdated {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (key : cvqcPrivate8_At rows cols k → cvqcPrivate8_Key) (M : Matrix S S ℂ) :
    let e := mbqcOriginalVerticalChart h S
    let top := mbqcOriginalVerticalEndpoints h 0
    let bottom := mbqcOriginalVerticalEndpoints h 1
    let K := mbqcCZKeys (key top) (key bottom)
    let rest : Matrix (MBQCOriginalVerticalRest h S) (MBQCOriginalVerticalRest h S) ℂ :=
      mbqcOriginalPadBank (fun j => key j.val.val) M
    mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) M =
      ((padXT K.1.1 K.1.2 ⊗ₖ padXT K.2.1 K.2.2) ⊗ₖ rest).submatrix e e := by
  intro e top bottom K rest
  let q := mbqcOriginalVerticalUpdatedKeys h key
  have hNe : bottom ≠ top := cvqcPrivate8_originalVerticalPair_ne h
  have hTop : q top = K.1 := by
    simp only [q,mbqcOriginalVerticalUpdatedKeys,Function.update_of_ne hNe.symm,Function.update_self,top,bottom,K]
  have hBottom : q bottom = K.2 := by
    simp only [q,mbqcOriginalVerticalUpdatedKeys,Function.update_self,bottom,K,top]
  rw [mbqcOriginalPadBank_vertical h q M]
  change (((padXT (q top).1 (q top).2 ⊗ₖ padXT (q bottom).1 (q bottom).2) ⊗ₖ
    mbqcOriginalPadBank (fun j => q j.val.val) M)).submatrix e e = _
  rw [hTop,hBottom]
  congr 3
  funext j
  have hTop' : j.val.val ≠ top := j.val.property
  have hBottom' : j.val.val ≠ bottom := fun e => j.property (Subtype.ext e)
  simp only [q,mbqcOriginalVerticalUpdatedKeys,Function.update_of_ne hTop',Function.update_of_ne hBottom',top,bottom]

/-- Reindex the carried operator and its coordinate-local pad together. -/
theorem mbqcPad_mul_reindex {D E O : Type*} [Fintype D] [Fintype E] (e : D ≃ E)
    (G : Matrix O D ℂ) (A : Matrix E E ℂ) :
    (G * A.submatrix e e).submatrix id e.symm = G.submatrix id e.symm * A := by
  rw [← Matrix.submatrix_mul_equiv G (A.submatrix e e) id e.symm e.symm]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply,Equiv.apply_symm_apply]

/-- Cross terms commute with relabeling the entire original live basis. -/
theorem mbqcCross_reindex {D E O : Type*} [Fintype D] [Fintype E] (e : D ≃ E)
    (G H : Matrix O D ℂ) (ρ : Matrix D D ℂ) :
    (G.submatrix id e.symm) * (ρ.submatrix e.symm e.symm) * (H.submatrix id e.symm)ᴴ =
      G * ρ * Hᴴ := by
  rw [Matrix.conjTranspose_submatrix,Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

/-- In the actual original live chart, the physical vertical response
keeps its full outer operator while its prescribed CZ is moved to the
plaintext and both endpoint pads are updated. This holds for arbitrary
distinct cross-side attacks and arbitrary carried entanglement. -/
theorem nativeMBQCOriginalVertical_replay_cross {rows cols k r c : ℕ} {S O : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (key : cvqcPrivate8_At rows cols k → cvqcPrivate8_Key) (rest : Matrix S S ℂ)
    (G H : Matrix O (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ρ : Matrix (MBQCOriginalCopyBasis rows cols S k) (MBQCOriginalCopyBasis rows cols S k) ℂ) :
    let A := mbqcOriginalVerticalPlacedUndo h S
    let old := mbqcOriginalPadBank key rest
    let new := mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) rest
    (G * old) * ρ * (H * old)ᴴ = (G * A * new * A) * ρ * (H * A * new * A)ᴴ := by
  intro A old new
  let E := mbqcOriginalVerticalChart h S
  let R := MBQCOriginalVerticalRest h S
  let _ : Fintype R := Fintype.ofFinite _
  let oldRef : Matrix R R ℂ := mbqcOriginalPadBank (fun j => key j.val.val) rest
  let top := key (mbqcOriginalVerticalEndpoints h 0)
  let bottom := key (mbqcOriginalVerticalEndpoints h 1)
  let updated := mbqcCZKeys top bottom
  let U := controlled pauliZ ⊗ₖ (1 : Matrix R R ℂ)
  let O := (padXT top.1 top.2 ⊗ₖ padXT bottom.1 bottom.2) ⊗ₖ oldRef
  let N := (padXT updated.1.1 updated.1.2 ⊗ₖ padXT updated.2.1 updated.2.2) ⊗ₖ oldRef
  have hOld : old = O.submatrix E E := mbqcOriginalPadBank_vertical h key rest
  have hNew : new = N.submatrix E E := cvqcPrivate8_originalPadBank_verticalUpdated h key rest
  have hU : A = U.submatrix E E := by
    ext i j
    by_cases hEq : (E i).2 = (E j).2 <;>
      simp only [A,mbqcOriginalVerticalPlacedUndo,U,Matrix.submatrix_apply,Matrix.kroneckerMap_apply,
        Matrix.one_apply,show mbqcOriginalVerticalChart h S = E from rfl,hEq,if_true,if_false]
  rw [hOld,hNew,hU,← mbqcCross_reindex E (G * O.submatrix E E),
    ← mbqcCross_reindex E (G * U.submatrix E E * N.submatrix E E * U.submatrix E E)]
  simp only [mbqcPad_mul_reindex]
  exact nativeMBQCCZ_replay_cross (G.submatrix id E.symm) (H.submatrix id E.symm)
    (ρ.submatrix E.symm E.symm) top bottom oldRef

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalVerticalKeyCut


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8400

namespace QSampVerif

open MBQCPadWord
open scoped Classical

private abbrev cvqcPrivate9_Live (rows cols : ℕ) (done : List BrickworkEdge) := MBQCOriginalLiveVertex rows cols done
private abbrev cvqcPrivate9_At (rows cols k : ℕ) := cvqcPrivate9_Live rows cols ((brickworkEdges rows cols).take k)

private def cvqcPrivate9_pairedCZEquiv : Key × Key ≃ Key × Key :=
  (Equiv.prodAssoc _ _ _).trans (updateCZEquiv.trans (Equiv.prodAssoc _ _ _).symm)

private theorem cvqcPrivate9_pairedCZ_involutive : Function.Involutive (fun p : Key × Key => mbqcCZKeys p.1 p.2) := by
  intro p
  exact cvqcPrivate9_pairedCZEquiv.symm_apply_apply p

theorem mbqcOriginalVerticalUpdatedKeys_pair {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (old : cvqcPrivate9_At rows cols k → Key) :
    let top := mbqcOriginalVerticalEndpoints h 0
    let bottom := mbqcOriginalVerticalEndpoints h 1
    let update := mbqcOriginalVerticalUpdatedKeys h old
    (update top,update bottom) = mbqcCZKeys (old top) (old bottom) := by
  intro top bottom update
  have hNe : bottom ≠ top := by
    intro eq
    have he := congrArg (fun v : cvqcPrivate9_At rows cols k => v.val.1.val) eq
    change r+1 = r+0 at he
    omega
  let p := mbqcCZKeys (old top) (old bottom)
  let q := Function.update (Function.update old top p.1) bottom p.2
  change (q top,q bottom) = p
  rw [show q top = p.1 by simp only [q,Function.update_of_ne hNe.symm,Function.update_self],
    show q bottom = p.2 by simp only [q,Function.update_self]]

private theorem cvqcPrivate9_verticalUpdatedKeys_involutive {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    Function.Involutive (mbqcOriginalVerticalUpdatedKeys h) := by
  intro key
  let top := mbqcOriginalVerticalEndpoints h 0
  let bottom := mbqcOriginalVerticalEndpoints h 1
  let next := mbqcOriginalVerticalUpdatedKeys h key
  let done := mbqcOriginalVerticalUpdatedKeys h next
  have hOne : (next top,next bottom) = mbqcCZKeys (key top) (key bottom) := mbqcOriginalVerticalUpdatedKeys_pair h key
  have hTwo : (done top,done bottom) = mbqcCZKeys (next top) (next bottom) := mbqcOriginalVerticalUpdatedKeys_pair h next
  have hP : (done top,done bottom) = (key top,key bottom) :=
    hTwo.trans ((congrArg (fun p : Key × Key => mbqcCZKeys p.1 p.2) hOne).trans
      (cvqcPrivate9_pairedCZ_involutive (key top,key bottom)))
  funext v
  by_cases hz : v = top
  · subst v
    exact congrArg Prod.fst hP
  by_cases hm : v = bottom
  · subst v
    exact congrArg Prod.snd hP
  have hAway (old : cvqcPrivate9_At rows cols k → Key) : mbqcOriginalVerticalUpdatedKeys h old v = old v := by
    let p := mbqcCZKeys (old top) (old bottom)
    change Function.update (Function.update old top p.1) bottom p.2 v = old v
    rw [Function.update_of_ne hm,Function.update_of_ne hz]
  exact (hAway next).trans (hAway key)

private theorem cvqcPrivate9_vertical_prefix {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    (brickworkEdges rows cols).take (k+1) =
      (brickworkEdges rows cols).take k ++ [.vertical r c] := by
  obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,he]

/-- The original vertical CZ sends a bijective update of the complete
live pad table to the very same physical vertices at the next cut. -/
noncomputable def mbqcOriginalVerticalKeyCut {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) :
    (cvqcPrivate9_At rows cols k → Key) ≃ (cvqcPrivate9_At rows cols (k+1) → Key) :=
  let retain := (Equiv.cast (congrArg (cvqcPrivate9_Live rows cols) (cvqcPrivate9_vertical_prefix h))).trans
    (mbqcOriginalLive_vertical rows cols ((brickworkEdges rows cols).take k) r c)
  (cvqcPrivate9_verticalUpdatedKeys_involutive h).toPerm.trans (Equiv.arrowCongr retain.symm (Equiv.refl Key))

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCJointReference


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

private abbrev cvqcPrivate10_W := Fin 1 → ZMod 2

namespace NativeMBQCReferenceLayout

variable {A B : Type*} [Fintype A] [Fintype B]

private theorem cvqcPrivate10_trace_reindex {X Y : Type*} [Fintype X] [Fintype Y] (e : X ≃ Y) (ρ : Matrix Y Y ℂ) :
    (ρ.submatrix e e).trace = ρ.trace :=
  e.sum_comp (fun x => ρ x x)

/-- Restoring precisely the consumed coordinate preserves reference trace. -/
theorem prior_trace (L : NativeMBQCReferenceLayout A B) (Ω : Matrix B B ℂ) :
    (L.prior Ω).trace = Ω.trace := by
  cases L with
  | raw e =>
    exact cvqcPrivate10_trace_reindex e.symm Ω
  | measured e =>
    rw [prior,cvqcPrivate10_trace_reindex,Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one]
    have h : Fintype.card cvqcPrivate10_W = 2 := by decide
    rw [h]
    norm_num

omit [Fintype A] in
/-- Restoring independent maximally mixed coordinates preserves positivity. -/
theorem prior_pos (L : NativeMBQCReferenceLayout A B) (Ω : Matrix B B ℂ) (hΩ : Ω.PosSemidef) :
    (L.prior Ω).PosSemidef := by
  cases L with
  | raw e =>
    exact hΩ.submatrix e.symm
  | measured e =>
    let d : ℝ := (Fintype.card cvqcPrivate10_W : ℝ)⁻¹
    have hScale : (d • (1 : Matrix cvqcPrivate10_W cvqcPrivate10_W ℂ)) = (Fintype.card cvqcPrivate10_W : ℂ)⁻¹ • (1 : Matrix cvqcPrivate10_W cvqcPrivate10_W ℂ) := by
      ext i j
      simp [d,Complex.real_smul]
    change ((((Fintype.card cvqcPrivate10_W : ℂ)⁻¹) • (1 : Matrix cvqcPrivate10_W cvqcPrivate10_W ℂ)) ⊗ₖ Ω).submatrix e.symm e.symm |>.PosSemidef
    rw [← hScale]
    exact ((Matrix.PosSemidef.one.smul (by positivity : 0 ≤ d)).kronecker hΩ).submatrix e.symm

end NativeMBQCReferenceLayout

/-- For a fixed public correction sequence, every terminal reference
pulls back to one positive equal-trace reference shared by all physical
adaptive replies and all earlier ciphertext Kraus components. -/
theorem nativeMBQCInterleavedDirectOperator_pullReference {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (undo : (k : ℕ) → Matrix (D k) (D k) ℂ) (hUndo : ∀ k, (undo k)ᴴ * undo k = 1)
    (k : ℕ) (Ω : Matrix (D k) (D k) ℂ) (hΩ : Ω.PosSemidef) :
    ∃ initialRef : Matrix (D 0) (D 0) ℂ, initialRef.PosSemidef ∧ initialRef.trace = Ω.trace ∧
      ∀ (next : Transcript → Str) (history : Transcript) (initial : Matrix (Qubits n) (D 0) ℂ),
        (∑ h : NativeMBQCInterleavedHistory step layout k,
          refMass Ω (nativeMBQCInterleavedDirectOperator step cap layout next history
            (fun j _ => undo j) initial k h)) = refMass initialRef initial := by
  induction k with
  | zero =>
    refine ⟨Ω,hΩ,rfl,?_⟩
    intro next history initial
    change (∑ _ : Unit, refMass Ω initial) = _
    exact Fintype.sum_unique _
  | succ k ih =>
    let previous := undo k * (layout k).prior Ω * (undo k)ᴴ
    have hPos : previous.PosSemidef := ((layout k).prior_pos Ω hΩ).mul_mul_conjTranspose_same (undo k)
    have hTrace : previous.trace = Ω.trace := by
      unfold previous
      rw [Matrix.trace_mul_cycle, hUndo k, Matrix.one_mul, (layout k).prior_trace Ω]
    obtain ⟨initialRef,hInitPos,hInitTrace,hInit⟩ := ih previous hPos
    refine ⟨initialRef,hInitPos,hInitTrace.trans hTrace,?_⟩
    intro next history initial
    rw [← hInit next history initial]
    change (∑ p : NativeMBQCInterleavedHistory step layout k × ((layout k).Label × Qubits (step k).outW.length), _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro past _
    rw [Fintype.sum_prod_type]
    exact (layout k).directBranch_reference (step k) cap
      (next (nativeMBQCInterleavedTranscript step layout next history k past)) _ (undo k) Ω

/-- All jointly carried ciphertext components have the single terminal
reference budget, with arbitrary original prover workspace. -/
theorem nativeMBQCInterleavedDirectOperator_jointBudget {J : Type*} [Fintype J] {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (undo : (k : ℕ) → Matrix (D k) (D k) ℂ) (hUndo : ∀ k, (undo k)ᴴ * undo k = 1)
    (k : ℕ) (Ω : Matrix (D k) (D k) ℂ) (hΩ : Ω.PosSemidef)
    (next : J → Transcript → Str) (history : J → Transcript) (initial : J → Matrix (Qubits n) (D 0) ℂ)
    (hInitial : (∑ j, (initial j)ᴴ * initial j) ≤ 1) :
    (∑ j : J, ∑ h : NativeMBQCInterleavedHistory step layout k,
      refMass Ω (nativeMBQCInterleavedDirectOperator step cap layout (next j) (history j)
        (fun t _ => undo t) (initial j) k h)) ≤ Ω.trace.re := by
  obtain ⟨ρ,hρ,hTrace,h⟩ := nativeMBQCInterleavedDirectOperator_pullReference step cap layout undo hUndo k Ω hΩ
  simp_rw [h]
  exact (referenceMass_family_le ρ hρ initial hInitial).trans_eq (congrArg Complex.re hTrace)

theorem krausFamily_of_reference_le {I A B : Type*} [Fintype I] [Fintype A] [Fintype B] [DecidableEq A]
    (K : I → Matrix B A ℂ) (h : ∀ Ω : Matrix A A ℂ, Ω.PosSemidef → (∑ i, refMass Ω (K i)) ≤ Ω.trace.re) :
    (∑ i, (K i)ᴴ * K i) ≤ 1 := by
  apply Matrix.le_iff.mpr
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · change (1 - ∑ i, (K i)ᴴ * K i)ᴴ = _
    simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.conjTranspose_sum,
      Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]
  · intro x
    let Ω := Matrix.vecMulVec x (star x)
    have hΩ : Ω.PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
    have hQuad (M : Matrix A A ℂ) : (star x) ⬝ᵥ (M *ᵥ x) = (M * Ω).trace := by
      unfold Ω
      rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,dotProduct_comm]
    have hReal {z : ℂ} (hz : 0 ≤ z) : (z.re : ℂ) = z :=
      Complex.ext rfl (Complex.nonneg_iff.mp hz).2
    have hComplex : (star x) ⬝ᵥ ((1 - ∑ i, (K i)ᴴ * K i) *ᵥ x) =
        ((Ω.trace.re - ∑ i, refMass Ω (K i) : ℝ) : ℂ) := by
      rw [hQuad,Matrix.sub_mul,Matrix.one_mul,Matrix.sum_mul,Matrix.trace_sub,Matrix.trace_sum,
        Complex.ofReal_sub,Complex.ofReal_sum,hReal hΩ.trace_nonneg]
      apply congrArg (Ω.trace - ·)
      apply Finset.sum_congr rfl
      intro i _
      unfold refMass
      rw [hReal (hΩ.mul_mul_conjTranspose_same (K i)).trace_nonneg]
      exact (Matrix.trace_mul_cycle (K i) Ω (K i)ᴴ).symm
    rw [hComplex]
    exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sub_nonneg.mpr (h Ω hΩ))

/-- The output ciphertext components of the joint native preparation
have the full Kraus inequality on the surviving encrypted register. -/
theorem nativeMBQCInterleavedDirectOperator_jointKraus {J : Type*} [Fintype J] {n : ℕ} {D : ℕ → Type*}
    [∀ k, Fintype (D k)] [∀ k, DecidableEq (D k)] (step : ℕ → RoundStep n) (cap : ℕ)
    (layout : ∀ k, NativeMBQCReferenceLayout (D k) (D (k+1)))
    (undo : (k : ℕ) → Matrix (D k) (D k) ℂ) (hUndo : ∀ k, (undo k)ᴴ * undo k = 1) (k : ℕ)
    (next : J → Transcript → Str) (history : J → Transcript) (initial : J → Matrix (Qubits n) (D 0) ℂ)
    (hInitial : (∑ j, (initial j)ᴴ * initial j) ≤ 1) :
    let K j := nativeMBQCInterleavedDirectOperator step cap layout (next j) (history j) (fun t _ => undo t) (initial j) k
    (∑ j : J, ∑ h : NativeMBQCInterleavedHistory step layout k, (K j h)ᴴ * K j h) ≤ 1 := by
  intro K
  let F := fun p : J × NativeMBQCInterleavedHistory step layout k => K p.1 p.2
  have h := krausFamily_of_reference_le F (by
    intro Ω hΩ
    rw [Fintype.sum_prod_type]
    exact nativeMBQCInterleavedDirectOperator_jointBudget step cap layout undo hUndo k Ω hΩ next history initial hInitial)
  simpa only [Fintype.sum_prod_type,F] using h

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalFixedRawVertical


set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 9200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

private abbrev cvqcPrivate11_At (rows cols k : ℕ) :=
  MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)

/-- The original vertical graph operation retains every native vertex
at its unchanged original public address. -/
noncomputable def mbqcOriginalVerticalRetain {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) : cvqcPrivate11_At rows cols (k+1) ≃ cvqcPrivate11_At rows cols k :=
  have he : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k++[.vertical r c] := by
    obtain ⟨hk,hAt⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hAt]
  (Equiv.cast (congrArg (MBQCOriginalLiveVertex rows cols) he)).trans
    (mbqcOriginalLive_vertical rows cols ((brickworkEdges rows cols).take k) r c)

/-- A vertical native command leaves every retained vertex on its
original physical row and column. -/
theorem mbqcOriginalVerticalRetain_address {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (v : cvqcPrivate11_At rows cols (k+1)) :
    ((mbqcOriginalVerticalRetain h) v).val = v.val := by
  have he : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k++[.vertical r c] := by
    obtain ⟨hk,hAt⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,hAt]
  change ((Equiv.cast (congrArg (MBQCOriginalLiveVertex rows cols) he)) v).val = v.val
  exact mbqcOriginalLiveCast_address he v

private theorem cvqcPrivate11_padBank_reindex {V V' S : Type*} [Fintype V] [Fintype V'] (f : V' ≃ V)
    (key : V → MBQCPadWord.Key) (aux : Matrix S S ℂ) :
    let E := (Equiv.arrowCongr f (Equiv.refl Bool)).prodCongr (Equiv.refl S)
    mbqcOriginalPadBank (key ∘ f) aux = (mbqcOriginalPadBank key aux).submatrix E E := by
  intro E
  ext ⟨x,s⟩ ⟨y,t⟩
  let g (i : V) := padXT (key i).1 (key i).2 (x (f.symm i)) (y (f.symm i))
  have hProd := f.prod_comp g
  simp only [g,Equiv.symm_apply_apply] at hProd
  exact congrArg (fun z => z * aux s t) hProd

private theorem cvqcPrivate11_verticalEquiv_transport {rows cols row col : ℕ} {before after : List BrickworkEdge}
    (S : Type*) (he : after = before++[.vertical row col]) :
    let E : ((MBQCOriginalLiveVertex rows cols after → Bool) × S) ≃
        (MBQCOriginalLiveVertex rows cols before → Bool) × S := by
      rw [he]
      exact (Equiv.arrowCongr (mbqcOriginalLive_vertical rows cols before row col) (Equiv.refl Bool)).prodCongr
        (Equiv.refl S)
    let f := (Equiv.cast (congrArg (MBQCOriginalLiveVertex rows cols) he)).trans
      (mbqcOriginalLive_vertical rows cols before row col)
    E = (Equiv.arrowCongr f (Equiv.refl Bool)).prodCongr (Equiv.refl S) := by
  subst after
  rfl

/-- The physical vertical change of chart leaves its entire additional
reference unchanged. -/
theorem mbqcOriginalCopyVerticalEquiv_transport {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (S : Type*) :
    mbqcOriginalCopyVerticalEquiv S h =
      (Equiv.arrowCongr (mbqcOriginalVerticalRetain h) (Equiv.refl Bool)).prodCongr (Equiv.refl S) := by
  have ht : (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k++[.vertical r c] := by
    obtain ⟨hk,he⟩ := List.getElem?_eq_some_iff.mp h
    rw [List.take_succ_eq_append_getElem hk,he]
  exact cvqcPrivate11_verticalEquiv_transport (rows := rows) (cols := cols) S ht

/-- The actual vertical key cut followed by the original coordinate
change transports exactly the physical updated pad bank. -/
theorem mbqcOriginalVerticalPadBank_next {rows cols k r c : ℕ} {S : Type*}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (key : cvqcPrivate11_At rows cols k → MBQCPadWord.Key)
    (aux : Matrix S S ℂ) :
    let E := mbqcOriginalCopyVerticalEquiv S h
    mbqcOriginalPadBank ((mbqcOriginalVerticalKeyCut h) key) aux =
      (mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) aux).submatrix E E := by
  intro E
  let f := mbqcOriginalVerticalRetain h
  have hE : E = (Equiv.arrowCongr f (Equiv.refl Bool)).prodCongr (Equiv.refl S) := by
    exact mbqcOriginalCopyVerticalEquiv_transport h S
  have hKey : mbqcOriginalVerticalKeyCut h key = mbqcOriginalVerticalUpdatedKeys h key ∘ f := rfl
  rw [hE,hKey]
  exact cvqcPrivate11_padBank_reindex f _ aux

private theorem cvqcPrivate11_padReindex_apply {A B O : Type*} [Fintype A] [Fintype B] (E : B ≃ A)
    (G : Matrix O A ℂ) (D : Matrix A A ℂ) (ψ : A → ℂ) :
    (G.submatrix id E) *ᵥ ((D.submatrix E E) *ᵥ (ψ ∘ E)) = (G * D) *ᵥ ψ := by
  rw [Matrix.mulVec_mulVec,Matrix.submatrix_mul_equiv,Matrix.submatrix_mulVec_equiv]
  have h : (ψ ∘ E) ∘ E.symm = ψ := funext (fun i => congrArg ψ (E.apply_symm_apply i))
  rw [h,Function.comp_id]

/-- The literal vertical native raw response transports the original
live pads and plaintext on their exact successive charts, with the
public CZ absorbed into the carried outer coefficient. -/
theorem nativeMBQCOriginalFixedRawVertical {n rows cols k r c : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c))
    (step : RoundStep n) (raw : Qubits step.outW.length)
    (key : cvqcPrivate11_At rows cols k → MBQCPadWord.Key) (aux : Matrix S S ℂ)
    (G H : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
    (ψ φ : MBQCOriginalCopyBasis rows cols S k → ℂ) :
    let E := mbqcOriginalCopyVerticalEquiv S h
    let A := mbqcOriginalVerticalPlacedUndo h S
    let old := mbqcOriginalPadBank key aux
    let new := mbqcOriginalPadBank ((mbqcOriginalVerticalKeyCut h) key) aux
    let B := answerOperator step [] raw
    Matrix.vecMulVec ((B * G) *ᵥ (old *ᵥ ψ)) (star ((B * H) *ᵥ (old *ᵥ φ))) =
      Matrix.vecMulVec ((B * (G * A).submatrix id E) *ᵥ (new *ᵥ ((A *ᵥ ψ) ∘ E)))
        (star ((B * (H * A).submatrix id E) *ᵥ (new *ᵥ ((A *ᵥ φ) ∘ E)))) := by
  intro E A old new B
  let updated := mbqcOriginalPadBank (mbqcOriginalVerticalUpdatedKeys h key) aux
  have hNew : new = updated.submatrix E E := mbqcOriginalVerticalPadBank_next h key aux
  let ρ := Matrix.vecMulVec ψ (star φ)
  have hCross : (B*G*old) * ρ * (B*H*old)ᴴ = (B*G*A*updated*A) * ρ * (B*H*A*updated*A)ᴴ :=
    nativeMBQCOriginalVertical_replay_cross h key aux (B*G) (B*H) ρ
  unfold ρ at hCross
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec] at hCross
  rw [hNew]
  have hEval (K : Matrix (Qubits n) (MBQCOriginalCopyBasis rows cols S k) ℂ)
      (u : MBQCOriginalCopyBasis rows cols S k → ℂ) :
      (B * (K*A).submatrix id E) *ᵥ ((updated.submatrix E E) *ᵥ ((A *ᵥ u) ∘ E)) =
        (B*K*A*updated*A) *ᵥ u := by
    rw [← Matrix.mulVec_mulVec _ B, cvqcPrivate11_padReindex_apply E]
    simp only [Matrix.mulVec_mulVec,Matrix.mul_assoc]
  rw [hEval,hEval,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]
  exact hCross

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterProgress


set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8600

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The original edge dispatcher uses this exact list of copy sizes. -/
abbrev mbqcOriginalEdgeSizes (plans : List MBQCCopyPlan) : List ℕ :=
  (plans.map MBQCCopyPlan.dimensions).map MBQCDimensions.edgeRounds

private theorem cvqcPrivate12_mbqcOriginalEdgeSizes_length (plans : List MBQCCopyPlan) :
    (mbqcOriginalEdgeSizes plans).length = plans.length := by
  simp [mbqcOriginalEdgeSizes]

theorem mbqcOriginalEdgeSizes_at (plans : List MBQCCopyPlan) (j : Fin plans.length) :
    (mbqcOriginalEdgeSizes plans)[j.val]'(by rw [cvqcPrivate12_mbqcOriginalEdgeSizes_length]; exact j.isLt) =
      (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length := by
  simp only [mbqcOriginalEdgeSizes,List.getElem_map]
  rfl

/-- The addressed original copy at a literal global edge clock. -/
noncomputable def mbqcOriginalEdgeCopy (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    Fin plans.length :=
  let sizes := mbqcOriginalEdgeSizes plans
  ⟨(mbqcCopyAtRound sizes k).1,by
    obtain ⟨j,hj,_⟩ := mbqcCopyAtRound_within (sizes := sizes) hk
    rw [hj,← cvqcPrivate12_mbqcOriginalEdgeSizes_length]
    exact j.isLt⟩

/-- The clamped local edge clock at an original global cut. This also
describes the terminal rounds, when every copy remains fully live at
its final column and no edge is consumed. -/
def mbqcOriginalCopyProgress (plans : List MBQCCopyPlan) (k : ℕ) (j : Fin plans.length) : ℕ :=
  min (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length
    (k-((mbqcOriginalEdgeSizes plans).take j.val).sum)

private theorem cvqcPrivate12_sumTake_mono (xs : List ℕ) {a b : ℕ} (h : a ≤ b) : (xs.take a).sum ≤ (xs.take b).sum := by
  have he : (xs.take b).take a = xs.take a := by rw [List.take_take,Nat.min_eq_left h]
  have hs := congrArg List.sum (List.take_append_drop a (xs.take b))
  rw [List.sum_append,he] at hs
  omega

private theorem cvqcPrivate12_sumTake_next (xs : List ℕ) {a : ℕ} (ha : a < xs.length) :
    ((xs.take (a+1)).sum) = (xs.take a).sum + xs[a] := by
  rw [List.take_succ_eq_append_getElem ha,List.sum_append,List.sum_singleton]

theorem mbqcOriginalEdgeCopy_at (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let j := mbqcOriginalEdgeCopy plans hk
    let s := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    s < (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length := by
  intro j s
  obtain ⟨i,hi,hR⟩ := mbqcCopyAtRound_within (sizes := mbqcOriginalEdgeSizes plans) hk
  have he : i.val = j.val := hi.symm
  have hj : j.val < (mbqcOriginalEdgeSizes plans).length := by rw [cvqcPrivate12_mbqcOriginalEdgeSizes_length]; exact j.isLt
  let j' : Fin (mbqcOriginalEdgeSizes plans).length := ⟨j.val,hj⟩
  have hJ : i = j' := Fin.ext he
  have hBound : s < (mbqcOriginalEdgeSizes plans)[j.val]'hj := by
    change s < (mbqcOriginalEdgeSizes plans)[j']
    exact hJ ▸ hR
  rwa [mbqcOriginalEdgeSizes_at plans j] at hBound

/-- The local copy clock and its successor are the exact original
dispatcher offset and its successor. -/
theorem mbqcOriginalCopyProgress_current (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans) :
    let j := mbqcOriginalEdgeCopy plans hk
    let s := (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2
    mbqcOriginalCopyProgress plans k j = s ∧ mbqcOriginalCopyProgress plans (k+1) j = s+1 := by
  intro j s
  let sizes := mbqcOriginalEdgeSizes plans
  have hr : s = k-(sizes.take j.val).sum := mbqcCopyAtRound_offset sizes k
  have hStart : (sizes.take j.val).sum ≤ k := mbqcCopyAtRound_prefix_le sizes k
  have hEnd := mbqcOriginalEdgeCopy_at plans hk
  unfold mbqcOriginalCopyProgress
  have hNext : k+1-(sizes.take j.val).sum = s+1 := by omega
  rw [← hr,hNext,Nat.min_eq_right hEnd.le,Nat.min_eq_right (Nat.succ_le_of_lt hEnd)]
  exact ⟨rfl,rfl⟩

/-- An edge touches only its original addressed copy. Every earlier
last column, later graph input, and other resource stays at the same cut. -/
theorem mbqcOriginalCopyProgress_away (plans : List MBQCCopyPlan) {k : ℕ} (hk : k < mbqcPlanEdgeRounds plans)
    (j : Fin plans.length) (hj : j ≠ mbqcOriginalEdgeCopy plans hk) :
    mbqcOriginalCopyProgress plans (k+1) j = mbqcOriginalCopyProgress plans k j := by
  let sizes := mbqcOriginalEdgeSizes plans
  let i := mbqcOriginalEdgeCopy plans hk
  let s := (mbqcCopyAtRound sizes k).2
  have hStart : (sizes.take i.val).sum ≤ k := mbqcCopyAtRound_prefix_le sizes k
  have hOff : s = k-(sizes.take i.val).sum := mbqcCopyAtRound_offset sizes k
  have hEnd : s < (brickworkEdges plans[i].shape.rows plans[i].shape.columns).length := mbqcOriginalEdgeCopy_at plans hk
  have μ : j.val ≠ i.val := fun e => hj (Fin.ext e)
  unfold mbqcOriginalCopyProgress
  rcases lt_or_gt_of_ne μ with hl | hg
  · have hInter := (cvqcPrivate12_sumTake_mono sizes (Nat.succ_le_of_lt hl)).trans hStart
    have hj' : j.val < sizes.length := by rw [cvqcPrivate12_mbqcOriginalEdgeSizes_length]; exact j.isLt
    rw [cvqcPrivate12_sumTake_next sizes hj',mbqcOriginalEdgeSizes_at plans j] at hInter
    change min _ (k+1-(sizes.take j.val).sum) = min _ (k-(sizes.take j.val).sum)
    rw [Nat.min_eq_left (by omega),Nat.min_eq_left (by omega)]
  · have hInter := cvqcPrivate12_sumTake_mono sizes (Nat.succ_le_of_lt hg)
    have hi' : i.val < sizes.length := by rw [cvqcPrivate12_mbqcOriginalEdgeSizes_length]; exact i.isLt
    rw [cvqcPrivate12_sumTake_next sizes hi',mbqcOriginalEdgeSizes_at plans i] at hInter
    change min _ (k+1-(sizes.take j.val).sum) = min _ (k-(sizes.take j.val).sum)
    rw [Nat.sub_eq_zero_of_le (by omega : k+1 ≤ (sizes.take j.val).sum),
      Nat.sub_eq_zero_of_le (by omega : k ≤ (sizes.take j.val).sum)]

/-- All copies retain their original last-column coordinates after the
whole edge sweep, throughout every terminal conversion. -/
theorem mbqcOriginalCopyProgress_terminal (plans : List MBQCCopyPlan) {k : ℕ} (hk : mbqcPlanEdgeRounds plans ≤ k)
    (j : Fin plans.length) :
    mbqcOriginalCopyProgress plans k j = (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length := by
  let sizes := mbqcOriginalEdgeSizes plans
  have hJ : j.val < sizes.length := by rw [cvqcPrivate12_mbqcOriginalEdgeSizes_length]; exact j.isLt
  have ht := cvqcPrivate12_sumTake_mono sizes (show j.val+1 ≤ sizes.length from hJ)
  rw [List.take_length,cvqcPrivate12_sumTake_next sizes hJ,mbqcOriginalEdgeSizes_at plans j] at ht
  have hSum : sizes.sum ≤ k := hk
  unfold mbqcOriginalCopyProgress
  exact Nat.min_eq_left (by change _ ≤ k-(sizes.take j.val).sum; omega)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCFramedHistories


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 8250

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection
open scoped Matrix Classical

private abbrev cvqcPrivate13_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate13_Label (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate13_Word m k × cvqcPrivate13_Word m k

/-- The refinement of the original mixed-width graph density into its
complete Pauli histories and compatible private decoded outcomes. -/
abbrev NativeFramedOutcomes (m : ℕ → ℕ) (accept : ∀ k, Finset (cvqcPrivate13_Word m k)) (k h : ℕ) :=
  FutureUseOutcomes m (fun _ => 0) (fun j _ => accept j) k h

/-- The carried ciphertext operator sees only the complete original
public history and measured Pauli labels, independent of decoded rows. -/
noncomputable def nativeFramedOuterPath {n : ℕ} {C : ℕ → Type*} {m : ℕ → ℕ}
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → cvqcPrivate13_Label m k → Matrix (Qubits n) (C (k+1)) ℂ) :
    (k h : ℕ) → FutureUseMasks m k h → Matrix (Qubits n) (C k) ℂ →
      Matrix (Qubits n) (C (physicalReadPathEnd k h)) ℂ
  | _,0,_,G => G
  | k,h+1,q,G => nativeFramedOuterPath outer (k+1) h q.2 (outer k G q.1)

/-- The plaintext follows precisely the strict outcomes accepted at
each original graph cut. -/
def nativeFramedClearPath {S : ℕ → Type*} {m : ℕ → ℕ} (accept : ∀ k, Finset (cvqcPrivate13_Word m k))
    (clear : ∀ k, S k → cvqcPrivate13_Label m k → cvqcPrivate13_Word m k → S (k+1)) :
    (k h : ℕ) → FutureUseMasks m k h → NativeFramedOutcomes m accept k h → S k → S (physicalReadPathEnd k h)
  | _,0,_,_,ψ => ψ
  | k,h+1,q,d,ψ => nativeFramedClearPath accept clear (k+1) h q.2 d.2 (clear k ψ q.1 d.1.val)

/-- Index every accepted term by one independent mixed-width outer
Pauli tape, then by its private strict outcome history. -/
theorem nativeFramedSuffix_complete_histories {n : ℕ} {C S : ℕ → Type*} [∀ k, Fintype (C k)]
    {m : ℕ → ℕ} (accept : ∀ k, Finset (cvqcPrivate13_Word m k))
    (outer : ∀ k, Matrix (Qubits n) (C k) ℂ → cvqcPrivate13_Label m k → Matrix (Qubits n) (C (k+1)) ℂ)
    (clear : ∀ k, S k → cvqcPrivate13_Label m k → cvqcPrivate13_Word m k → S (k+1)) (finish : ∀ k, S k → C k → ℂ)
    (k h : ℕ) (G : Matrix (Qubits n) (C k) ℂ) (ψ : S k) :
    nativeFourFramedSuffix m accept (fun k A _ q => outer k A q) clear finish k h G ψ =
      ∑ q : FutureUseMasks m k h, ∑ d : NativeFramedOutcomes m accept k h,
        amplitudeDensity (nativeFramedOuterPath outer k h q G *ᵥ
          finish (physicalReadPathEnd k h) (nativeFramedClearPath accept clear k h q d ψ)) := by
  induction h generalizing k with
  | zero =>
    change amplitudeDensity (G *ᵥ finish k ψ) = ∑ _ : Unit, ∑ _ : Unit, amplitudeDensity (G *ᵥ finish k ψ)
    simp
  | succ h ih =>
    let Q := FutureUseMasks m (k+1) h
    let Y := NativeFramedOutcomes m accept (k+1) h
    let D := Matrix (Qubits n) (Qubits n) ℂ
    let F (q : cvqcPrivate13_Label m k) (y : cvqcPrivate13_Word m k) (p : Q) (t : Y) : D :=
      amplitudeDensity (nativeFramedOuterPath outer (k+1) h p (outer k G q) *ᵥ
        finish (physicalReadPathEnd (k+1) h) (nativeFramedClearPath accept clear (k+1) h p t (clear k ψ q y)))
    have hLeft : nativeFourFramedSuffix m accept (fun k A _ q => outer k A q) clear finish k (h+1) G ψ =
        ∑ q : cvqcPrivate13_Label m k, ∑ y ∈ accept k, ∑ p : Q, ∑ t : Y, F q y p t := by
      rw [nativeFourFramedSuffix]
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro y _
      exact ih (k+1) _ _
    rw [hLeft]
    change _ = ∑ p : cvqcPrivate13_Label m k × Q, ∑ t : ↥(accept k) × Y, F p.1 t.1 p.2 t.2
    rw [Fintype.sum_prod_type (fun p : cvqcPrivate13_Label m k × Q => ∑ t : ↥(accept k) × Y, F p.1 t.1 p.2 t.2)]
    apply Finset.sum_congr rfl
    intro q _
    rw [← Finset.sum_coe_sort (accept k) (fun y => ∑ p : Q, ∑ t : Y, F q y p t),Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro p _
    exact (Fintype.sum_prod_type (fun t : ↥(accept k) × Y => F q t.1 p t.2)).symm

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalCopyReference


set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical

/-- The original measured layout's inverse carries its additional
reference in the identity component. -/
theorem mbqcOriginalCopyMeasuredEquiv_reference {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*)
    (b : NativeMeasuredWord 1) (w : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) → Bool) (s : S) :
    (mbqcOriginalCopyMeasuredEquiv S h).symm (b,w,s) =
      (((mbqcOriginalCopyMeasuredEquiv Unit h).symm (b,w,())).1,s) := by
  let u := (mbqcOriginalCopyMeasuredEquiv Unit h).symm (b,w,())
  have hu := (mbqcOriginalCopyMeasuredEquiv Unit h).apply_symm_apply (b,w,())
  change mbqcOriginalCopyMeasuredEquiv Unit h u = (b,w,()) at hu
  rw [mbqcOriginalCopyMeasuredEquiv_value] at hu
  have hb : nativeMBQCMeasuredBit.symm (u.1 (mbqcOriginalHorizontalLeft h)) = b := congrArg Prod.fst hu
  have hw : (fun i => u.1 ((mbqcOriginalHorizontalSurvivors h i).val)) = w := congrArg (fun p => p.2.1) hu
  apply (mbqcOriginalCopyMeasuredEquiv S h).injective
  rw [Equiv.apply_symm_apply,mbqcOriginalCopyMeasuredEquiv_value]
  apply Eq.symm
  exact Prod.ext hb (Prod.ext hw rfl)

/-- Both parts of the original full measured chart act on the same
copy coordinates for every spectator register. -/
theorem mbqcOriginalHorizontalInputChart_reference {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (S : Type*)
    (b : NativeMeasuredWord 1) (a : Bool)
    (w : {v : MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take (k+1)) // v ≠ mbqcOriginalHorizontalRight h} → Bool)
    (s : S) :
    (mbqcOriginalHorizontalInputChart h S).symm (b,a,w,s) =
      (((mbqcOriginalHorizontalInputChart h Unit).symm (b,a,w,())).1,s) := by
  let u := ((mbqcOriginalHorizontalOutputChart h Unit).symm (a,w,())).1
  change (mbqcOriginalCopyMeasuredEquiv S h).symm (b,u,s) =
    (((mbqcOriginalCopyMeasuredEquiv Unit h).symm (b,u,())).1,s)
  exact mbqcOriginalCopyMeasuredEquiv_reference h S b u s

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCDiscardedResource


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open CCZInjection
open scoped Matrix Kronecker MatrixOrder ComplexOrder Classical

/-- Move a discarded terminal coordinate to a secret-independent outer
basis label. The earlier prover memory and all other registers stay. -/
noncomputable def discardedResourceResidual {A R B : Type*} [Fintype A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (K : Matrix B (A × R) ℂ) (a : A) : Matrix B R ℂ :=
  ((Real.sqrt (Fintype.card A) : ℂ)⁻¹) • (K * discardedBasisInclusion (R := R) a)

private theorem cvqcPrivate15_discardedResourceResidual_factor {A R B : Type*}
    [Fintype A] [Nonempty A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (K : Matrix B (A × R) ℂ) (a : A) (σ : Matrix R R ℂ) :
    discardedResourceResidual K a * σ * (discardedResourceResidual K a)ᴴ =
      ((Fintype.card A : ℝ)⁻¹ : ℂ) • (K * (discardedBasisInclusion (R := R) a * σ *
        (discardedBasisInclusion (R := R) a)ᴴ) * Kᴴ) := by
  let c : ℂ := (Real.sqrt (Fintype.card A) : ℂ)⁻¹
  have hCast : (Fintype.card A : ℂ) = ((Fintype.card A : ℝ) : ℂ) := by simp
  have hSquare : (Real.sqrt (Fintype.card A) : ℂ) * (Real.sqrt (Fintype.card A) : ℂ) = (Fintype.card A : ℂ) := by
    rw [hCast,← Complex.ofReal_mul,← pow_two,Real.sq_sqrt (by positivity)]
  have hC : star c * c = ((Fintype.card A : ℝ)⁻¹ : ℂ) := by
    unfold c
    simp only [Complex.star_def,map_inv₀,Complex.conj_ofReal,← mul_inv,hSquare,← hCast]
  change (c • (K * discardedBasisInclusion a)) * σ * (c • (K * discardedBasisInclusion a))ᴴ = _
  simp only [Matrix.smul_mul,Matrix.conjTranspose_smul,Matrix.mul_smul,smul_smul,hC,
    Matrix.conjTranspose_mul,Matrix.mul_assoc]

/-- Averaging the terminal pad of a discarded register admits a literal
basis-ensemble outer decomposition with the retained plaintext untouched. -/
theorem discardedResourceResidual_reconstruct {A R B : Type*}
    [Fintype A] [Nonempty A] [Fintype R] [DecidableEq A] [DecidableEq R]
    (K : Matrix B (A × R) ℂ) (σ : Matrix R R ℂ) :
    (∑ a : A, discardedResourceResidual K a * σ * (discardedResourceResidual K a)ᴴ) =
      K * ((((Fintype.card A : ℝ)⁻¹ : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ σ) * Kᴴ := by
  simp only [cvqcPrivate15_discardedResourceResidual_factor]
  rw [← Finset.smul_sum,← Matrix.sum_mul,← Matrix.mul_sum,sum_discardedBasisInclusions,
    Matrix.smul_kronecker,Matrix.mul_smul,Matrix.smul_mul]

/-- The outer basis ensemble preserves the full joint Kraus budget when
trap outputs or surplus real leaves lose their final pad keys. -/
theorem discardedResourceResidual_jointKraus {I A R B : Type*}
    [Fintype I] [Fintype A] [Nonempty A] [Fintype R] [Fintype B] [DecidableEq A] [DecidableEq R]
    (K : I → Matrix B (A × R) ℂ) (hK : (∑ i, (K i)ᴴ * K i) ≤ 1) :
    (∑ i : I, ∑ a : A, (discardedResourceResidual (K i) a)ᴴ * discardedResourceResidual (K i) a) ≤ 1 := by
  let G (p : I × A) := discardedResourceResidual (K p.1) p.2
  have h := krausFamily_of_reference_le G (by
    intro σ hσ
    let d : ℝ := (Fintype.card A : ℝ)⁻¹
    let Ω := ((d : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ σ
    have hΩ : Ω.PosSemidef := by
      have hScale : (d : ℂ) • (1 : Matrix A A ℂ) = d • (1 : Matrix A A ℂ) := by
        ext i j
        simp only [Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
      unfold Ω
      rw [hScale]
      exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ d)).kronecker hσ
    have hTrace : Ω.trace = σ.trace := by
      have hCard : (Fintype.card A : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      unfold Ω d
      rw [Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,Complex.ofReal_inv,
        Complex.ofReal_natCast,inv_mul_cancel₀ hCard,one_mul]
    rw [Fintype.sum_prod_type]
    have hEq (i : I) : (∑ a : A, refMass σ (G (i,a))) = refMass Ω (K i) := by
      simp only [G,refMass,← Complex.re_sum,← Matrix.trace_sum]
      simpa only [Ω,d,Complex.ofReal_inv] using
        congrArg (fun M : Matrix B B ℂ => M.trace.re) (discardedResourceResidual_reconstruct (K i) σ)
    simp only [hEq]
    exact (referenceMass_family_le Ω hΩ K hK).trans_eq (congrArg Complex.re hTrace))
  simpa only [Fintype.sum_prod_type,G] using h

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRealFrontier


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 9300

namespace QSampVerif

open scoped Classical

noncomputable section

private abbrev cvqcPrivate16_Live (rows cols k : ℕ) := MBQCOriginalLiveVertex rows cols ((brickworkEdges rows cols).take k)
private abbrev cvqcPrivate16_Open (rows cols k : ℕ) (r c : ℕ) :=
  c < cols ∧ BrickworkEdge.horizontal r c ∉ (brickworkEdges rows cols).take k

private theorem cvqcPrivate16_horizontal_mem_prefix {rows cols k r c : ℕ} (hr : r < rows) (hc : c+1 < cols) :
    BrickworkEdge.horizontal r c ∈ (brickworkEdges rows cols).take k ↔ brickworkHorizontalRound rows r c < k := by
  have hAt := brickworkHorizontalRound_getElem? hr hc
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    have hjk : j < k := (List.getElem?_eq_some_iff.mp hj).1.trans_le (by
      rw [List.length_take]
      exact min_le_left _ _)
    rw [List.getElem?_take_of_lt hjk] at hj
    rw [← brickworkHorizontalRound_of_index hr hc hj]
    exact hjk
  · intro hj
    exact List.mem_iff_getElem?.mpr ⟨_,(List.getElem?_take_of_lt hj).trans hAt⟩

private theorem cvqcPrivate16_horizontal_prefix_downward {rows cols k r c p : ℕ} (hr : r < rows) (hp : p < c)
    (h : BrickworkEdge.horizontal r c ∈ (brickworkEdges rows cols).take k) :
    BrickworkEdge.horizontal r p ∈ (brickworkEdges rows cols).take k := by
  have hCol : c+1 < cols := (brickworkEdges_inGrid rows cols (List.mem_of_mem_take h)).2.2.2
  have hTime := (cvqcPrivate16_horizontal_mem_prefix hr hCol).mp h
  have hBefore := brickworkHorizontalRound_before hr hp
  apply (cvqcPrivate16_horizontal_mem_prefix hr (by omega : p+1 < cols)).mpr
  unfold brickworkHorizontalRound at hTime
  omega

private theorem cvqcPrivate16_existsOpen (rows cols k r : ℕ) (hc : 0 < cols) : ∃ j, cvqcPrivate16_Open rows cols k r j := by
  refine ⟨cols-1,by omega,?_⟩
  intro hm
  have hBound : cols-1+1 < cols := (brickworkEdges_inGrid rows cols (List.mem_of_mem_take hm)).2.2.2
  omega

/-- One logical row inhabits its earliest live original graph vertex.
This address advances only when that row's horizontal reply is used. -/
def mbqcOriginalRealFront (rows cols k : ℕ) (hc : 0 < cols) (r : Fin rows) : cvqcPrivate16_Live rows cols k :=
  let j := Nat.find (cvqcPrivate16_existsOpen rows cols k r.val hc)
  let h := Nat.find_spec (cvqcPrivate16_existsOpen rows cols k r.val hc)
  ⟨(r,⟨j,h.1⟩),h.2⟩

theorem mbqcOriginalRealFront_row {rows cols k : ℕ} (hc : 0 < cols) (r : Fin rows) :
    (mbqcOriginalRealFront rows cols k hc r).val.1 = r := rfl

/-- A live vertex is on the real logical frontier exactly after the
incoming physical edge has taken place, including the initial column. -/
theorem mbqcOriginalRealFront_eq {rows cols k : ℕ} (hc : 0 < cols) (v : cvqcPrivate16_Live rows cols k) :
    mbqcOriginalRealFront rows cols k hc v.val.1 = v ↔
      v.val.2.val = 0 ∨ BrickworkEdge.horizontal v.val.1.val (v.val.2.val-1) ∈ (brickworkEdges rows cols).take k := by
  let r := v.val.1
  let c := v.val.2.val
  let h := cvqcPrivate16_existsOpen rows cols k r.val hc
  have hv : cvqcPrivate16_Open rows cols k r.val c := ⟨v.val.2.isLt,v.property⟩
  have hLe : Nat.find h ≤ c := Nat.find_min' h hv
  have hAt : mbqcOriginalRealFront rows cols k hc r = v ↔ Nat.find h = c := by
    constructor
    · intro he
      exact congrArg (fun w : cvqcPrivate16_Live rows cols k => w.val.2.val) he
    · intro he
      exact Subtype.ext (Prod.ext rfl (Fin.ext he))
  rw [hAt]
  constructor
  · intro he
    by_cases hZero : c = 0
    · exact Or.inl hZero
    · apply Or.inr
      by_contra hNot
      have hPrev : cvqcPrivate16_Open rows cols k r.val (c-1) := ⟨by have := hv.1; omega,hNot⟩
      have := Nat.find_min' h hPrev
      omega
  · rintro (hZero | hPrev)
    · omega
    · by_contra hNe
      have hLt : Nat.find h < c := by omega
      have hFound := Nat.find_spec h
      rcases lt_or_eq_of_le (show Nat.find h ≤ c-1 by omega) with hLess | hLast
      · exact hFound.2 (cvqcPrivate16_horizontal_prefix_downward r.isLt hLess hPrev)
      · exact hFound.2 (by simpa only [hLast] using hPrev)

private theorem cvqcPrivate16_edgePrefix_succ {rows cols k : ℕ} {edge : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some edge) :
    (brickworkEdges rows cols).take (k+1) = (brickworkEdges rows cols).take k ++ [edge] := by
  obtain ⟨hk,hEdge⟩ := List.getElem?_eq_some_iff.mp h
  rw [List.take_succ_eq_append_getElem hk,hEdge]

private theorem cvqcPrivate16_incoming_before {rows cols k r c : ℕ} {edge : BrickworkEdge}
    (h : (brickworkEdges rows cols)[k]? = some edge) (hr : r < rows) (hc : c < cols)
    (hPhase : 2*c ≤ brickworkEdgeOrder edge) :
    c = 0 ∨ BrickworkEdge.horizontal r (c-1) ∈ (brickworkEdges rows cols).take k := by
  by_cases hZero : c = 0
  · exact Or.inl hZero
  · apply Or.inr
    have hOld := List.mem_iff_getElem?.mpr
      ⟨_,brickworkHorizontalRound_getElem? hr (by omega : c-1+1 < cols)⟩
    exact brickworkEdge_mem_take_of_order_lt h hOld (by
      change 2*(c-1)+1 < brickworkEdgeOrder edge
      omega)

/-- The left endpoint of the actual horizontal cut is the current
logical row, and its successor is the same logical row after the cut. -/
theorem mbqcOriginalRealFront_horizontal {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hc : 0 < cols) :
    let a := mbqcOriginalHorizontalLeft h
    let b := mbqcOriginalHorizontalRight h
    mbqcOriginalRealFront rows cols k hc a.val.1 = a ∧
      mbqcOriginalRealFront rows cols (k+1) hc b.val.1 = b := by
  intro a b
  constructor
  · apply (mbqcOriginalRealFront_eq hc a).mpr
    change c = 0 ∨ BrickworkEdge.horizontal r (c-1) ∈ (brickworkEdges rows cols).take k
    exact cvqcPrivate16_incoming_before h a.val.1.isLt a.val.2.isLt (by simp [brickworkEdgeOrder])
  · apply (mbqcOriginalRealFront_eq hc b).mpr
    right
    change BrickworkEdge.horizontal r (c+1-1) ∈ (brickworkEdges rows cols).take (k+1)
    rw [Nat.add_sub_cancel,cvqcPrivate16_edgePrefix_succ h]
    exact List.mem_append_right _ List.mem_cons_self

/-- Each nonparticipating row keeps its exact frontier address at the
original horizontal read. -/
theorem mbqcOriginalRealFront_horizontal_away {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.horizontal r c)) (hc : 0 < cols)
    (i : Fin rows) (hi : i.val ≠ r) :
    (mbqcOriginalHorizontalSurvivors h (mbqcOriginalRealFront rows cols (k+1) hc i)).val =
      mbqcOriginalRealFront rows cols k hc i := by
  let v := mbqcOriginalRealFront rows cols (k+1) hc i
  let w := (mbqcOriginalHorizontalSurvivors h v).val
  have hAddr : w.val = v.val := mbqcOriginalHorizontalSurvivors_address h v
  have hFront : mbqcOriginalRealFront rows cols (k+1) hc v.val.1 = v := rfl
  have hEnter := (mbqcOriginalRealFront_eq hc v).mp hFront
  have hw : mbqcOriginalRealFront rows cols k hc w.val.1 = w := by
    apply (mbqcOriginalRealFront_eq hc w).mpr
    rw [hAddr]
    rcases hEnter with hZero | hIncoming
    · exact Or.inl hZero
    · right
      simp only [cvqcPrivate16_edgePrefix_succ h,List.mem_append,List.mem_singleton] at hIncoming
      rcases hIncoming with hOld | hNew
      · exact hOld
      · exact (hi (congrArg (fun e : BrickworkEdge => e.left.1) hNew)).elim
  change w = mbqcOriginalRealFront rows cols k hc i
  exact hw.symm.trans (congrArg (mbqcOriginalRealFront rows cols k hc) (congrArg Prod.fst hAddr))

/-- Both endpoints of an original vertical edge are on the logical
frontier, and that edge preserves every frontier address. -/
theorem mbqcOriginalRealFront_vertical {rows cols k r c : ℕ}
    (h : (brickworkEdges rows cols)[k]? = some (.vertical r c)) (hc : 0 < cols) :
    (∀ b : Fin 2, let v := mbqcOriginalVerticalEndpoints h b
      mbqcOriginalRealFront rows cols k hc v.val.1 = v) ∧
    ∀ i : Fin rows, mbqcOriginalVerticalRetain h (mbqcOriginalRealFront rows cols (k+1) hc i) =
      mbqcOriginalRealFront rows cols k hc i := by
  constructor
  · intro b v
    apply (mbqcOriginalRealFront_eq hc v).mpr
    change c = 0 ∨ BrickworkEdge.horizontal (r+b.val) (c-1) ∈ (brickworkEdges rows cols).take k
    exact cvqcPrivate16_incoming_before h v.val.1.isLt v.val.2.isLt (by simp [brickworkEdgeOrder])
  · intro i
    let v := mbqcOriginalRealFront rows cols (k+1) hc i
    let w := mbqcOriginalVerticalRetain h v
    have hAddr : w.val = v.val := mbqcOriginalVerticalRetain_address h v
    have hFront : mbqcOriginalRealFront rows cols (k+1) hc v.val.1 = v := rfl
    have hEnter := (mbqcOriginalRealFront_eq hc v).mp hFront
    have hw : mbqcOriginalRealFront rows cols k hc w.val.1 = w := by
      apply (mbqcOriginalRealFront_eq hc w).mpr
      rw [hAddr]
      simpa only [cvqcPrivate16_edgePrefix_succ h,List.mem_append,List.mem_singleton,reduceCtorEq,or_false] using hEnter
    change w = mbqcOriginalRealFront rows cols k hc i
    exact hw.symm.trans (congrArg (mbqcOriginalRealFront rows cols k hc) (congrArg Prod.fst hAddr))

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCFramedTraceArray


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.Distillation

open CCZInjection NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate17_Word (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k)
private abbrev cvqcPrivate17_Label (m : ℕ → ℕ) (k : ℕ) := cvqcPrivate17_Word m k × cvqcPrivate17_Word m k

/-- The given public chronological Pauli array and private decoding
array record the same letters as the complete native framed history. -/
def mbqcFramedTraceAgrees {m : ℕ → ℕ} {accept : ∀ k, Finset (cvqcPrivate17_Word m k)}
    (label : ∀ k, cvqcPrivate17_Label m k) (decoded : ∀ k, cvqcPrivate17_Word m k) :
    (k h : ℕ) → FutureUseMasks m k h → NativeFramedOutcomes m accept k h → Prop
  | _,0,_,_ => True
  | k,h+1,q,d => label k = q.1 ∧ decoded k = d.1.val ∧
      mbqcFramedTraceAgrees label decoded (k+1) h q.2 d.2

theorem mbqcFramedTraceAgrees_congr {m : ℕ → ℕ} {accept : ∀ k, Finset (cvqcPrivate17_Word m k)}
    {label other : ∀ k, cvqcPrivate17_Label m k} {decoded prior : ∀ k, cvqcPrivate17_Word m k}
    (k h : ℕ) (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h)
    (hLabel : ∀ j, k ≤ j → j < k+h → label j = other j)
    (hDecode : ∀ j, k ≤ j → j < k+h → decoded j = prior j)
    (hAgrees : mbqcFramedTraceAgrees label decoded k h q d) : mbqcFramedTraceAgrees other prior k h q d := by
  induction h generalizing k with
  | zero => exact trivial
  | succ h ih =>
    obtain ⟨p,qs⟩ := q
    obtain ⟨read,ds⟩ := d
    obtain ⟨hp,hRead,hTail⟩ := hAgrees
    exact ⟨(hLabel k le_rfl (by omega)).symm.trans hp,(hDecode k le_rfl (by omega)).symm.trans hRead,
      ih (k+1) qs ds (fun j hj hJ => hLabel j (by omega) (by omega))
        (fun j hj hJ => hDecode j (by omega) (by omega)) hTail⟩

/-- Every complete native framed history has loyal chronological
arrays, without imposing any continuation outside the used interval. -/
theorem mbqcFramedTraceAgrees_exists {m : ℕ → ℕ} {accept : ∀ k, Finset (cvqcPrivate17_Word m k)}
    (k h : ℕ) (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h) :
    ∃ (label : ∀ j, cvqcPrivate17_Label m j) (decoded : ∀ j, cvqcPrivate17_Word m j), mbqcFramedTraceAgrees label decoded k h q d := by
  induction h generalizing k with
  | zero => exact ⟨fun _ => (0,0),fun _ => 0,trivial⟩
  | succ h ih =>
    obtain ⟨p,qs⟩ := q
    obtain ⟨read,ds⟩ := d
    obtain ⟨label,decoded,hTail⟩ := ih (k+1) qs ds
    let L (j : ℕ) : cvqcPrivate17_Label m j := if he : k = j then he ▸ p else label j
    let D (j : ℕ) : cvqcPrivate17_Word m j := if he : k = j then he ▸ read.val else decoded j
    have hAgain := mbqcFramedTraceAgrees_congr (other := L) (prior := D) (k+1) h qs ds
      (fun j hj _ => by simp only [L,dif_neg (show k ≠ j by omega)])
      (fun j hj _ => by simp only [D,dif_neg (show k ≠ j by omega)]) hTail
    refine ⟨L,D,?_,?_,hAgain⟩
    · simp only [L,dif_pos rfl]
    · simp only [D,dif_pos rfl]

end QSampVerif.Distillation

end


