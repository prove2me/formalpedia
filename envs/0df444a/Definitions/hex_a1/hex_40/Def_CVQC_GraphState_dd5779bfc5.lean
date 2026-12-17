-- Prove2me | Definitions.hex_a1.hex_40.Def_CVQC_GraphState_dd5779bfc5
-- name    : CVQC_GraphState_dd5779bfc5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T02:01:14.455561+00:00
-- url     : https://prove2.me/theorems/a1406d01-6684-5c5b-b7a8-91bb587d2a41
-- title:
--   MBQC Whole Horizontal
-- statement:
--   - **MBQC Whole Horizontal.** For one original key opening, the literal response matrix and raw report advance the verifier with the replayed successor key.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCWholeHorizontal](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCWholeHorizontal.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCWholeHorizontal.lean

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



set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev W := Fin 1 → ZMod 2

/-- For one original key opening, the literal response matrix and raw
report advance the verifier with the replayed successor key. -/
def originalHorizontalAcceptedCross {O R : Type*} [DecidableEq O] [Fintype R]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (mode : MBQCHorizontalMode) (o : MBQCHorizontalOpening)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    O → ℂ :=
  let msg := List.ofFn (phaseBits (mbqcHorizontalInstruction mode o.left o.right o.mask))
  let result := mbqcHorizontalResult mode o.left o.right o.mask o.raw
  let chart := nativeMBQCMeasuredChart R
  let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
  let original (M : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length) :=
    (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0) * old
  if result.2 then ∑ a : Qubits s.outW.length,
    nativeAcceptedOutput P (next result.1) (output result.1) start rounds (history ++ [(msg,List.ofFn a)])
      (Matrix.vecMulVec (original K a *ᵥ ψ) (star (original L a *ᵥ φ)))
  else 0

/-- The factored real or trap measurement sends the actual raw reply to
the same continuation, with the measured Pauli label kept private. -/
def factoredHorizontalAcceptedCross {O R A : Type*} [DecidableEq O] [Fintype R] [DecidableEq R] [Fintype A]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (physical : W × A ≃ Qubits P.n)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    O → ℂ :=
  let chart := nativeMBQCMeasuredChart R
  let V := (mbqcHorizontalKnownUndo δ ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
  let U := (mbqcHorizontalKnownTransform mode.angle ⊗ₖ (1 : Matrix R R ℂ)).submatrix chart chart
  let msg := List.ofFn (phaseBits δ)
  let S := padXT key.1 key.2 ⊗ₖ rest
  let pass (d : W) : Bool := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
  let localPart (F : W × (Bool × R) → ℂ) (q : W × W) :=
    let input := U *ᵥ F
    decodedCopyVector pass (match mode with
      | .real _ => teleportCopyBranch q input
      | .trap _ => TrapCopy.trapDecodedPauliBranch q input)
  ∑ a : Qubits s.outW.length, ∑ q : W × W,
    nativeAcceptedOutput P (next key) (output key) start rounds (history ++ [(msg,List.ofFn a)])
      ((nativeMBQCPauliRawBranch s cap msg physical (K * V) q a * S) *
        traceExtracted (Matrix.vecMulVec (localPart ψ q) (star (localPart φ q))) *
        (nativeMBQCPauliRawBranch s cap msg physical (L * V) q a * S)ᴴ)

private theorem reindexedHorizontalAcceptedCross {O R A : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    [Fintype A] (P : Prover) (s : RoundStep P.n) (cap : ℕ) (physical : W × A ≃ Qubits P.n)
    (mode : MBQCHorizontalMode) (δ : ZMod 8) (key : Key)
    (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ) (ψ φ : W × (Bool × R) → ℂ)
    (history : Transcript) (start rounds : ℕ) (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    (Fintype.card (W × W) : ℂ)⁻¹ •
      (∑ p : W × W, ∑ d : W, originalHorizontalAcceptedCross P s cap mode
        (mbqcOriginalHorizontalOpening mode δ key p d) K L rest ψ φ history start rounds next output) =
      factoredHorizontalAcceptedCross P s cap physical mode δ key K L rest ψ φ history start rounds next output := by
  let chart := nativeMBQCMeasuredChart R
  let msg := List.ofFn (phaseBits δ)
  let pass (d : W) : Bool := match mode with | .real _ => true | .trap checked => !checked || decide (d 0 = 0)
  let accept (a : Qubits s.outW.length) := nativeAcceptedOutput P (next key) (output key) start rounds
    (history ++ [(msg,List.ofFn a)])
  let original (M : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (a : Qubits s.outW.length) (p : W × W) (d : W) :=
    let o := mbqcOriginalHorizontalOpening mode δ key p d
    let old := ((padXT o.left.1 o.left.2 ⊗ₖ padXT o.right.1 o.right.2) ⊗ₖ rest).submatrix chart chart
    (if nativeMBQCClippedFirst cap a = o.raw then answerOperator s msg a * M else 0) * old
  let term (a : Qubits s.outW.length) (p : W × W) (d : W) :=
    accept a (Matrix.vecMulVec (original K a p d *ᵥ ψ) (star (original L a p d *ᵥ φ)))
  have hOriginal (p : W × W) (d : W) :
      originalHorizontalAcceptedCross P s cap mode (mbqcOriginalHorizontalOpening mode δ key p d)
        K L rest ψ φ history start rounds next output =
        if pass d then ∑ a, term a p d else 0 := by
    have h := mbqcOriginalHorizontalOpening_data mode δ key p d
    unfold originalHorizontalAcceptedCross
    dsimp only
    rw [h.1,h.2.2.2]
    rfl
  have hSwap (p : W × W) (d : W) : (if pass d then ∑ a, term a p d else 0) =
      ∑ a, if pass d then term a p d else 0 := by
    cases pass d <;> simp
  simp_rw [hOriginal,hSwap]
  have hReorder :
      (∑ p : W × W, ∑ d : W, ∑ a : Qubits s.outW.length, if pass d then term a p d else 0) =
        ∑ a : Qubits s.outW.length, ∑ p : W × W, ∑ d : W, if pass d then term a p d else 0 := by
    calc
      _ = ∑ p : W × W, ∑ a : Qubits s.outW.length, ∑ d : W, if pass d then term a p d else 0 := by
        apply Finset.sum_congr rfl
        intro p _
        exact Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [hReorder, Finset.smul_sum]
  have h := nativeMBQCOriginalHorizontal_accepted P s cap physical K L mode δ key rest ψ φ
    history start rounds (next key) (output key)
  dsimp only at h
  convert h using 1
  · apply Finset.sum_congr rfl
    intro a _
    simp only [Finset.sum_filter,map_smul,map_sum,term,apply_ite,map_zero]
    rfl
  · rfl

/-- Averaging all original X/T pads and the verifier's mask gives the
uniform public-angle and updated-key average of the exact factored
accepted cross term. The raw reply itself is summed as part of its
physical instrument. -/
theorem nativeMBQCWholeHorizontal_accepted {O R A : Type*} [DecidableEq O] [Fintype R] [DecidableEq R]
    [Fintype A] (P : Prover) (s : RoundStep P.n) (cap : ℕ) (physical : W × A ≃ Qubits P.n)
    (mode : MBQCHorizontalMode) (K L : Matrix (Qubits P.n) (W × (Bool × R)) ℂ) (rest : Matrix R R ℂ)
    (ψ φ : W × (Bool × R) → ℂ) (history : Transcript) (start rounds : ℕ)
    (next : Key → Transcript → Str) (output : Key → Transcript → Option O) :
    let f o := originalHorizontalAcceptedCross P s cap mode o K L rest ψ φ history start rounds next output
    (512 : ℂ)⁻¹ • (∑ left : Key, ∑ right : Key, ∑ mask : Bool, ∑ raw : Bool, f ⟨left,right,mask,raw⟩) =
      (128 : ℂ)⁻¹ • ∑ δ : ZMod 8, ∑ key : Key,
        factoredHorizontalAcceptedCross P s cap physical mode δ key K L rest ψ φ history start rounds next output := by
  intro f
  rw [mbqcOriginalHorizontalOpening_sum]
  have h δ key := reindexedHorizontalAcceptedCross P s cap physical mode δ key K L rest ψ φ
    history start rounds next output
  simp_rw [← h, ← Finset.smul_sum,smul_smul]
  congr 1
  have hCard : Fintype.card (W × W) = 4 := by decide
  rw [hCard]
  norm_num

end

end QSampVerif.NativeFixedTranscript


