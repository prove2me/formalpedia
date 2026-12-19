-- Prove2me | Definitions.hex_fb.hex_50.Def_CVQC_CCZ_c5ab5b71e9
-- name    : CVQC_CCZ_c5ab5b71e9
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:01:22.279538+00:00
-- url     : https://prove2.me/theorems/fb507e23-3b3a-580e-8619-867da619ab89
-- title:
--   CCZ Native Original Reconstructed Active Density
-- statement:
--   - **CCZ Native Original Reconstructed Active Density.** The reconstructed fault acts on original decoder data registers. An arbitrary external operator can remain outside that fixed fault.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalReconstructedActiveDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedActiveDensity.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedActiveDensity.lean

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

import Definitions.hex_b3.hex_95.Def_CVQC_CCZ_eff0d1be22
import Definitions.hex_32.hex_93.Def_CVQC_CCZ_591866cd14



set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev Width (v : ℕ) := 1*(3*7^v+3*7^v)
private abbrev Word (v : ℕ) := NativeMeasuredWord (Width v)
private abbrev InactiveKeys (v : ℕ) := OriginalDecoderInactiveSlot → Pad (Positions v)
private abbrev InactiveReports (v : ℕ) := OriginalDecoderInactiveSlot → Report v

/-- The reconstructed fault acts on original decoder data registers.
An arbitrary external operator can remain outside that fixed fault. -/
theorem originalDecoderRetainedPauli_commuteExternal {v : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (p : OriginalDecoderOutsideData → Pad (Positions v)) (Ω : Matrix R R ℂ) :
    let T := originalDecoderRetainedPauli (Ref := R) p
    let U : Matrix (OriginalDecoderPadReference v R) (OriginalDecoderPadReference v R) ℂ :=
      (1 : Matrix (OriginalDecoderOutsideData → Report v) (OriginalDecoderOutsideData → Report v) ℂ) ⊗ₖ
        ((1 : Matrix (RegisterBasis v 11) (RegisterBasis v 11) ℂ) ⊗ₖ Ω)
    T * U = U * T := by
  intro T U
  let C := OriginalDecoderPadReference v R
  have hU (ψ : C → ℂ) (x : C) : (U *ᵥ ψ) x = (Ω *ᵥ fun r => ψ (x.1,x.2.1,r)) x.2.2 := by
    rcases x with ⟨a,b,r⟩
    unfold U
    rw [identity_kronecker_mulVec_fiber,identity_kronecker_mulVec_fiber]
  ext a b
  let ψ (x : C) := if x = b then (1 : ℂ) else 0
  have hColumn (W : Matrix C C ℂ) : (W *ᵥ ψ) a = W a b := by
    simp only [Matrix.mulVec,dotProduct,ψ,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_eq_single b]
    · rw [if_pos rfl]
    · intro x _ hx
      rw [if_neg hx]
    · simp
  rw [← hColumn (T*U),← hColumn (U*T),← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  change (originalDecoderRetainedPauli p *ᵥ (U *ᵥ ψ)) a = (U *ᵥ (originalDecoderRetainedPauli p *ᵥ ψ)) a
  rw [hU (originalDecoderRetainedPauli p *ᵥ ψ) a,originalDecoderRetainedPauli_apply]
  have hψ (r : R) := originalDecoderRetainedPauli_apply p ψ (a.1,a.2.1,r)
  dsimp only at hψ
  simp only [hU,hψ]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum,mul_left_comm]

/-- On the original accepted Bell rows for this exact reconstructed
syndrome fault, every effective-low component keeps only the ideal
original parent below its live key. The coefficient is the original
Bell outcome weight and the Pauli remains on the ciphertext side. -/
theorem originalDecoderReconstructedRows_activeLow {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient) (decoded : Fin 11 → BellLabel)
    (d : OriginalDecoderPauliTape v) (bad : Fin 14) (syn : SyndromeRegisters (Pad (Positions v)))
    (k : RegisterKeys v 3) (η : R → ℂ) (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (hLow : effectiveDecoderLowWeight v bad syn (originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d))) :
    let m : ℕ → ℕ := fun _ => Width v
    let path := originalDecoderLiteralReadPath cap F π decoded
    let w i := path.select i (path.raw i)
    let test (i : ℕ) (_ : Word v) := path.accept i
    let Y := FutureUseOutcomes m w test 0 11
    let φ := originalDecoderReconstructedRows π bad syn η
    let A := originalDecoderActiveBasis v R
    let T := originalDecoderReceiverFrame (R := R) decoded
    let P := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
    let ρ (y : Y) := amplitudeDensity (Tᴴ *ᵥ originalDecoderLiteralClearRow π cap F decoded
      (originalDecoderAbsolutePauliTape d) φ y)
    let σ (y : Y) := P * traceExtracted ((ρ y).submatrix A.symm A.symm) * Pᴴ
    let H (i : InactiveReports v) := discardedResourceResidual (G.submatrix id A.symm) i
    let U := originalDecoderRetainedPauli (Ref := R) (originalDecoderReconstructedOutsidePauli bad syn)
    let H' (i : InactiveReports v) := discardedResourceResidual ((G*U).submatrix id A.symm) i
    let raw (j : Fin 11) := originalDecoderClippedBell v cap (F.raw j.val)
    let pads := originalDecoderHistoryPads (originalDecoderAbsolutePauliTape d)
    let e j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).1
    let f j := (decoderEffectiveFaults (reconstructedDecoderInput bad syn) pads j).2
    let o : OriginalDecoderOutsidePads v := (fun _ => ⟨0,0⟩,fun _ => ⟨0,0⟩)
    (Fintype.card (Fin 11 → Word v) : ℂ) • (∑ y : Y, ∑ i : InactiveReports v, H i * σ y * (H i)ᴴ) =
      if bellPairHistoryPasses v 11 π e f then
        (↑(originalDecoderCleanWeight π o decoded raw) : ℂ) •
          ∑ i : InactiveReports v, H' i * amplitudeDensity (originalDecoderLiveMagicColumn π k η) * (H' i)ᴴ
      else 0 := by
  intro m path w test Y φ A T P ρ σ H U H' raw pads e f o
  let c := (Fintype.card (Fin 11 → Word v) : ℂ)
  let p := (Fintype.card (InactiveKeys v) : ℂ)⁻¹
  let Q (r : InactiveKeys v) := originalDecoderRetainedPad π
    ((originalDecoderFinalActivePadTape π decoded).symm (r,k)) (1 : Matrix R R ℂ)
  let X (r : InactiveKeys v) := originalDecoderLiteralClearDensity π cap F decoded
    (originalDecoderAbsolutePauliTape d) φ (G*Q r)
  have hRows : p • (∑ r, X r) = ∑ y : Y, ∑ i : InactiveReports v, H i * σ y * (H i)ᴴ :=
    originalDecoderLiteralClearDensity_inactiveAverage π cap F decoded (originalDecoderAbsolutePauliTape d) k φ G
  calc
    _ = c • (p • ∑ r, X r) := congrArg (c • ·) hRows.symm
    _ = p • ∑ r, c • X r := by rw [smul_comm c p,Finset.smul_sum]
    _ = _ := originalDecoderReconstructedRows_lowWeight_retire π cap F decoded d bad syn k η G hWidth hLow

end QSampVerif.TriorthogonalCCZ


