-- Prove2me | Definitions.hex_ff.hex_52.Def_CVQC_CCZ_29ffe0f8bf
-- name    : CVQC_CCZ_29ffe0f8bf
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:34:58.5632+00:00
-- url     : https://prove2.me/theorems/ff5291ac-d889-5fa6-8bfe-3b95577313bc
-- title:
--   CCZ Native Original Decoder Retained Mass
-- statement:
--   - **CCZ Native Original Decoder Retained Mass.** Averaging the actual retained decoder key book separates the squared norm of the local clear state from its common ciphertext reference mass. The reference keeps the complete passive amplitude.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalDecoderRetainedMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderRetainedMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalDecoderRetainedMass.lean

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

import Definitions.hex_fe.hex_71.Def_CVQC_CCZ_ac59585a1c
import Definitions.hex_1e.hex_41.Def_CVQC_CCZ_b3c900b9dc



set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.TriorthogonalCCZ

open TrapCode CCZInjection Distillation
open scoped Classical Matrix Kronecker

private abbrev Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v

/-- Averaging the actual retained decoder key book separates the squared
norm of the local clear state from its common ciphertext reference
mass. The reference keeps the complete passive amplitude. -/
theorem originalDecoderRetainedPad_referenceMass {v : ℕ} {R : Type} {B : Type*}
    [Fintype R] [DecidableEq R] [Fintype B]
    (π : Equiv.Perm (Positions v)) (u : Bank v → ℂ) (η : R → ℂ)
    (G : Matrix B (OriginalDecoderPadReference v R) ℂ) :
    let E := originalDecoderRetainedReportEquiv v R
    let φ := (fun p : Bank v × R => u p.1 * η p.2) ∘ E
    let P (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      (∑ o : OriginalDecoderOutsidePads v, nativePlainMass (G *ᵥ (P o *ᵥ φ))) =
      nativePlainMass u * refMass ((liveReference (Bank v) (amplitudeDensity η)).submatrix E E) G := by
  intro E φ P
  let ρ := amplitudeDensity φ
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  have hTerm (o : OriginalDecoderOutsidePads v) :
      nativePlainMass (G *ᵥ (P o *ᵥ φ)) = refMass (P o * ρ * (P o)ᴴ) G := by
    rw [Matrix.mulVec_mulVec]
    change (∑ b, ‖((G * P o) *ᵥ φ) b‖ ^ 2) = _
    rw [← refMass_ket]
    simp only [refMass,ρ,amplitudeDensity,Matrix.conjTranspose_mul,Matrix.mul_assoc]
  have hAverage : (c : ℂ) • (∑ o : OriginalDecoderOutsidePads v, P o * ρ * (P o)ᴴ) =
      (liveReference (Bank v) (traceExtracted (ρ.submatrix E.symm E.symm))).submatrix E E := by
    simpa only [c,Complex.ofReal_inv,Complex.ofReal_natCast] using originalDecoderRetainedPad_average π ρ
  have hPlain : ρ.submatrix E.symm E.symm = amplitudeDensity (fun p : Bank v × R => u p.1 * η p.2) := by
    ext a b
    simp only [ρ,φ,amplitudeDensity,Matrix.submatrix_apply,Matrix.vecMulVec_apply,Pi.star_apply,
      Function.comp_apply,Equiv.apply_symm_apply]
  change c * (∑ o : OriginalDecoderOutsidePads v, nativePlainMass (G *ᵥ (P o *ᵥ φ))) = _
  simp only [hTerm,← refMass_sum,← refMass_realScale,hAverage,hPlain,traceExtracted_tensorAmplitude]
  have hScale : liveReference (Bank v) ((nativePlainMass u : ℂ) • amplitudeDensity η) =
      (nativePlainMass u : ℂ) • liveReference (Bank v) (amplitudeDensity η) := by
    simp only [liveReference,Matrix.kronecker_smul]
  rw [hScale]
  have hApply := congrFun (congrFun (Matrix.submatrix_smul (nativePlainMass u : ℂ)
    (liveReference (Bank v) (amplitudeDensity η))) E) E
  rw [hApply]
  rfl

end QSampVerif.TriorthogonalCCZ


