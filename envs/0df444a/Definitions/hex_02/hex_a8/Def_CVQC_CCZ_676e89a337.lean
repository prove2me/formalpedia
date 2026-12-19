-- Prove2me | Definitions.hex_02.hex_a8.Def_CVQC_CCZ_676e89a337
-- name    : CVQC_CCZ_676e89a337
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:24:25.026753+00:00
-- url     : https://prove2.me/theorems/02a81705-59df-5ec7-a67b-7bfb945a7402
-- title:
--   CCZ Native Original Parent Pad Charge
-- statement:
--   - **CCZ Native Original Parent Pad Charge.** Averaging the original surviving triple pad yields exactly the clear parent weight times the common ciphertext reference, preserving the same joint outside column.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalParentPadCharge](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalParentPadCharge.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalParentPadCharge.lean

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

import Definitions.hex_9e.hex_a8.Def_CVQC_CCZ_a7913c44cd
import Definitions.hex_3b.hex_86.Def_CVQC_CCZ_71546fb589



set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 7100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

/-- Averaging the original surviving triple pad yields exactly the
clear parent weight times the common ciphertext reference, preserving
the same joint outside column. -/
theorem originalRetainedParentPad_weight {v : ℕ} {R : Type} {O : Type*}
    [DecidableEq R] [Fintype R] [Fintype O]
    (π : Equiv.Perm (Positions v)) (p : RegisterBasis v 3 → ℂ) (c : R → ℂ)
    (K : Matrix O (RegisterBasis v 3 × R) ℂ) :
    (Fintype.card (RegisterKeys v 3) : ℝ)⁻¹ * ∑ k : RegisterKeys v 3,
      nativePlainMass (K *ᵥ (fun a => (packetBankPadMatrix π k *ᵥ p) a.1 * c a.2)) =
      nativePlainMass p * refMass (liveReference (RegisterBasis v 3) (amplitudeDensity c)) K := by
  let ψ (a : RegisterBasis v 3 × R) := p a.1 * c a.2
  let A (k : RegisterKeys v 3) := packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)
  have hVec (k : RegisterKeys v 3) : A k *ᵥ ψ =
      fun a => (packetBankPadMatrix π k *ᵥ p) a.1 * c a.2 := by
    funext a
    change ((packetBankPadMatrix π k ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (a.1,a.2) = _
    rw [matrixTensorIdentity_mulVec]
    simp only [ψ,Matrix.mulVec,dotProduct,mul_assoc,Finset.sum_mul]
  have hEach (k : RegisterKeys v 3) :
      nativePlainMass (K *ᵥ (A k *ᵥ ψ)) = refMass (A k * amplitudeDensity ψ * (A k)ᴴ) K := by
    rw [← syndromeDecoderDensity_mulVec]
    exact (refMass_ket (A k *ᵥ ψ) K).symm
  simp only [← hVec,hEach,← refMass_sum,← refMass_realScale]
  simp only [Complex.ofReal_inv,Complex.ofReal_natCast]
  have h := packetBankPadMatrix_indexed_average (I := Fin 3) π (amplitudeDensity ψ)
  change refMass ((Fintype.card (RegisterKeys v 3) : ℂ)⁻¹ • (∑ k : RegisterKeys v 3,
    A k * amplitudeDensity ψ * (A k)ᴴ)) K = _
  rw [h]
  have ht : traceExtracted (amplitudeDensity ψ) = (nativePlainMass p : ℂ) • amplitudeDensity c :=
    traceExtracted_tensorAmplitude p c
  rw [ht,liveReference,Matrix.kronecker_smul]
  rfl

end QSampVerif.TriorthogonalCCZ


