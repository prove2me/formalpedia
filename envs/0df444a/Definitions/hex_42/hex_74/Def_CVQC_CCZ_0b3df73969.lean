-- Prove2me | Definitions.hex_42.hex_74.Def_CVQC_CCZ_0b3df73969
-- name    : CVQC_CCZ_0b3df73969
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:14:46.951485+00:00
-- url     : https://prove2.me/theorems/427416e8-901e-51ed-bac4-29b408ac3f08
-- title:
--   CCZ Native Original Clean Parent Fiber
-- statement:
--   - **CCZ Native Original Clean Parent Fiber.** Every traced lower word of the original one-bad branch leaves a scalar multiplying the original padded clean parent and exact passive amplitude. The residual uses only the public complete use report.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalCleanParentFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanParentFiber.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalCleanParentFiber.lean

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

import Definitions.hex_b7.hex_45.Def_CVQC_CCZ_fb74ae7957
import Definitions.hex_ce.hex_d7.Def_CVQC_CCZ_c51c84f76f
import Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343



set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 5200
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix Kronecker

variable {v depth ambient : ℕ} {before after : List PreparationTreeKind}
variable (P : CCZGlobalPreparationLayout v depth ambient before after)
variable (node : CCZTreeNode depth) (member : CCZPublicMembers depth)
private abbrev Ext := P.OriginalDecoderExternalReference node member
private abbrev Rest := P.OriginalDecoderNoLowerReference node member
private abbrev Passive := P.OriginalNodePassiveSpectators node member

/-- Every traced lower word of the original one-bad branch leaves a scalar
multiplying the original padded clean parent and exact passive amplitude.
The residual uses only the public complete use report. -/
theorem originalNodeRetiredParentOperator_cleanColumn {n : ℕ}
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (raw : Fin 14 → UseBankReports v)
    (H : Matrix (Qubits n) (RegisterBasis v 3 × P.Rest node member) ℂ)
    (hH : H * ((1 : Matrix (RegisterBasis v 3) (RegisterBasis v 3) ℂ) ⊗ₖ
      P.originalNodeRetiredFixedUseRecord node member split tr raw) = H)
    (π : Equiv.Perm (Positions v)) (k : RegisterKeys v 3) (l : SyndromeRetiredBank v)
    (c : (Fin 14 → RegisterBasis v 6) → ℂ) (η : P.Passive node member → ℂ) :
    let L := P.originalDecoderLowerBasis node member
    let K := P.originalNodeRetiredParentOperator node member split tr raw H
    let ξ (x : P.Ext node member) := c (P.originalUseDecoderLowerBank node member x) *
      η (P.originalNodeDecoderPassiveSpectators node member split tr x)
    H *ᵥ originalDecoderLiveMagicColumn π k (fun r => ξ (L.symm (l,r))) =
      c (fun i j => l (i,j)) • (K *ᵥ originalDecoderLiveMagicColumn π k η) := by
  intro L K ξ
  let E := P.originalNodeRetiredParentChart node member split tr
  let c' := c (fun i j => l (i,j))
  let ψ := originalDecoderLiveMagicColumn π k η
  have hψ : originalDecoderLiveMagicColumn π k (fun r => ξ (L.symm (l,r))) =
      (fun x => (c' • ψ) (E x).1) := by
    funext a
    let f := authenticatedMagicColumn π k a.1
    have h := P.originalNodeLowerCoefficient_passive node member split tr c η l a.2
    dsimp only at h
    change f * ξ (L.symm (l,a.2)) = c' * (f * η (E a).1.2)
    rw [show ξ (L.symm (l,a.2)) = c' * η (E a).1.2 from h,mul_left_comm]
  rw [hψ]
  calc
    _ = K *ᵥ (c' • ψ) :=
      P.originalNodeRetiredParentOperator_mulVec node member split tr raw H hH (c' • ψ)
    _ = _ := Matrix.mulVec_smul _ _ _

end QSampVerif.TriorthogonalCCZ.CCZGlobalPreparationLayout


