-- Prove2me | solution 1 for P2M_GlobalTheory_ChTwoBlockDiag_mdbar_blockDiagonal__4240ea35b800
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:08:06.45782+00:00
-- url     : https://prove2.me/submissions/ad217810-8887-4354-8623-b0c9f06dd5f5

import Mathlib
import Definitions.hex_80.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExtFormAdjEqNegSecondForm
import Definitions.hex_be.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoBlockDiagonalSum
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Filter Topology GlobalTheory.HermFrame
open GlobalTheory GlobalTheory.ChTwoBlockDiag
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [DecidableEq ι] {μ : ι → ℕ}
namespace GlobalTheory.ChTwoBlockDiag
theorem _root_.solution (A : ∀ τ, E → Matrix (Fin (μ τ)) (Fin (μ τ)) ℂ) (z ξ : E) :
    mdbar (fun x => blockDiagonal' fun τ => A τ x) z ξ =
      blockDiagonal' fun τ => mdbar (A τ) z ξ := by
  ext ⟨i, a⟩ ⟨j, b⟩
  by_cases h : i = j
  · subst h
    simp only [mdbar_apply, blockDiagonal'_apply_eq]
  · simp [mdbar_apply, blockDiagonal'_apply_ne _ _ _ h]
end GlobalTheory.ChTwoBlockDiag
