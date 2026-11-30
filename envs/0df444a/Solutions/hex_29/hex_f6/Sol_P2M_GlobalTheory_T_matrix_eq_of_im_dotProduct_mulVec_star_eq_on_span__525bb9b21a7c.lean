-- Prove2me | solution 1 for P2M_GlobalTheory_T_matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span__525bb9b21a7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:57.353219+00:00
-- url     : https://prove2.me/submissions/a6675dcc-5d17-4e18-b7a0-b27920dca508

import Mathlib
import Definitions.hex_81.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqOfImDotProductMulVecStarEqOnSpan
import Mathlib
import Definitions.hex_0b.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixEqOfImDotProductMulVecStarEqOnSpanStatement
import Theorems.hex_3a.hex_5f.Thm_GlobalTheory_matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) (H H' : Matrix (Fin g) (Fin g) ℂ) (S : Set (Fin g → ℂ)),
    Submodule.span ℝ S = ⊤ →
    (∀ a ∈ S, ∀ b ∈ S, (a ⬝ᵥ H.mulVec (star b)).im = (a ⬝ᵥ H'.mulVec (star b)).im) → H = H' := by
  first | exact @GlobalTheory.matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span | exact GlobalTheory.matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span | (intros; apply GlobalTheory.matrix_eq_of_im_dotProduct_mulVec_star_eq_on_span <;> assumption)
end _root_.GlobalTheory.T
