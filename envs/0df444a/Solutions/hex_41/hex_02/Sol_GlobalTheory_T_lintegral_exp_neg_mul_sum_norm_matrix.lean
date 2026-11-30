-- Prove2me | solution 1 for GlobalTheory.T.lintegral_exp_neg_mul_sum_norm_matrix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:57:11.494195+00:00
-- url     : https://prove2.me/submissions/7b337c3b-0f88-43f1-bc1c-7cd5ac8a85d6

import Mathlib
import Definitions.hex_dc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralExpNegMulSumNorm
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_1a.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralExpNegMulSumNormStatement
import Theorems.hex_dd.hex_7e.Thm_GlobalTheory_CartanInt_lintegral_exp_neg_mul_sum_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (b : ℝ), 0 < b → ∫⁻ B : Fin p → Fin q → ℂ, ENNReal.ofReal (Real.exp (-(b * ∑ i, ∑ j, ‖B i j‖))) = ENNReal.ofReal ((2 * Real.pi / b ^ 2) ^ (p * q)) := by
  first | exact @GlobalTheory.CartanInt.lintegral_exp_neg_mul_sum_norm | exact GlobalTheory.CartanInt.lintegral_exp_neg_mul_sum_norm | (intros; apply GlobalTheory.CartanInt.lintegral_exp_neg_mul_sum_norm <;> assumption)
end _root_.GlobalTheory.T
