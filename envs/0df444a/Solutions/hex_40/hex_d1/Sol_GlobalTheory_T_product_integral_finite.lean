-- Prove2me | solution 1 for GlobalTheory.T.product_integral_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:59:19.349146+00:00
-- url     : https://prove2.me/submissions/75475909-d01f-4d8f-b94d-115f0fe625e3

import Mathlib
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFinite
import Mathlib
import Definitions.hex_ef.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductIntegralFiniteStatement
import Theorems.hex_34.hex_e7.Thm_P2M_GlobalTheory_setLIntegral_ball_pi_prod_lt_top__f594a8faeb24


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {e : ℕ} (r : ℝ) (f : Fin e → ℂ → ENNReal), (∀ k, Measurable (f k)) → (∀ k, ∫⁻ u in Metric.ball (0 : ℂ) r, f k u < ⊤) → ∫⁻ z in Metric.ball (0 : Fin e → ℂ) r, ∏ k, f k (z k) < ⊤ := by
  first | exact @GlobalTheory.setLIntegral_ball_pi_prod_lt_top' | exact GlobalTheory.setLIntegral_ball_pi_prod_lt_top' | (intros; apply GlobalTheory.setLIntegral_ball_pi_prod_lt_top' <;> assumption)
end _root_.GlobalTheory.T
