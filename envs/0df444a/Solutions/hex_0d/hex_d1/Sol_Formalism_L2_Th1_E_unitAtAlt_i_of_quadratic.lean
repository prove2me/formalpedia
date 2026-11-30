-- Prove2me | solution 1 for Formalism.L2.Th1.E.unitAtAlt.i_of_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:02:40.181261+00:00
-- url     : https://prove2.me/submissions/33f34511-6023-4d2a-8919-ec09a49f6942

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.unitAtAlt
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace Formalism.L2.Th1.E.unitAtAlt
theorem _root_.solution {t b c : K} (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1) (h : t ^ 2 + b * t = c) : ‖t‖ ≤ 1 := by
  by_contra hlt
  push_neg at hlt
  have h1 : t ^ 2 = c - b * t := by rw [← h]; ring
  have h2 : ‖t ^ 2‖ ≤ max ‖c‖ ‖b * t‖ := by
    rw [h1, sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_eq (by rw [norm_neg])
  rw [norm_pow] at h2
  have h3 : ‖b * t‖ ≤ ‖t‖ := by
    rw [norm_mul]
    calc ‖b‖ * ‖t‖ ≤ 1 * ‖t‖ := mul_le_mul_of_nonneg_right hb (norm_nonneg t)
      _ = ‖t‖ := one_mul _
  have h4 : max ‖c‖ ‖b * t‖ ≤ ‖t‖ := max_le (hc.trans hlt.le) h3
  have h5 : ‖t‖ * 1 < ‖t‖ * ‖t‖ := mul_lt_mul_of_pos_left hlt (by linarith)
  nlinarith [h2, h4, h5]
end Formalism.L2.Th1.E.unitAtAlt
