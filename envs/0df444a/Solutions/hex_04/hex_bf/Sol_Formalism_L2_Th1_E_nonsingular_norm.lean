-- Prove2me | solution 1 for Formalism.L2.Th1.E.nonsingular_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:32:44.63613+00:00
-- url     : https://prove2.me/submissions/c2cb3841-8bfd-4bc7-85ae-42e7df72e445

import Definitions.hex_37.hex_9f.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementU
import Definitions.hex_4e.hex_26.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_NonsingularNorm
import Theorems.hex_b8.hex_29.Thm_Formalism_L2_Th1_E_unitAtAlt_s_add
import Theorems.hex_e6.hex_3d.Thm_Formalism_L2_Th1_E_unitAtAlt_s_mul
import Theorems.hex_b6.hex_9c.Thm_Formalism_L2_Th1_E_unitAtAlt_disc_comb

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
open unitAtAlt WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
namespace Formalism.L2.Th1.E
theorem _root_.solution : NonsingNorm := by
  intro K _ _ W hW x y hx hy hE
  obtain ⟨h1, h2, h3, h4, h6, hΔ⟩ := hW
  have hFy : ‖2 * y + W.a₁ * x + W.a₃‖ ≤ 1 := by (repeat' (first | assumption | exact i_ofNat _ | apply i_add | apply i_sub | apply i_mul | apply i_neg | apply i_pow))
  have hFx : ‖3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y‖ ≤ 1 := by (repeat' (first | assumption | exact i_ofNat _ | apply i_add | apply i_sub | apply i_mul | apply i_neg | apply i_pow))
  by_contra hne
  push_neg at hne
  obtain ⟨hy1, hx1⟩ := hne
  have hy1' : ‖2 * y + W.a₁ * x + W.a₃‖ < 1 := lt_of_le_of_ne hFy hy1
  have hx1' : ‖3 * x ^ 2 + 2 * W.a₂ * x + W.a₄ - W.a₁ * y‖ < 1 := lt_of_le_of_ne hFx hx1
  have hlt : ‖W.Δ‖ < 1 := by
    rw [disc_comb W x y hE]
    apply s_add
    · exact s_mul hy1' (by (repeat' (first | assumption | exact i_ofNat _ | apply i_add | apply i_sub | apply i_mul | apply i_neg | apply i_pow)))
    · exact s_mul hx1' (by (repeat' (first | assumption | exact i_ofNat _ | apply i_add | apply i_sub | apply i_mul | apply i_neg | apply i_pow)))
  rw [hΔ] at hlt
  exact lt_irrefl _ hlt
end Formalism.L2.Th1.E
