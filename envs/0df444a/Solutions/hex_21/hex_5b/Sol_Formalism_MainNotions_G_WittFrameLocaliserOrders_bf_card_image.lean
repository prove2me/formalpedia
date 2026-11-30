-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bf_card_image
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:00:27.776381+00:00
-- url     : https://prove2.me/submissions/c8b9fffe-bf71-4835-9fe9-574fd126c60c

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_56.hex_63.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bf_tp_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' : ℕ} [NeZero n'] (TT : Finset (Fin n')) (r u : ℕ)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {b : ℤ} (h : bf_MT TT r u b) (c0 m : ℕ) (he : Even c0) (h1 : 1 ≤ c0)
    (hm : ∀ k < m, c0 + 2 * k ≤ 6 * r + 1) :
    ((range m).image fun k => bf_tp TT u b (c0 + 2 * k)).card = m := by
  rw [card_image_of_injOn, card_range]
  intro k hk k' hk' hkk
  have hk1 := mem_range.1 (mem_coe.1 hk)
  have hk2 := mem_range.1 (mem_coe.1 hk')
  have hkk' : bf_tp TT u b (c0 + 2 * k) = bf_tp TT u b (c0 + 2 * k') := hkk
  by_contra hne
  rcases lt_or_gt_of_ne hne with hl | hl
  · have := bf_tp_lt TT r u h (c := c0 + 2 * k) (c' := c0 + 2 * k') (by omega) (hm k' hk2)
      (he.add (even_two_mul k)) (he.add (even_two_mul k')) (by omega)
    omega
  · have := bf_tp_lt TT r u h (c := c0 + 2 * k') (c' := c0 + 2 * k) (by omega) (hm k hk1)
      (he.add (even_two_mul k')) (he.add (even_two_mul k)) (by omega)
    omega
end Formalism.MainNotions.G.WittFrameLocaliserOrders
