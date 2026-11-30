-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.raw_term_order_ge_off_plane
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:19.808421+00:00
-- url     : https://prove2.me/submissions/5a422cd2-d1fa-4285-af7b-707306a9f853

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_21.hex_ca.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_raw_symbol_integral
import Theorems.hex_24.hex_8e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_orderGe_iff_inWPow_subst
import Theorems.hex_8e.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_raw_symbol_order_other_planes

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hL1 : Conclusion1 D) (hT : RawTermOnTops D) : RawSymbolOrderRemaining D := by
  intro p n' r k _ _ O _ _ _ _ S hO hH Fr L₁ N₁ hV Q hQ g hg c' mu la τ hτ hτ'
  refine ⟨raw_symbol_integral S.w Fr hH.2.2.1 Q hg c' mu la τ hτ,
    hT p n' r k O S hO hH Fr L₁ N₁ hV Q hQ g hg c' mu la τ hτ hτ', fun g' hg' hne => ?_⟩
  rw [orderGe_iff_inWPow_subst]
  exact raw_symbol_order_other_planes S.w Fr hH.2.2.1 Q hg c' mu la τ hτ hg'
    ((orderGe_iff_inWPow_subst _ _ _ _).1 (hL1 p n' r k O S hO hH Fr L₁ N₁ hV g g' hg hg' hne))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
