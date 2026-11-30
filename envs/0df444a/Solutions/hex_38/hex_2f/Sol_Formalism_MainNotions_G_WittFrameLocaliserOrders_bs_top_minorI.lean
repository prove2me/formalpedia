-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bs_top_minorI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:49:18.471837+00:00
-- url     : https://prove2.me/submissions/0334108e-13df-4940-be55-06458713a49c

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_d1.hex_0e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_det_mem
import Theorems.hex_cf.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bs_top_xg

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
variable {r : ℕ} (Fr : Frames n' r)
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {L₁ N₁ : ℕ} (hV : Fr.Valid L₁ N₁) (g : Matrix (Fin k) (Fin k) (WF p n')) (j : ℤ)
    (I : Finset (Fin k)) : minorI p n' O Fr g j I ∈ supported (KK O) {v : TV n' k | v.1 ∈ Fr.TT} := by
  unfold minorI
  split_ifs with h
  · exact bs_det_mem _ _ fun l i => pow_mem (bs_top_xg Fr g _ (hV.2.2.2.2.1 j l.val l.2).1 _) _
  · exact zero_mem _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
