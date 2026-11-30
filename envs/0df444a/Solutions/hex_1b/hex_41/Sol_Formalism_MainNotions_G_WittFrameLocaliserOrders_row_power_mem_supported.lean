-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.row_power_mem_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:53:31.796423+00:00
-- url     : https://prove2.me/submissions/d2e2541d-7048-4707-a690-9e8c2c5a86d8

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders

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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (Fr : Frames n' r) (hrk : r ≤ k) (s : ℤ) (St : Set (TV n' k))
    (h : ∀ (l i : Fin r), (posOf n' (Arow Fr s l.val), Fin.castLE hrk i) ∈ St) (l i : Fin r) :
    topPairingMatrix p O Fr hrk s l i ∈ supported O St :=
  (supported O St).pow_mem (X_mem_supported.mpr (h l i)) _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
