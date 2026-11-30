-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.symbol_valuation_margin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:44:10.299209+00:00
-- url     : https://prove2.me/submissions/41c91eeb-9e61-4fcf-86db-4a5214e83095

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_54.hex_c2.Thm_Formalism_CountingSumsFrames_Top_lemma4Arith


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
theorem _root_.solution {n' r : ℕ} [NeZero n'] (p : ℕ) (Fr : Frames n' r) (deg : Fin n' → ℕ) (Y : ℝ) (k : ℕ) (j x : ℤ)
    (B' ms val : ℝ) (h0 : 0 ≤ Bo p Fr deg j x) (hB' : B' ≤ Bo p Fr deg j x / 80)
    (hsl : (sl p Fr deg Y k j x : ℝ) ≤ Bo p Fr deg j x / 100) (hms : ms ≤ (sl p Fr deg Y k j x : ℝ))
    (hval : Bo p Fr deg j x / 2 - sl p Fr deg Y k j x ≤ val) :
    Bo p Fr deg j x / 4 + ms ≤ val - B' ∧ ms ≤ Bo p Fr deg j x / 4 :=
  Formalism.CountingSumsFrames.Top.lemma4Arith _ _ _ _ _ h0 hB' hsl hms hval
end Formalism.MainNotions.G.WittFrameLocaliserOrders
