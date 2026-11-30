-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.frame_first_entry_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:04.088082+00:00
-- url     : https://prove2.me/submissions/f19ab171-148e-402c-8de4-55665ff5959e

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
open MvPolynomial Finset Classical Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
variable {n' r : ℕ} [NeZero n'] {Fr : Frames n' r} {L₁ N₁ : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (j : ℤ) : ∀ i, i < r → Fr.fr j 0 ≤ Fr.fr j i := by
  obtain ⟨_, _, hstep, _⟩ := hV
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih => intro hi; exact le_trans (ih (by omega)) (le_of_lt (hstep j i hi))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
