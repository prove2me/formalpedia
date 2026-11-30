-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.pairingKey_on_tops
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:50.955013+00:00
-- url     : https://prove2.me/submissions/bf67b309-d054-4ac6-b8fc-a2bd1437a141

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_20.hex_bc.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_onTops_of_supported
import Theorems.hex_c7.hex_aa.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twisted_row_supported_on_tops
import Theorems.hex_a5.hex_70.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_twisted_inverse_row_supported_on_tops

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
theorem _root_.solution (Fr : Frames n' r) (g : Matrix (Fin k) (Fin k) (WF p n')) (s : ℤ)
    (hs : posOf n' s ∈ Fr.TT) (hA : RowsEvenTopsBefore Fr s) (l : Fin r) : OnTops Fr (pairingKey p O Fr g s l) :=
  onTops_of_supported Fr (Subalgebra.sum_mem _ fun _ _ => Subalgebra.mul_mem _
    (Subalgebra.pow_mem _ (twisted_row_supported_on_tops Fr g _ (hA l.val l.isLt).2.1 _) _) (twisted_inverse_row_supported_on_tops Fr g s hs _))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
