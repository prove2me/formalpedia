-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.onTops_of_supported
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:50:59.079185+00:00
-- url     : https://prove2.me/submissions/b243e3bf-78ca-43e8-aaac-0fb5559436bb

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
theorem _root_.solution {R : Type} [CommRing R] (Fr : Frames n' r) {h : MvPolynomial (TV n' k) R}
    (hh : h ∈ supported R {v : TV n' k | v.1 ∈ Fr.TT}) : OnTops Fr h :=
  fun _ hv => (mem_supported.mp hh) (Finset.mem_coe.mpr hv)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
