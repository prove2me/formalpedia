-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.eq_sum_multidegree_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:47:10.946946+00:00
-- url     : https://prove2.me/submissions/851e4b23-4646-432a-8904-8ecb0aeaa0f7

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
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} (G : MvPolynomial (ι × Fin n) R) :
    G = ∑ d ∈ G.support.image (fun m => fun i => multideg m i), multidegreeComponent d G := by
  conv_lhs => rw [← G.support_sum_monomial_coeff]
  unfold multidegreeComponent
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun m => fun i => multideg m i)
    (t := G.support.image (fun m => fun i => multideg m i)) (fun m hm => Finset.mem_image_of_mem _ hm)]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
