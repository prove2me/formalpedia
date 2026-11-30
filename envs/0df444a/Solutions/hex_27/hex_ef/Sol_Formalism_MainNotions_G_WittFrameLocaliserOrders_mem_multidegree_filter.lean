-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.mem_multidegree_filter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:43:20.089981+00:00
-- url     : https://prove2.me/submissions/7bcb0a58-2ab3-41ca-b71a-4b6d1eea7c92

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
theorem _root_.solution {R : Type} [CommRing R] {ι : Type} {n : ℕ} (G : MvPolynomial (ι × Fin n) R) (d : ι → ℕ)
    (m : ι × Fin n →₀ ℕ) (h : m ∈ G.support.filter (fun m => (fun i => multideg m i) = d)) :
    (fun i => multideg m i) = d := (Finset.mem_filter.1 h).2
end Formalism.MainNotions.G.WittFrameLocaliserOrders
