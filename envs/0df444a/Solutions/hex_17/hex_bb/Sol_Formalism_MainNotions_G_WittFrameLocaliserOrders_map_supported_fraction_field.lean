-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.map_supported_fraction_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:45:16.057504+00:00
-- url     : https://prove2.me/submissions/b539ac33-1199-4c21-8a08-8a058e00cffe

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable {n' k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] (s : Set (TV n' k)) (P : MvPolynomial (TV n' k) O)
    (h : P ∈ supported O s) : MvPolynomial.map (algebraMap O (KK O)) P ∈ supported (KK O) s :=
  mem_supported.mpr (subset_trans (Finset.coe_subset.mpr (vars_map _ _)) (mem_supported.mp h))
end Formalism.MainNotions.G.WittFrameLocaliserOrders
