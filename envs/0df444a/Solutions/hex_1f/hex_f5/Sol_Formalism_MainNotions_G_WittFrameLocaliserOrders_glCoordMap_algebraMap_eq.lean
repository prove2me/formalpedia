-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.glCoordMap_algebraMap_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:50:58.473703+00:00
-- url     : https://prove2.me/submissions/2eac0848-6781-4389-84d5-55a24ac038bc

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
variable (R0 : Type) [CommRing R0] [IsDomain R0] (n : ℕ)
local notation "K0" => FractionRing R0
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (a : MvPolynomial (Fin n × Fin n) R0) :
    glCoordRingMap R0 n (algebraMap _ (GLCoord R0 n) a) = algebraMap _ (GLCoord K0 n) (polyRingMap R0 n a) :=
  IsLocalization.Away.lift_eq _ (isUnit_generic_det_image R0 n) a
end Formalism.MainNotions.G.WittFrameLocaliserOrders
