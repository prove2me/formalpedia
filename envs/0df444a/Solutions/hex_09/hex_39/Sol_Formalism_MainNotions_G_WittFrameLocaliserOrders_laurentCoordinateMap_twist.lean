-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.laurentCoordinateMap_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:05:26.017055+00:00
-- url     : https://prove2.me/submissions/9801a6fa-9496-4a1a-b385-8ca7fa61705a

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_e2.hex_62.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentRingMap_alt
import Theorems.hex_0f.hex_14.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentRingMap_genericMatrix
import Theorems.hex_b3.hex_5f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_laurentRingMap_inverse_matrix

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
theorem _root_.solution (j : Fin n) (k : ℤ) : (twistMat R0 n j k).map (laurentRingMap R0 n) = twistMat K0 n j k := by
  unfold twistMat
  rw [Matrix.map_mul, Matrix.map_mul, laurentRingMap_genericMatrix, laurentRingMap_inverse_matrix, Matrix.diagonal_map (map_zero _)]
  congr 3
  funext a
  split_ifs
  · exact laurentRingMap_alt R0 n k
  · exact map_one _
end Formalism.MainNotions.G.WittFrameLocaliserOrders
