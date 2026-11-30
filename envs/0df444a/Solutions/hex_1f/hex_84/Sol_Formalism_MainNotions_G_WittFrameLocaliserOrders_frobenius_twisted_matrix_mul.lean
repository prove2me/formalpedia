-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.frobenius_twisted_matrix_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:42:09.418253+00:00
-- url     : https://prove2.me/submissions/9d0e5504-f6de-42b9-9574-30e716ba7c20

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_30.hex_8d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigMat_eq_map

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
theorem _root_.solution (A B : Matrix (Fin k) (Fin k) (WF p n')) (a : ℤ) :
    sigMat p n' O (A * B) a = sigMat p n' O A a * sigMat p n' O B a := by
  rw [sigMat_eq_map, sigMat_eq_map, sigMat_eq_map, Matrix.map_mul]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
