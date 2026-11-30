-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_top_determinant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:22:31.666056+00:00
-- url     : https://prove2.me/submissions/d25670fc-2df0-4ff3-8479-27ce9ff6c463

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_73.hex_01.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_substitute_primal_top_variable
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
variable {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (Fr : Frames n' r) (hrk : r ≤ k) {g : Matrix (Fin k) (Fin k) (WF p n')}
    (hg : IsGLW g) (hn : Even n') (s : ℤ) (hA : RowsEvenTopsBefore Fr s) :
    subst p n' O w n' r g (Dtop p n' O Fr hrk g s) =
      MvPolynomial.map (algebraMap O (KK O)) (topPairingMatrix p O Fr hrk s).det := by
  unfold Dtop
  rw [AlgHom.map_det, RingHom.map_det]
  refine congrArg Matrix.det (Matrix.ext fun l i => ?_)
  show subst p n' O w n' r g (xg p n' O n' g (Arow Fr s l.val) (Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val) =
    MvPolynomial.map (algebraMap O (KK O)) (X (posOf n' (Arow Fr s l.val), Fin.castLE hrk i) ^ rowPowerExponent p Fr s l.val)
  rw [map_pow, map_pow, substitute_primal_top_variable w hrk hg hn _ (hA l.val l.isLt).1, MvPolynomial.map_X]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
