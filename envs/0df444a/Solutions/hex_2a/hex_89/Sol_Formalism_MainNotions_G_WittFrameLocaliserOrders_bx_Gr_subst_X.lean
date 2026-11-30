-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bx_Gr_subst_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:33:43.282809+00:00
-- url     : https://prove2.me/submissions/7e8ca793-5f1d-4c24-9616-ed143f6d3d6e

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_56.hex_e4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_X_even
import Theorems.hex_3b.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_X_odd
import Theorems.hex_5e.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_inv_general
import Theorems.hex_52.hex_f2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_sum
import Theorems.hex_95.hex_c6.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_mul
import Theorems.hex_46.hex_51.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_newVar
import Theorems.hex_fd.hex_7a.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_bx_Gr_sig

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
variable {p n' : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O] [Algebra (WF p n') O] {k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (r : ℕ) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (v : TV n' k) :
    bx_Gr w r (subst p n' O w n' r g (X v)) := by
  obtain ⟨s, c⟩ := v
  by_cases hs : Even s.val
  · rw [subst_X_even w r g s hs c, sigmaMatrix_inv_general hg]
    exact bx_Gr_sum _ _ fun b _ => bx_Gr_mul (bx_Gr_newVar _) (bx_Gr_sig w r g⁻¹ _ b c)
  · rw [subst_X_odd w r g s hs c]
    exact bx_Gr_sum _ _ fun b _ => bx_Gr_mul (bx_Gr_newVar _) (bx_Gr_sig w r g _ c b)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
