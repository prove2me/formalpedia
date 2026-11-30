-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.subst_X_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:54:54.101798+00:00
-- url     : https://prove2.me/submissions/e35696b5-0b78-481d-9666-56d2cd59ee48

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_02.hex_51.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_sum
import Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul
import Theorems.hex_56.hex_e4.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_X_even
import Theorems.hex_3b.hex_e8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_subst_X_odd
import Theorems.hex_5e.hex_2d.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_inv_general
import Theorems.hex_21.hex_72.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_sigmaMatrix_entry_integral
import Theorems.hex_0e.hex_2f.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_new_variable_integral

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
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsDomain O]
variable {n' : ℕ} [NeZero n'] [Algebra (WF p n') O] {k : ℕ}
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (w : O) (r : ℕ) {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (v : TV n' k) :
    InWj w (subst p n' O w n' r g (X v)) 0 := by
  obtain ⟨s, c⟩ := v
  by_cases hs : Even s.val
  · rw [subst_X_even w r g s hs c, sigmaMatrix_inv_general hg]
    exact inWj_sum _ _ fun b _ => inWPow_zero_mul (new_variable_integral w r _) (sigmaMatrix_entry_integral w _ _ _ _)
  · rw [subst_X_odd w r g s hs c]
    exact inWj_sum _ _ fun b _ => inWPow_zero_mul (new_variable_integral w r _) (sigmaMatrix_entry_integral w _ _ _ _)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
