-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.raw_symbol_integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:17:46.420306+00:00
-- url     : https://prove2.me/submissions/37f8b79c-e874-4595-9b91-fd9db9fcf7b7

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_10.hex_c2.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_integral_constant_mem_order_zero
import Theorems.hex_5e.hex_a8.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_pow
import Theorems.hex_09.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWPow_zero_mul
import Theorems.hex_cd.hex_71.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inWj_prod0
import Theorems.hex_86.hex_99.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_inA_iff_inWj0
import Theorems.hex_91.hex_07.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_true_coordinates_integral
import Theorems.hex_63.hex_65.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_frame_determinant_integral
import Theorems.hex_aa.hex_75.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_local_relation_integral
import Theorems.hex_b5.hex_5e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_top_product_determinant_integral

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
theorem _root_.solution {p n' r k : ℕ} [Fact p.Prime] [NeZero n'] {O : Type} [CommRing O] [IsDomain O]
    [Algebra (WF p n') O] (w : O) (Fr : Frames n' r) (hrk : r ≤ k) (Q : ℕ)
    {g : Matrix (Fin k) (Fin k) (WF p n')} (hg : IsGLW g) (c' mu la : ℕ) (τ : Term n' k O)
    (hτ : τ.Valid p n' w n' r Q g) : InA (τ.raw p n' w Fr hrk g c' mu la) := by
  rw [inA_iff_inWj0 (w := w)]
  unfold Term.raw
  exact inWPow_zero_mul (inWPow_zero_mul (inWPow_zero_mul (inWPow_zero_mul (inWPow_zero_mul (integral_constant_mem_order_zero _)
    (inWj_prod0 _ _ fun l _ => (inA_iff_inWj0 _).1 (hτ.1 l).1))
    (inWPow_zero_pow (local_relation_integral Fr w g) c'))
    (inWj_prod0 _ _ fun j _ => inWPow_zero_pow (frame_determinant_integral Fr w g j) la))
    (top_product_determinant_integral Fr w hrk g mu)) (true_coordinates_integral w hg τ.h)
end Formalism.MainNotions.G.WittFrameLocaliserOrders
