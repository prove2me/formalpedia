-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.bk_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:39:18.402074+00:00
-- url     : https://prove2.me/submissions/3afac989-8bf4-40cd-a9d3-fa5430be7588

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (n' : ℕ) [NeZero n'] (a : ℤ) (R : ℕ) (h : 0 ≤ a + (n' : ℤ) * R) :
    ∃ t : ℕ, (a + (n' : ℤ) * R).toNat = (a % (n' : ℤ)).toNat + n' * t := by
  have hn : (0 : ℤ) < n' := by exact_mod_cast NeZero.pos n'
  have h1 : (a + (n' : ℤ) * R) % (n' : ℤ) = a % (n' : ℤ) := Int.add_mul_emod_self_left a n' R
  have h2 := Int.emod_def (a + (n' : ℤ) * R) (n' : ℤ)
  have h3 : 0 ≤ (a + (n' : ℤ) * R) / (n' : ℤ) := Int.ediv_nonneg h hn.le
  have h4 : 0 ≤ a % (n' : ℤ) := Int.emod_nonneg _ hn.ne'
  refine ⟨((a + (n' : ℤ) * R) / (n' : ℤ)).toNat, ?_⟩
  zify
  rw [Int.toNat_of_nonneg h, Int.toNat_of_nonneg h4, Int.toNat_of_nonneg h3]
  rw [h1] at h2
  linarith
end Formalism.MainNotions.G.WittFrameLocaliserOrders
