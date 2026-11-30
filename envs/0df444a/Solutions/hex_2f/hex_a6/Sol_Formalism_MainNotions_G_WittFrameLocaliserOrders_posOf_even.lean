-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.posOf_even
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T08:37:46.899232+00:00
-- url     : https://prove2.me/submissions/b2bf3f30-6972-46b4-9382-885f814b788b

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_c7.hex_f0.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_posOf_val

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
variable {p : ℕ} [Fact p.Prime] {O : Type*} [CommRing O] [IsDomain O]
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution {n' : ℕ} [NeZero n'] (hn : Even n') (a : ℤ) : Even (posOf n' a).val ↔ Even a := by
  have h := posOf_val n' a
  have h2 : Even ((posOf n' a).val : ℤ) ↔ Even a := by
    rw [h]
    obtain ⟨m, hm⟩ := hn
    have : (n' : ℤ) = 2 * m := by push_cast [hm]; ring
    rw [Int.even_iff, Int.even_iff, this, Int.emod_emod_of_dvd _ (Dvd.intro _ rfl)]
  rw [← h2]
  exact (Int.even_coe_nat _).symm
end Formalism.MainNotions.G.WittFrameLocaliserOrders
