-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.sum_ite_first_columns
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:52:18.218725+00:00
-- url     : https://prove2.me/submissions/6bcb6498-5714-49e5-a43e-641109aba0b9

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_06.hex_7e.Thm_Formalism_MainNotions_G_WittFrameLocaliserOrders_first_columns_eq_image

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
theorem _root_.solution {M : Type} [AddCommMonoid M] {r k : ℕ} (hrk : r ≤ k) (F : Fin k → M) :
    ∑ b' : Fin k, (if r ≤ b'.val then 0 else F b') = ∑ i : Fin r, F (Fin.castLE hrk i) := by
  rw [← Finset.sum_image (f := F) (g := Fin.castLE hrk) (s := univ)
    (fun a _ b _ hab => Fin.castLE_injective hrk hab), ← first_columns_eq_image hrk, Ifirst, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases hb : r ≤ b'.val
  · rw [if_pos hb, if_neg (by omega)]
  · rw [if_neg hb, if_pos (by omega)]
end Formalism.MainNotions.G.WittFrameLocaliserOrders
