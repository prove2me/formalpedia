-- Prove2me | solution 1 for Formalism.MainNotions.J.tops_exist_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:08:34.443408+00:00
-- url     : https://prove2.me/submissions/5cc23484-be3d-4701-8cb9-21adc29c1c5b

import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_9c.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_Chosen
import Definitions.hex_be.hex_4b.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSa
import Theorems.hex_5c.hex_64.Thm_Formalism_MainNotions_J_delta1_pos
import Theorems.hex_a2.hex_4c.Thm_Formalism_MainNotions_J_delta1_le_one
import Theorems.hex_5b.hex_a6.Thm_Formalism_MainNotions_J_badOrb_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.J
theorem _root_.solution (X : Inst D L) (Cb : ℝ) (h6 : UnusedSlot33.Conclusion6 D L.sc) (h16 : 16 ≤ L.sc.delta1 * D.R.n)
    (h32 : BadProb X Cb) : ∃ T : Finset (HH D), TopsOK X Cb T := by
  have hmem : ∀ p ∈ largeOrderResiduePrimes L, L.sc.x ^ (L.sc.eps / 4) ≤ (addOrderOf (hP D p) : ℝ) := by
    intro p hp
    unfold largeOrderResiduePrimes at hp
    exact (Finset.mem_filter.mp hp).2.2.2
  obtain ⟨T, h1, h2, h3⟩ := h6 L.sc.delta1 (delta1_pos L.sc) (delta1_le_one L.sc) h16
    (Cb * L.sc.x ^ (-2 : ℝ)) (fun h t T => BadOrb X h t T)
    (fun h t T T' hT => badOrb_congr X h t T T' hT) h32 (largeOrderResiduePrimes L) (hP D) (fun p => Real.log p / p) hmem
    (fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p))
  exact ⟨T, h1, h2, h3⟩
end Formalism.MainNotions.J
