-- Prove2me | solution 1 for Formalism.MainNotions.family_recursion_of_congruences_and_boxes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:47:09.829584+00:00
-- url     : https://prove2.me/submissions/8e11fff6-c970-4263-a3da-2073a0d7a94c

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Theorems.hex_2f.hex_47.Thm_Formalism_MainNotions_pair_and_box_hypothesis_of_congruence_data_and_boxes
import Theorems.hex_72.hex_25.Thm_Formalism_MainNotions_primesAsPropTwoFive_iff_pair_box_and_chQD

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions
namespace Formalism.MainNotions
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hR : QDRowsF Fm) (hB : BoxesF Fm) (C5 : ℝ) (h0 : 0 < C5)
    (hQ : ChosenQD Fm C5) : ShortIntervalPrimes.FamilyPrimesAsPropTwoFive Fm := by
  obtain ⟨xa, ha⟩ := pair_and_box_hypothesis_of_congruence_data_and_boxes Fm hR hB
  obtain ⟨xb, hb⟩ := hQ
  refine ⟨C5, h0, max (max xa xb) 2, by linarith [le_max_right (max xa xb) 2], fun x hx i => ?_⟩
  have hxa : xa ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have hxb : xb ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  obtain ⟨hp, hP⟩ := ha x hxa i
  exact (primesAsPropTwoFive_iff_pair_box_and_chQD _ _ _ _).2 ⟨hp, hP, hb x hxb i⟩
end Formalism.MainNotions
