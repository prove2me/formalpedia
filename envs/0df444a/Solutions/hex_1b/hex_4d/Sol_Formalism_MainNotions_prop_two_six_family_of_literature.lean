-- Prove2me | solution 1 for Formalism.MainNotions.prop_two_six_family_of_literature
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:47:23.263819+00:00
-- url     : https://prove2.me/submissions/af20c985-0c13-4d4e-b537-8975d43f2043

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
import Theorems.hex_72.hex_25.Thm_Formalism_MainNotions_primesAsPropTwoFive_iff_pair_box_and_chQD
import Theorems.hex_05.hex_4e.Thm_Formalism_MainNotions_prop_two_six_congruence_family_of_literature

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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (hL : LitThin) : ShortIntervalPrimes.Conclusion6Family Fm := by
  obtain ⟨c, hc, x0, hx0, h⟩ := prop_two_six_congruence_family_of_literature Fm hL
  refine ⟨c, hc, x0, hx0, fun x hx i => ?_⟩
  have hn := h x hx i
  unfold ShortIntervalPrimes.PropTwoSixThinScales at hn
  unfold ShortIntervalPrimes.Conclusion6
  rintro ⟨C5, h5⟩
  exact hn ((primesAsPropTwoFive_iff_pair_box_and_chQD _ _ _ _).1 h5).2.1
end Formalism.MainNotions
