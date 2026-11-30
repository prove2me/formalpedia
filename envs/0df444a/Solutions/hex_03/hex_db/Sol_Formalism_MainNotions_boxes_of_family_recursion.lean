-- Prove2me | solution 1 for Formalism.MainNotions.boxes_of_family_recursion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:50:34.507127+00:00
-- url     : https://prove2.me/submissions/5f355134-2109-45a2-af8d-56e7f0605e83

import Definitions.hex_58.hex_ea.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainIn
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_b0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TopDensityNGeSixteen
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_d3.hex_d4.Def_Formalism_SharpRestriction_GlobalSchurBounds_MainSup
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
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) (h : ShortIntervalPrimes.FamilyPrimesAsPropTwoFive Fm) :
    (∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x, ShortIntervalPrimes.PropTwoSixBoxHypothesis (Fm.D x i) x eps) ∧
    ∃ x0 : ℝ, ∀ x ≥ x0, ∀ i : Fm.Ix x,
      ∃ Y : ℝ, 1 < Y ∧ Y ≤ x ∧ ShortIntervalPrimes.PairAt Y eps (Fm.D x i).host.q (Fm.D x i).host.d := by
  obtain ⟨C, -, x0, -, h⟩ := h
  exact ⟨⟨x0, fun x hx i => ((primesAsPropTwoFive_iff_pair_box_and_chQD _ _ _ _).1 (h x hx i)).2.1⟩,
    x0, fun x hx i => ((primesAsPropTwoFive_iff_pair_box_and_chQD _ _ _ _).1 (h x hx i)).1⟩
end Formalism.MainNotions
