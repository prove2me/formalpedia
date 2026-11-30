-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.central_window_mem_long
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T10:16:53.805071+00:00
-- url     : https://prove2.me/submissions/87ec1ac5-27c7-41d7-8556-cf8395adc0e4

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort
import Theorems.hex_e5.hex_a7.Thm_Formalism_MainNotions_WachCoordinates_Ico_mem_windows

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (g G η h : ℕ) (hG : G ≤ g) (hη : η ≤ g) (hgh : g ≤ h) :
    Finset.Ico (-(max G η : ℕ) - (g : ℤ)) (-(max G η : ℕ) - (g : ℤ) + (2 * max G η + g : ℕ)) ∈
      wins g h := by
  have hm : max G η ≤ g := max_le hG hη
  exact Ico_mem_windows _ _ (by omega) (by omega) (by omega) (by push_cast; omega)
end Formalism.MainNotions.WachCoordinates
