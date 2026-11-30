-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.min_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:12:26.923471+00:00
-- url     : https://prove2.me/submissions/433a406c-1cdc-4012-9d21-d38509e9937d

import Definitions.hex_a4.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_InitialLevelFormula
import Definitions.hex_8b.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SegStartSpec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (b a c P : ℝ) (hc : 0 ≤ c) (hP : 1 ≤ P) : min (b + c) ((a + c) / P) ≤ min b (a / P) + c := by
  have hP0 : 0 < P := by linarith
  have h1 : c / P ≤ c := div_le_self hc hP
  have h2 : (a + c) / P = a / P + c / P := add_div _ _ _
  rw [← min_add_add_right]
  exact min_le_min le_rfl (by rw [h2]; linarith)
end Formalism.MainNotions.flipOneThree.Pf
