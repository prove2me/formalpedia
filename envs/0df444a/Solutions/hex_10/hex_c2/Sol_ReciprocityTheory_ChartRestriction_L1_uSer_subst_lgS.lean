-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.uSer_subst_lgS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-24T22:07:25.693306+00:00
-- url     : https://prove2.me/submissions/caf6bf0b-62d7-44cd-a3b3-a1a2af3a59c8

import Mathlib
import Definitions.hex_eb.hex_0c.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgDefs
import Definitions.hex_83.hex_08.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CoeffOneSubstOfConstantCoeffEqZero
import Theorems.hex_29.hex_fa.Thm_ReciprocityTheory_ChartRestriction_L1_exists_rightInverse_weierstrassExp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open PowerSeries Formalism.G Formalism.LT Formalism.L2.Th1.CM
variable {K : Type} [Field K] (g2 g3 : K)
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution : (uSer g2 g3).subst (lgS g2 g3) = X := by
  unfold lgS
  rw [dif_pos (exists_rightInverse_weierstrassExp g2 g3)]
  exact (exists_rightInverse_weierstrassExp g2 g3).choose_spec.2
end ReciprocityTheory.ChartRestriction.L1
