-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.jInv_sub_1728_eq_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-25T06:59:22.866813+00:00
-- url     : https://prove2.me/submissions/e18b931f-c233-45d7-bc08-10d7cf38ed99

import Mathlib
import Definitions.hex_89.hex_83.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedDefs
import Definitions.hex_b4.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_HasCMByStable
import Definitions.hex_b7.hex_32.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedValA
import Theorems.hex_f0.hex_96.Thm_Formalism_L2_Th1_F_discNeZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical
open Formalism.L2.Th1.CM Formalism.L2.Th1.F
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (L : PeriodPair) :
    jInv L - 1728 = 1728 * 27 * L.g₃ ^ 2 / (L.g₂ ^ 3 - 27 * L.g₃ ^ 2) := by
  have hD := discNeZero L
  unfold jInv
  field_simp
  ring
end ReciprocityTheory.ChartRestriction.L1
