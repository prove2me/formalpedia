-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.L1.cm2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T14:15:52.922295+00:00
-- url     : https://prove2.me/submissions/85ce9150-2d6f-4f54-a465-98547cbe8fe0

import Definitions.hex_4a.hex_f8.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_RedStatus
import Mathlib
import Definitions.hex_59.hex_e4.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJInt
import Definitions.hex_35.hex_97.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJUnram
import Definitions.hex_1a.hex_b2.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgClose
import Definitions.hex_4e.hex_02.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_TorStatus
import Definitions.hex_1e.hex_01.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_CmAllOf
import Theorems.hex_b3.hex_4f.Thm_ReciprocityTheory_ChartRestriction_L1_goodReduction_of_integral_unramified
import Theorems.hex_05.hex_0c.Thm_ReciprocityTheory_ChartRestriction_L1_jInt
import Theorems.hex_99.hex_de.Thm_ReciprocityTheory_ChartRestriction_L1_jUnram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.Th1.CM
namespace ReciprocityTheory.ChartRestriction.L1
theorem _root_.solution (hH : _root_.Neutral.HilbertClassField.Statement) (hC : ChebOmSt) : CM2 :=
  goodReduction_of_integral_unramified jInt (jUnram hH hC)
end ReciprocityTheory.ChartRestriction.L1
