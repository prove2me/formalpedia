-- Prove2me | solution 1 for Formalism.MainNotions.S.rhoReal_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:04:55.951876+00:00
-- url     : https://prove2.me/submissions/7fd438ed-87a4-4ee8-ac48-1622b156bc39

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Theorems.hex_e5.hex_32.Thm_Formalism_MainNotions_S_rdE_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions MeasureTheory
open scoped InnerProductSpace ComplexOrder nonZeroDivisors NumberField
variable (D : D7)
namespace Formalism.MainNotions.S
theorem _root_.solution (i s : ℕ) : 0 < rhoReal D i s := zpow_pos (rdE_pos D) _
end Formalism.MainNotions.S
