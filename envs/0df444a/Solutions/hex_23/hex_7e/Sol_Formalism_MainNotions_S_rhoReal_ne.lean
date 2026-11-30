-- Prove2me | solution 1 for Formalism.MainNotions.S.rhoReal_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:04:52.636333+00:00
-- url     : https://prove2.me/submissions/6d0ab679-0321-40e6-b3f2-9a16c77d5765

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
theorem _root_.solution (i s : ℕ) : rhoReal D i s ≠ 0 := zpow_ne_zero _ (rdE_pos D).ne'
end Formalism.MainNotions.S
