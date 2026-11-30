-- Prove2me | solution 1 for Formalism.GM.Top.detBlockLead
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T23:05:52.544745+00:00
-- url     : https://prove2.me/submissions/bec56528-fca7-4971-be65-e6dfd9a34036

import Definitions.hex_c2.hex_03.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_DeterminantBlockLeadingTerm
import Definitions.hex_41.hex_4c.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_TrueRing
import Definitions.hex_19.hex_c9.Def_Formalism_MahlerMeasure_MahlerMeasureProofs_Mahler
import Mathlib
import Definitions.hex_50.hex_d9.Def_Formalism_MahlerMeasure_LegendreDigits
import Theorems.hex_84.hex_e2.Thm_Formalism_GM_determinant_block_leading_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.GM Formalism.GM.Top
open Formalism.GM
namespace Formalism.GM.Top
theorem _root_.solution : DetBlockLead := determinant_block_leading_term
end Formalism.GM.Top
