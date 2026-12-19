-- Prove2me | solution 2 for Formalism.CohomologicalDescent.Down.hG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:07:07.206488+00:00
-- url     : https://prove2.me/submissions/8eae0032-8bcb-4681-bec0-f91c7673e4f0

import Definitions.hex_82.hex_78.Def_Formalism_PieriBlockIdeals_StatementDown
import Definitions.hex_42.hex_86.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_WeightBounds
import Definitions.hex_32.hex_9e.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_ColumnsPieriSkeleton
import Definitions.hex_ea.hex_40.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_RealOfSkeleton
import Definitions.hex_1b.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_IrreducibleGeneration
import Definitions.hex_0a.hex_77.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_CorollaryOfParamsLinkage
import Theorems.hex_1b.hex_e0.Thm_Formalism_CohomologicalDescent_ColumnMinorsFromPieri_columns_real_of_pieri_real
import Theorems.hex_47.hex_e1.Thm_Formalism_CohomologicalDescent_LPR_pieri_real_form
import Theorems.hex_ba.hex_48.Thm_Formalism_CohomologicalDescent_LR_real_of_pieri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.Down
namespace Formalism.CohomologicalDescent.Down
theorem _root_.solution : LD.LemmaDGraded :=
  LR.real_of_pieri LPR.pieri_real_form (ColumnMinorsFromPieri.columns_real_of_pieri_real LPR.pieri_real_form)
end Formalism.CohomologicalDescent.Down
