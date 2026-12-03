-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.exists_auxiliary_xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:06:31.256624+00:00
-- url     : https://prove2.me/submissions/b388c1f2-b10c-4936-ba72-6e8e7e8f1d42

import Definitions.hex_08.hex_00.Def_Formalism_HermitianCurvature_StatementB
import Definitions.hex_5e.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_XiExistsOfIn
import Definitions.hex_9e.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsAuxiliaryXi
import Theorems.hex_57.hex_67.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_xiExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.B.XiExists := ReciprocityTheory.ChartRestriction.DS.Xi.xiExists
end Formalism.FourierDecayAlt.P
