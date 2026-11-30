-- Prove2me | solution 1 for Formalism.MainNotions.Ext.coefWfRing_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T12:48:05.884131+00:00
-- url     : https://prove2.me/submissions/69b5156a-f3ac-44ea-99a5-320d4fafc256

import Definitions.hex_17.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_EndIntWOf
import Definitions.hex_70.hex_be.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfSubst
import Definitions.hex_9a.hex_0c.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WfRing
import Mathlib
import Definitions.hex_ea.hex_94.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EvenPowerSeries_WqEven
import Definitions.hex_85.hex_55.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittLogarithm
import Definitions.hex_62.hex_bd.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_WittFrobeniusEnd
import Definitions.hex_88.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWOfOkp
import Theorems.hex_04.hex_6e.Thm_witt_ring_structure


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext
namespace Formalism.MainNotions.Ext
theorem _root_.solution : CoefWfRing := witt_ring_structure
end Formalism.MainNotions.Ext
