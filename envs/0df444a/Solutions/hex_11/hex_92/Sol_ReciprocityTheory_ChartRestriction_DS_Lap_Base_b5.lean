-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T15:30:39.576182+00:00
-- url     : https://prove2.me/submissions/d3127869-6e7c-4196-8088-6e98c1eab14a

import Definitions.hex_11.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_RaisingLoweringNormIdentities
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds
import Definitions.hex_67.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_B5
import Theorems.hex_ff.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_lieExponentialMajorant_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base
theorem _root_.solution : CayleyMajorantBound := LieExponentialMajorant.lieExponentialMajorant_holds
end ReciprocityTheory.ChartRestriction.DS.Lap.Base
