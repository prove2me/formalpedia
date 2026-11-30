-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.walkStep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:09:29.693609+00:00
-- url     : https://prove2.me/submissions/256d4cad-c1fa-4ccb-b2b6-b0e6455bd48d

import Definitions.hex_52.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_GlueSt
import Definitions.hex_f1.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_Walk
import Definitions.hex_10.hex_0e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_GapBigLap
import Definitions.hex_6b.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_InterlacingWalks_ParEpsQOf
import Theorems.hex_50.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_parEps_qOf
import Theorems.hex_49.hex_c3.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_parEps_pOf
import Theorems.hex_b8.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_walk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution : WalkStepStatement := by
  intro hIS hStep k r u v b h t hk hHC hI hH hL hG hB
  exact walk k r u v b h t (fun lam => BesselNZ (parEps k r) lam u) hk hHC hI hH hL
    (hStep hIS k r (parEps k r) u h hG (parEps_pOf k r hk) (parEps_qOf k r hk)) hB
end ReciprocityTheory.ChartRestriction.DS.Lap
