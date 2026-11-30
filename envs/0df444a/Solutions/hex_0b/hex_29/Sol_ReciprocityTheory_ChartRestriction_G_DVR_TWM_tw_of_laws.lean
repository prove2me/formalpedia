-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.TWM.tw_of_laws
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:15:49.20081+00:00
-- url     : https://prove2.me/submissions/ea5a5499-ceba-4455-90fb-208a0ad760c3

import Definitions.hex_1a.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWMain
import Definitions.hex_2c.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGt
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_15.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TWFinal
import Theorems.hex_34.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_vRatioGt
import Theorems.hex_85.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_DVR_TWM_tw_of
import Theorems.hex_ea.hex_c7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_twistBCSpan_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.DVR.TWM
open ReciprocityTheory.ChartRestriction.G.Out
namespace ReciprocityTheory.ChartRestriction.G.DVR.TWM
theorem _root_.solution (hL : Laws) (hT : TwistBaseChangeStatement) : TWStatement :=
  tw_of hL.globalFns (twistBCSpan_of hT) vRatioGt
end ReciprocityTheory.ChartRestriction.G.DVR.TWM
