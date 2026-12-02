-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.resDivPush_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T17:10:53.749735+00:00
-- url     : https://prove2.me/submissions/0f9121a7-0c00-44f1-abc2-43e37a57d3f2

import Definitions.hex_ed.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushB
import Definitions.hex_45.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPushC
import Definitions.hex_e8.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivPush
import Theorems.hex_7f.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divPushCommonProj
import Theorems.hex_c3.hex_61.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divPushFibre_of
import Theorems.hex_18.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_Geo_resDivPush_of_fibre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement)
    (hI : PtsIntegrableStatement) (h1 : DivPushResSideStatement)
    (h2 : DivPushPointStatement) : ResDivPushStatement :=
  resDivPush_of_fibre hE hB hI divPushCommonProj (divPushFibre_of h1 h2)
end ReciprocityTheory.ChartRestriction.G.Geo
