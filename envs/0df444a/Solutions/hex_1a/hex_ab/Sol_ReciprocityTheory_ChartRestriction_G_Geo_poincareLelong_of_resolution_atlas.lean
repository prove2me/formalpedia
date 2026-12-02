-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.poincareLelong_of_resolution_atlas
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:17:33.816152+00:00
-- url     : https://prove2.me/submissions/6619dad9-923a-4571-8aa2-83e4302ca030

import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_82.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedE
import Theorems.hex_32.hex_13.Thm_ReciprocityTheory_ChartRestriction_G_Geo_arithmeticPoincareLelong_of
import Theorems.hex_8f.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Geo_goodProjExists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo
namespace ReciprocityTheory.ChartRestriction.G.Geo
theorem _root_.solution (hE : ResExistsStatement) (hB : ResBridgeStatement)
    (hPL : ReciprocityTheory.AnForm.M.PoincareLelongStatement)
    (hInd : ReciprocityTheory.AnForm.M.SNCInducedAtlasStatement) (hPush : ResDivPushStatement) :
    ArithmeticPoincareLelongFormula :=
  arithmeticPoincareLelong_of hE hB goodProjExists hPL hInd hPush
end ReciprocityTheory.ChartRestriction.G.Geo
