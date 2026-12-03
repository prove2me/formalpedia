-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.fundSet_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:35:18.62188+00:00
-- url     : https://prove2.me/submissions/dcffe2c4-9461-4480-b635-25a229dc07f9

import Definitions.hex_e4.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExtFStatementPfA
import Definitions.hex_8e.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfD
import Definitions.hex_cf.hex_11.Def_Lemmata_GeneralBFactTer_Imports
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Theorems.hex_89.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_fundSet_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution : FundSetStatement (E := E) := FundSetPf.fundSet_main
end ReciprocityTheory.ChartRestriction.G.AR.Up
