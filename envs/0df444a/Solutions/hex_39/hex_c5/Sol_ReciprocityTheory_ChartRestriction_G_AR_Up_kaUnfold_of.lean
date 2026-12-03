-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.kaUnfold_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:05:43.505146+00:00
-- url     : https://prove2.me/submissions/6bdd2fdb-57fb-4197-942f-05d99588c940

import Definitions.hex_e6.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPfC
import Definitions.hex_d8.hex_a3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_KaUnfoldPf
import Theorems.hex_fa.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_kaUnfold_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [NumberField.IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution (hMI : MeasInvStatement (E := E)) (hSB : SumBoundStatement) :
    KaUnfoldStatement (E := E) := KU.kaUnfold_of hMI hSB
end ReciprocityTheory.ChartRestriction.G.AR.Up
