-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.measInv_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:38:57.012197+00:00
-- url     : https://prove2.me/submissions/dc0cac9e-0c1f-476a-9595-9e679df6f1d6

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_58.hex_9d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPfL
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Theorems.hex_ee.hex_da.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_MI_lintegral_cpt_muX_indep_of_isOrtho


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst MeasureTheory
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace ReciprocityTheory.ChartRestriction.G.AR.Up
theorem _root_.solution : MeasInvStatement (E := E) := by
  intro r X x0 x0' h0 h0' φ hφm hφ
  exact MI.lintegral_cpt_muX_indep_of_isOrtho X h0 h0' hφm hφ
end ReciprocityTheory.ChartRestriction.G.AR.Up
