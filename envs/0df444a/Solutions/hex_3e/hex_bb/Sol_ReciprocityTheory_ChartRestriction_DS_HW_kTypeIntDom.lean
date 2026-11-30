-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HW.kTypeIntDom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:03:33.662764+00:00
-- url     : https://prove2.me/submissions/9e52e4cb-9d06-445f-a6ba-184c75067950

import Definitions.hex_29.hex_68.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KTypeIntDomStatement
import Definitions.hex_df.hex_52.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Weight
import Definitions.hex_3e.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_KtintExpApplyOfEig
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PieriRules_InnerLowerSelf
import Theorems.hex_c4.hex_9d.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kTypeIntDom_of
import Theorems.hex_3a.hex_b3.Thm_ReciprocityTheory_ChartRestriction_DS_HW_kType_int


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HW
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
namespace ReciprocityTheory.ChartRestriction.DS.HW
theorem _root_.solution : KTypeIntDomStatement :=
  kTypeIntDom_of fun _ _ _ T => kType_int T
end ReciprocityTheory.ChartRestriction.DS.HW
