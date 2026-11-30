-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.stBeEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:33:35.17202+00:00
-- url     : https://prove2.me/submissions/2c6f19f2-c176-4cf5-b4e4-7691a8de68ac

import Definitions.hex_c7.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StDiagExists
import Definitions.hex_80.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquivB
import Definitions.hex_42.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBeEquiv
import Theorems.hex_bc.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_beFacts_of
import Theorems.hex_5f.hex_7b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_beOp_left
import Theorems.hex_77.hex_0b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BeEquiv_beOp_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1
namespace ReciprocityTheory.ChartRestriction.DS.Mult1
theorem _root_.solution (h : UnitaryGroupStructuralFacts) : StBeEquiv := by
  intro k r Wp _ _ _ D X _ _ u u' hI h0 hh0 m hm
  exact ⟨BeEquiv.beOp_left D X (BeEquiv.beFacts_of h D) u u' hI hh0 hm,
    BeEquiv.beOp_right D X (BeEquiv.beFacts_of h D) u u' hI hh0 hm⟩
end ReciprocityTheory.ChartRestriction.DS.Mult1
