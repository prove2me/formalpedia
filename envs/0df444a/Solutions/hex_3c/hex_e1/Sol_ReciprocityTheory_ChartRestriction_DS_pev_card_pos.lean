-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.pev_card_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:45:18.179515+00:00
-- url     : https://prove2.me/submissions/e325a4ac-d696-4bd0-b97e-bcd4263e86fa

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_d2.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PSpecB
import Theorems.hex_b7.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_card_pos_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    (univ.filter (fun a => 0 < pev z a)).card ≤ q0 ε := by
  exact le_min (card_pos_le z true) (card_pos_le z false)
end ReciprocityTheory.ChartRestriction.DS
