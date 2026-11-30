-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adjSign_eq_adjSg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:50:10.699272+00:00
-- url     : https://prove2.me/submissions/be58b34e-b60d-493d-ad0d-bd17e0579701

import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA
import Definitions.hex_e7.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDTensKStable
import Definitions.hex_49.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (a b : Fin n) : adjSign ε a b = adjSg ε a * adjSg ε b := by
  unfold adjSign adjSg
  cases ε a <;> cases ε b <;> norm_num
end ReciprocityTheory.ChartRestriction.DS
