-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.coefWeightedLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T17:03:04.034628+00:00
-- url     : https://prove2.me/submissions/a159306b-2dd8-4830-acfc-2e8f62517a09

import Definitions.hex_6e.hex_e9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefWeightedG
import Definitions.hex_b7.hex_bf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLocGap
import Definitions.hex_c8.hex_27.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CoefLoc
import Theorems.hex_7e.hex_01.Thm_ReciprocityTheory_ChartRestriction_DS_cayley_weight_gap
import Theorems.hex_dc.hex_92.Thm_ReciprocityTheory_ChartRestriction_DS_coefWeightedN


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution : CoefWeightedLoc := by
  intro k r v b hlam hgap H _ _ σ hDS w hw
  obtain ⟨h, hg, hthr⟩ := cayley_weight_gap k r v b hlam hgap
  exact coefWeightedN (Formalism.MainNotions.CayleySignature.eps48 k r) (Formalism.MainNotions.CayleySignature.lam48 k r v b) σ hlam hDS w hw h hg _
    (by positivity) hthr _
end ReciprocityTheory.ChartRestriction.DS
