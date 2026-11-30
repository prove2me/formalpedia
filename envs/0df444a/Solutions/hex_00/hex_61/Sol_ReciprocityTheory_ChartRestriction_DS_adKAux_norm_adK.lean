-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adKAux_norm_adK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:18:32.218+00:00
-- url     : https://prove2.me/submissions/d9629c32-1e7d-450c-b4bf-c214efd15ba7

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Theorems.hex_ba.hex_3e.Thm_ReciprocityTheory_ChartRestriction_DS_hs_adK
import Theorems.hex_50.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_hs_pmat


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
theorem _root_.solution {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) :
    ∑ ab, ‖adK k z ab‖ ^ 2 = ∑ ab, ‖z ab‖ ^ 2 := by
  have h := hs_adK k z
  rw [hs_pmat, hs_pmat] at h
  linarith
end ReciprocityTheory.ChartRestriction.DS
