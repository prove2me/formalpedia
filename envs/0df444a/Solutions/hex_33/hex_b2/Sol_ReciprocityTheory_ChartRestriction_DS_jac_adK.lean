-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.jac_adK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:07:44.024684+00:00
-- url     : https://prove2.me/submissions/678a2453-34b3-4018-9885-ea40df13d86e

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Theorems.hex_66.hex_9a.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_pev_adK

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
theorem _root_.solution {ε : Fin n → Bool} (k : KG ε) (z : PCoord ε → ℂ) : Jac (adK k z) = Jac z := by
  unfold Jac
  rw [adKAux_pev_adK]
end ReciprocityTheory.ChartRestriction.DS
