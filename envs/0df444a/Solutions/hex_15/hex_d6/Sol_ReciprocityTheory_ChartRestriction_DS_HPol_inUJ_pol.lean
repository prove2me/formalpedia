-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.HPol.inUJ_pol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:08:42.199291+00:00
-- url     : https://prove2.me/submissions/fcfa486a-b052-4c23-9915-d876dc0a603b

import Definitions.hex_5b.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarPolA
import Definitions.hex_2c.hex_94.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_HaarPolB
import Theorems.hex_3d.hex_12.Thm_ReciprocityTheory_ChartRestriction_DS_HPol_gMat_fst
import Theorems.hex_78.hex_72.Thm_ReciprocityTheory_ChartRestriction_DS_HPol_gMat_snd
import Theorems.hex_b6.hex_f7.Thm_ReciprocityTheory_ChartRestriction_DS_HPol_inUJ_mul
import Theorems.hex_b3.hex_7e.Thm_ReciprocityTheory_ChartRestriction_DS_HPol_exp_inUJ
import Theorems.hex_17.hex_ec.Thm_ReciprocityTheory_ChartRestriction_DS_HPol_inG_gMat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology MeasureTheory Metric
open scoped NNReal ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.HPol
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.HPol
theorem _root_.solution {ε : Fin n → Bool} (s : GCo ε) :
    inUJ ε (NormedSpace.exp (kMat s.1) * NormedSpace.exp (pmat s.2)) := by
  rw [← gMat_fst, ← gMat_snd]
  exact inUJ_mul (exp_inUJ (inG_gMat _)) (exp_inUJ (inG_gMat _))
end ReciprocityTheory.ChartRestriction.DS.HPol
