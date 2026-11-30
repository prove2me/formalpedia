-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adjA_single_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:28:24.089086+00:00
-- url     : https://prove2.me/submissions/c59dc427-6cdc-4694-9d8c-009523ce9cb3

import Definitions.hex_c6.hex_2e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CoefBTensSubKStable
import Definitions.hex_8f.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_DataGenSubIrred
import Definitions.hex_7f.hex_44.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccDAdjA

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {M : Type*} [AddCommGroup M] [Module ℂ M] {S : Submodule ℂ M} (c : Fin n) {y : M}
    (hy : y ∈ S) : (Pi.single c y : Fin n → M) ∈ tensSub S := by
  classical
  refine Submodule.mem_pi.2 fun x _ => ?_
  rw [Pi.single_apply]
  split_ifs
  · exact hy
  · exact S.zero_mem
end ReciprocityTheory.ChartRestriction.DS
