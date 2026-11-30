-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_num_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:30:32.234313+00:00
-- url     : https://prove2.me/submissions/bfe24aa1-e7c1-425f-83ac-f19efaa784f5

import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Theorems.hex_97.hex_61.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_not_mem
import Theorems.hex_c7.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_lf_cm_basis_of_mem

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
theorem _root_.solution (x : Fin n × Fin n) (S : Finset (Fin (n * n))) :
    cpFock x.1 x.2 (cmFock x.1 x.2 (fockBasis n S)) =
      if finProdFinEquiv x ∈ S then fockBasis n S else 0 := by
  split_ifs with hx
  · obtain ⟨σ, hσ, h1, h2⟩ := lf_cm_basis_of_mem hx
    rw [h1, map_smul, h2, smul_smul]
    rcases hσ with rfl | rfl <;> norm_num
  · rw [lf_cm_basis_of_not_mem hx, map_zero]
end ReciprocityTheory.ChartRestriction.DS
