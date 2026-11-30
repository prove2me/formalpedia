-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lf_cp_basis_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:16:17.3148+00:00
-- url     : https://prove2.me/submissions/e64295bd-4c47-43d9-bc4c-f70827c8e155

import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Theorems.hex_36.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_lfa_mul_of_not_disjoint
import Theorems.hex_18.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_lfa_cp_apply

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
theorem _root_.solution {x : Fin n × Fin n} {S : Finset (Fin (n * n))} (hx : finProdFinEquiv x ∈ S) :
    cpFock x.1 x.2 (fockBasis n S) = 0 := by
  rw [lfa_cp_apply]
  exact lfa_mul_of_not_disjoint _ _ (Finset.not_disjoint_iff.mpr ⟨_, Finset.mem_singleton_self _, hx⟩)
end ReciprocityTheory.ChartRestriction.DS
