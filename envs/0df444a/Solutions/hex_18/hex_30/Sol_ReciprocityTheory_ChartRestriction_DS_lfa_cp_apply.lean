-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.lfa_cp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:02:11.047745+00:00
-- url     : https://prove2.me/submissions/4b643f9e-ae2c-499b-a1f3-0393acc99596

import Definitions.hex_b3.hex_33.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeA
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFockA
import Theorems.hex_ac.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_lf_basis_singleton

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
theorem _root_.solution (x : Fin n × Fin n) (v : Fock n) :
    cpFock x.1 x.2 v = fockBasis n {finProdFinEquiv x} * v := by
  rw [lf_basis_singleton]
  rfl
end ReciprocityTheory.ChartRestriction.DS
