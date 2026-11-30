-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.sum_pev_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:56:03.19161+00:00
-- url     : https://prove2.me/submissions/f312100c-124a-4933-b0fb-2bf56f0dad42

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Theorems.hex_ea.hex_2d.Thm_ReciprocityTheory_ChartRestriction_DS_trace_mul_self_eq_sum_eigenvalues_sq
import Theorems.hex_23.hex_74.Thm_ReciprocityTheory_ChartRestriction_DS_trace_mul_self_eq_hs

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
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) : ∑ a, pev z a ^ 2 = hs (pmat z) := by
  have h1 := trace_mul_self_eq_sum_eigenvalues_sq (pmat_isHermitian z)
  rw [trace_mul_self_eq_hs (pmat_isHermitian z)] at h1
  unfold pev
  exact_mod_cast h1.symm
end ReciprocityTheory.ChartRestriction.DS
