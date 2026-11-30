-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qf_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:55:58.671469+00:00
-- url     : https://prove2.me/submissions/06201c3b-e08b-419c-8548-31e4c50e1e07

import Definitions.hex_1f.hex_82.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FiPmatEqFiOneSmulPmat
import Definitions.hex_24.hex_af.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_SCoefGeTwoOfHc
import Theorems.hex_77.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_wab_lower
import Theorems.hex_9e.hex_ba.Thm_ReciprocityTheory_ChartRestriction_DS_wab_upper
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
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {h0 : ℝ} (hlam : IsHCParam lam)
    (hgap : GapAtLeast ε lam h0) (z : PCoord ε → ℂ) :
    (h0 + 1) * hs (pmat z) / 2 ≤ Qf lam z ∧ Qf lam z ≤ lamAbs lam * hs (pmat z) := by
  rw [hs_pmat]
  constructor
  · rw [show (h0 + 1) * (2 * ∑ ab, ‖z ab‖ ^ 2) / 2 = (h0 + 1) * ∑ ab, ‖z ab‖ ^ 2 by ring,
      Finset.mul_sum, Qf]
    exact Finset.sum_le_sum fun ab _ =>
      mul_le_mul_of_nonneg_right (wab_lower hlam.1 hgap ab) (by positivity)
  · rw [show lamAbs lam * (2 * ∑ ab, ‖z ab‖ ^ 2) = (2 * lamAbs lam) * ∑ ab, ‖z ab‖ ^ 2 by ring,
      Finset.mul_sum, Qf]
    exact Finset.sum_le_sum fun ab _ =>
      mul_le_mul_of_nonneg_right (wab_upper hlam ab) (by positivity)
end ReciprocityTheory.ChartRestriction.DS
