-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant.sum_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:09:33.744348+00:00
-- url     : https://prove2.me/submissions/b4f1b35c-9d4a-4692-a0fe-76c85bc1302e

import Definitions.hex_24.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_EqZeroOfInPOfNoncompactRankZero
import Definitions.hex_d1.hex_f0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceFoundations_LieExponentialMajorantHolds
import Theorems.hex_e5.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Base_LieExponentialMajorant_phi_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.Base ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
theorem _root_.solution (l : Fin n → ℝ) :
    ∑ i, (Real.exp (2 * l i) + Real.exp (-(2 * l i)) - 2) ≤
      4 * (∑ i, l i ^ 2) * Real.exp (2 * Real.sqrt (∑ i, l i ^ 2)) := by
  have hab : ∀ i, |l i| ≤ Real.sqrt (∑ j, l j ^ 2) := by
    intro i
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (fun j _ => sq_nonneg (l j)) (Finset.mem_univ i))
  calc ∑ i, (Real.exp (2 * l i) + Real.exp (-(2 * l i)) - 2)
      ≤ ∑ i, 4 * l i ^ 2 * Real.exp (2 * Real.sqrt (∑ j, l j ^ 2)) := by
        refine Finset.sum_le_sum fun i _ => (phi_le (l i)).trans ?_
        have := Real.exp_le_exp.mpr (show 2 * |l i| ≤ 2 * Real.sqrt (∑ j, l j ^ 2) by
          linarith [hab i])
        have h0 : 0 ≤ 4 * l i ^ 2 := by positivity
        exact mul_le_mul_of_nonneg_left this h0
    _ = 4 * (∑ i, l i ^ 2) * Real.exp (2 * Real.sqrt (∑ i, l i ^ 2)) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
end ReciprocityTheory.ChartRestriction.DS.Lap.Base.LieExponentialMajorant
