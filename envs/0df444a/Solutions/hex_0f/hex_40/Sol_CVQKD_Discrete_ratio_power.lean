-- Prove2me | solution 1 for CVQKD.Discrete.ratio_power
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:13:11.700654+00:00
-- url     : https://prove2.me/submissions/605576a3-4d31-4cf7-9f07-7e72553a25f5

import Definitions.hex_91.hex_7b.Def_CVQKD_Discrete_Protocol_JointFilter

noncomputable section

/-! Regularised joint filter. A variational order proof in arbitrary
Hilbert spaces, without diagonalising either marginal. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000
open scoped InnerProductSpace ComplexOrder ComplexConjugate
open ContinuousLinearMap InnerProductSpace
open CVQKD
open CVQKD.Discrete
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
variable [CompleteSpace H] [CompleteSpace G]
open scoped NNReal
open MeasureTheory Filter
open scoped Topology
open CVQKD.Heterodyne
open scoped ENNReal

theorem solution {s t x : ℝ} (hs : 0 < s) (ht : 0 ≤ t) (hx : 0 ≤ x) (hx' : x ≤ 2) :
    (t / (s+t))^2 ≤ (t/s)^x := by
  rcases le_total (t/s) 1 with h|h
  · have hm := Real.rpow_le_rpow_of_exponent_ge' (div_nonneg ht hs.le) h hx hx'
    rw [Real.rpow_two] at hm
    exact (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left ht hs (le_add_of_nonneg_right ht)) 2).trans hm
  · exact (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr (by linarith))).trans
      (Real.one_le_rpow h hx)
