-- Prove2me | solution 1 for LiCriterion.XiGrowth.riemannXi_hasFiniteOrder
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:16:26.556524+00:00
-- url     : https://prove2.me/submissions/43fd7c71-5979-4fb3-815f-98178e34af74

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_9a.hex_08.Thm_LiCriterion_XiGrowth_exists_xi_bound

set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution : Hadamard.hasFiniteOrder riemannXi := by
  obtain ⟨K, hK, hbd⟩ := exists_xi_bound
  refine ⟨xi_entire, 2, ?_⟩
  have hev : ∀ᶠ r : ℝ in atTop, 4 * Real.log r + K < r := by
    have hlog : ∀ᶠ r : ℝ in atTop, ‖Real.log r‖ ≤ (1/8) * ‖r ^ (1:ℝ)‖ :=
      (isLittleO_log_rpow_atTop one_pos).def (by norm_num)
    filter_upwards [hlog, eventually_ge_atTop (2*(K+1)), eventually_ge_atTop (1:ℝ)]
      with r h1 h2 hr1
    have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr1
    rw [Real.rpow_one, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hr0] at h1
    have h3 : Real.log r ≤ (1/8) * r := le_trans (le_abs_self _) h1
    linarith
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.1 (hev.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨max R₀ 1, ?_⟩
  intro z hz
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right R₀ 1) hz
  have hzR : R₀ ≤ ‖z‖ := le_trans (le_max_left R₀ 1) hz
  obtain ⟨hlt, -⟩ := hR₀ ‖z‖ hzR
  have hz0 : (0:ℝ) < ‖z‖ := lt_of_lt_of_le zero_lt_one hz1
  refine lt_of_le_of_lt (hbd z hz1) ?_
  apply Real.exp_lt_exp.2
  have hsq : ‖z‖ ^ (2:ℝ) = ‖z‖ * ‖z‖ := by
    rw [show (2:ℝ) = (1:ℝ) + 1 by norm_num, Real.rpow_add hz0, Real.rpow_one]
  rw [hsq]
  exact mul_lt_mul_of_pos_left hlt hz0
end LiCriterion.XiGrowth
