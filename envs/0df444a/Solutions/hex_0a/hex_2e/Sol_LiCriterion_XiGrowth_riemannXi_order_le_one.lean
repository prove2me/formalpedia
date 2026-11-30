-- Prove2me | solution 1 for LiCriterion.XiGrowth.riemannXi_order_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:16:27.333504+00:00
-- url     : https://prove2.me/submissions/0d4d354b-6524-46dc-9d37-d55ec94cb45d

import Definitions.hex_57.hex_a2.Def_Lc_LiCriterion_Basic
import Definitions.hex_8c.hex_3b.Def_Hadamard_OrderOne_OrderFromMaxModulus
import Definitions.hex_04.hex_a6.Def_Lc_LiCriterion_XiGrowth
import Theorems.hex_9a.hex_08.Thm_LiCriterion_XiGrowth_exists_xi_bound
import Theorems.hex_ea.hex_c3.Thm_Hadamard_maxModulus_le_of_forall_norm_le
import Theorems.hex_c8.hex_9e.Thm_Hadamard_order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add


set_option autoImplicit false
open LiCriterion LiCriterion.XiGrowth
open Complex Real Set Filter MeasureTheory HurwitzZeta
open scoped Topology
namespace LiCriterion.XiGrowth
theorem _root_.solution : Hadamard.order riemannXi ≤ 1 := by
  obtain ⟨K, hK, hbd⟩ := exists_xi_bound
  refine Hadamard.order_le_one_of_forall_pos_eventually_maxModulus_le_exp_rpow_one_add
    riemannXi xi_entire ?_
  intro ε hε
  have hlog : ∀ᶠ r : ℝ in atTop, ‖Real.log r‖ ≤ (1/8) * ‖r ^ ε‖ :=
    (isLittleO_log_rpow_atTop hε).def (by norm_num)
  have hKe : ∀ᶠ r : ℝ in atTop, 2 * K ≤ r ^ ε :=
    (tendsto_rpow_atTop hε).eventually_ge_atTop (2 * K)
  filter_upwards [hlog, hKe, eventually_ge_atTop (1:ℝ)] with r h1 h2 hr1
  have hr0 : (0:ℝ) < r := lt_of_lt_of_le zero_lt_one hr1
  have hrpow : (0:ℝ) < r ^ ε := Real.rpow_pos_of_pos hr0 ε
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hrpow] at h1
  have h3 : Real.log r ≤ (1/8) * r ^ ε := le_trans (le_abs_self _) h1
  refine Hadamard.maxModulus_le_of_forall_norm_le _ xi_entire.continuous hr0.le ?_
  intro z hzr
  have hz1 : 1 ≤ ‖z‖ := by rw [hzr]; exact hr1
  have hb := hbd z hz1
  rw [hzr] at hb
  refine le_trans hb (Real.exp_le_exp.2 ?_)
  have hstep : 4 * Real.log r + K ≤ r ^ ε := by linarith
  have hmul : r * (4 * Real.log r + K) ≤ r * r ^ ε :=
    mul_le_mul_of_nonneg_left hstep hr0.le
  have hcomb : r * r ^ ε = r ^ (1 + ε) := by
    rw [Real.rpow_add hr0, Real.rpow_one]
  linarith [hmul, hcomb.le, hcomb.ge]
end LiCriterion.XiGrowth
