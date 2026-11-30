-- Prove2me | solution 1 for Auto.aux_uniPairTrig.comp_deriv_bound_three
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:01:21.680905+00:00
-- url     : https://prove2.me/submissions/bc1307cf-4a7a-4be1-a370-9c574b1bd7e8

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Theorems.hex_ee.hex_18.Thm_Auto_aux_uniPairTrig_u_contDiff
public import Theorems.hex_24.hex_cb.Thm_Auto_aux_uniPairTrig_u_iteratedDeriv_norm_le
public import Theorems.hex_94.hex_22.Thm_Auto_aux_uniPairTrig_scale_iteratedDeriv_norm_le
public import Theorems.hex_2b.hex_89.Thm_Auto_aux_uniPairTrig_u_deriv_eq

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution (g H : ℝ → ℝ)
    (hg : ContDiff ℝ 3 g) (hH : ContDiff ℝ 3 H)
    (hg3 : ∀ q : ℕ, q ≤ 3 → ∀ x, ‖iteratedDeriv q g x‖ ≤ 1)
    (hH1 : ∀ x, ‖iteratedDeriv 1 H x‖ ≤ 8)
    (hH2 : ∀ x, ‖iteratedDeriv 2 H x‖ ≤ 128)
    (hH3 : ∀ x, ‖iteratedDeriv 3 H x‖ ≤ 4096) (x : ℝ) :
    ‖iteratedDeriv 3 (g ∘ u H) x‖ ≤ 2064384 / 125 := by
  rw [iteratedDeriv_comp_three (hg.contDiffAt) ((u_contDiff hH).contDiffAt)]
  have hu1 : ‖deriv (u H) x‖ ≤ 64 / 5 := by
    rw [u_deriv_eq (hH.of_le (by norm_num))]
    simpa only [show (8 / 5 : ℝ) * 8 = 64 / 5 by norm_num] using
      scale_iteratedDeriv_norm_le 1 8 hH1 x
  have hu2 : ‖iteratedDeriv 2 (u H) x‖ ≤ 1024 / 5 := by
    simpa only [show (8 / 5 : ℝ) * 128 = 1024 / 5 by norm_num] using
      u_iteratedDeriv_norm_le 2 (by norm_num) 128 hH2 x
  have hu3 : ‖iteratedDeriv 3 (u H) x‖ ≤ 32768 / 5 := by
    simpa only [show (8 / 5 : ℝ) * 4096 = 32768 / 5 by norm_num] using
      u_iteratedDeriv_norm_le 3 (by norm_num) 4096 hH3 x
  calc
    ‖iteratedDeriv 3 g (u H x) * deriv (u H) x ^ 3 +
        3 * iteratedDeriv 2 g (u H x) * iteratedDeriv 2 (u H) x * deriv (u H) x +
        deriv g (u H x) * iteratedDeriv 3 (u H) x‖ ≤
        ‖iteratedDeriv 3 g (u H x)‖ * ‖deriv (u H) x‖ ^ 3 +
          3 * ‖iteratedDeriv 2 g (u H x)‖ * ‖iteratedDeriv 2 (u H) x‖ *
            ‖deriv (u H) x‖ +
          ‖deriv g (u H x)‖ * ‖iteratedDeriv 3 (u H) x‖ := by
      calc
        _ ≤ ‖iteratedDeriv 3 g (u H x) * deriv (u H) x ^ 3 +
              3 * iteratedDeriv 2 g (u H x) * iteratedDeriv 2 (u H) x * deriv (u H) x‖ +
            ‖deriv g (u H x) * iteratedDeriv 3 (u H) x‖ := norm_add_le _ _
        _ ≤ (‖iteratedDeriv 3 g (u H x) * deriv (u H) x ^ 3‖ +
              ‖3 * iteratedDeriv 2 g (u H x) * iteratedDeriv 2 (u H) x *
                deriv (u H) x‖) +
            ‖deriv g (u H x) * iteratedDeriv 3 (u H) x‖ := by
          gcongr
          exact norm_add_le _ _
        _ = _ := by simp only [norm_mul, norm_pow, Real.norm_ofNat]
    _ ≤ 1 * (64 / 5 : ℝ) ^ 3 + 3 * 1 * (1024 / 5 : ℝ) * (64 / 5 : ℝ) +
        1 * (32768 / 5 : ℝ) := by
      apply add_le_add
      · apply add_le_add
        · calc
            ‖iteratedDeriv 3 g (u H x)‖ * ‖deriv (u H) x‖ ^ 3 ≤
                1 * ‖deriv (u H) x‖ ^ 3 :=
              mul_le_mul_of_nonneg_right (hg3 3 (by norm_num) _)
                (pow_nonneg (norm_nonneg _) _)
            _ ≤ 1 * (64 / 5 : ℝ) ^ 3 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu1 3) zero_le_one
        · calc
            3 * ‖iteratedDeriv 2 g (u H x)‖ * ‖iteratedDeriv 2 (u H) x‖ *
                ‖deriv (u H) x‖ =
                3 * (‖iteratedDeriv 2 g (u H x)‖ * ‖iteratedDeriv 2 (u H) x‖) *
                  ‖deriv (u H) x‖ := by ring
            _ ≤ 3 * (1 * ‖iteratedDeriv 2 (u H) x‖) * ‖deriv (u H) x‖ := by
              gcongr
              exact hg3 2 (by norm_num) _
            _ = 3 * (‖iteratedDeriv 2 (u H) x‖ * ‖deriv (u H) x‖) := by ring
            _ ≤ 3 * ((1024 / 5 : ℝ) * (64 / 5 : ℝ)) := by
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul hu2 hu1 (norm_nonneg _) (by norm_num)) (by norm_num)
            _ = 3 * 1 * (1024 / 5 : ℝ) * (64 / 5 : ℝ) := by ring
      · calc
          ‖deriv g (u H x)‖ * ‖iteratedDeriv 3 (u H) x‖ ≤
              1 * ‖iteratedDeriv 3 (u H) x‖ :=
            mul_le_mul_of_nonneg_right
              (by simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
                hg3 1 (by norm_num) _)
              (norm_nonneg _)
          _ ≤ 1 * (32768 / 5 : ℝ) := mul_le_mul_of_nonneg_left hu3 zero_le_one
    _ = 2064384 / 125 := by norm_num
end Auto.aux_uniPairTrig
