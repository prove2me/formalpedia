-- Prove2me | solution 1 for equalNormalisedDiscountsImplyEqualOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:04:25.660197+00:00
-- url     : https://prove2.me/submissions/07ba25a2-1a01-4e08-9322-4b38ac08d67c

import Mathlib
import Theorems.hex_5b.hex_e3.Thm_removePositiveExponentialDiscountByMonotoneLIntegralV1
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    {E D : Type} [MeasurableSpace E] [MeasurableSpace D]
    (M : Measure E) (N : Measure D)
    (f : E → ENNReal) (g : D → ENNReal)
    (hf : Measurable f) (hg : Measurable g)
    (T : E → ℝ) (S : D → ℝ)
    (hT : Measurable T) (hS : Measurable S)
    (hT₀ : ∀ x, 0 ≤ T x) (hS₀ : ∀ y, 0 ≤ S y)
    (hEq : ∀ q : ℝ, 0 < q →
      ENNReal.ofReal q * (∫⁻ x, ENNReal.ofReal (Real.exp (-q * T x)) * f x ∂M) =
        ENNReal.ofReal q * (∫⁻ y, ENNReal.ofReal (Real.exp (-q * S y)) * g y ∂N)) :
    (∫⁻ x, f x ∂M) = ∫⁻ y, g y ∂N := by
  let q (n : Nat) := (1 / 2 : ℝ)^n
  have hq0 (n : Nat) : 0 < q n := by dsimp [q]; positivity
  have hqM : Antitone q := by
    apply antitone_nat_of_succ_le
    intro n
    dsimp only [q]
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)
  have hqT : Tendsto q atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  rw [← removePositiveExponentialDiscountByMonotoneLIntegralV1 M f hf T hT hT₀ q
    (fun n => (hq0 n).le) hqM hqT,
    ← removePositiveExponentialDiscountByMonotoneLIntegralV1 N g hg S hS hS₀ q
    (fun n => (hq0 n).le) hqM hqT]
  congr 1
  funext n
  have hne : ENNReal.ofReal (q n) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr (hq0 n))
  apply (ENNReal.mul_left_inj hne ENNReal.ofReal_ne_top).mp
  simpa only [mul_comm (ENNReal.ofReal (q n))] using hEq (q n) (hq0 n)
