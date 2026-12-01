-- Prove2me | solution 1 for MLLangevin.ConvexA2.cost_geom_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:50:38.610323+00:00
-- url     : https://prove2.me/submissions/e2777cb6-9f8b-48ee-9daa-b5580873d66f

import Mathlib
import Definitions.hex_5e.hex_09.Def_MLLangevin_ConvexA2_Multilevel

open MeasureTheory ProbabilityTheory EthierKurtz
open scoped ENNReal NNReal
open MLLangevin.ConvexA2

theorem solution (R : ℕ) (γ₀ c : ℝ) (hγ₀ : 0 < γ₀) (hc : 0 ≤ c) :
    cost R γ₀ (fun r : ℕ => c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)))
      ≤ (1 / 2 + Real.sqrt 2) / (Real.sqrt 2 - 1) * (c / γ₀) := by
  set q : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ)) with hq
  have hq0 : 0 ≤ q := by positivity
  have hsq : Real.sqrt 2 = (2 : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow 2
  have hqs : q = (Real.sqrt 2)⁻¹ := by
    rw [hq, hsq, Real.rpow_neg (by norm_num)]
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hq1 : q < 1 := by rw [hqs]; exact inv_lt_one_of_one_lt₀ hs1
  have key : ∀ r : ℕ, 1 ≤ r → c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)) / (γ₀ / 2 ^ r)
      + c * (2 : ℝ) ^ (-(3 / 2) * (r : ℝ)) / (γ₀ / 2 ^ (r - 1)) = (3 / 2) * (c / γ₀) * q ^ r := by
    intro r hr
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have h2 : (2 : ℝ) ^ (-(3 / 2) * ((k + 1 : ℕ) : ℝ)) * 2 ^ (k + 1) = q ^ (k + 1) := by
      rw [hq, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num),
        ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    generalize (2 : ℝ) ^ (-(3 / 2) * ((k + 1 : ℕ) : ℝ)) = A at h2 ⊢
    rw [div_div_eq_mul_div, div_div_eq_mul_div, ← h2, pow_succ]
    ring
  unfold cost
  simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one]
  rw [Finset.sum_congr rfl (fun r hr => key r (Finset.mem_Icc.mp hr).1), ← Finset.mul_sum]
  have hgeom : ∑ r ∈ Finset.Icc 1 R, q ^ r ≤ q / (1 - q) := by
    have : Finset.Icc 1 R = Finset.Ico 1 (R + 1) := rfl
    rw [this]
    simpa using geom_sum_Ico_le_of_lt_one (m := 1) (n := R + 1) hq0 hq1
  have hcg : 0 ≤ c / γ₀ := div_nonneg hc hγ₀.le
  have hval : 1 + 3 / 2 * (q / (1 - q)) = (1 / 2 + Real.sqrt 2) / (Real.sqrt 2 - 1) := by
    rw [hqs]
    have : Real.sqrt 2 - 1 ≠ 0 := by linarith
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    ring
  calc c / γ₀ + 3 / 2 * (c / γ₀) * ∑ r ∈ Finset.Icc 1 R, q ^ r
      ≤ c / γ₀ + 3 / 2 * (c / γ₀) * (q / (1 - q)) := by gcongr
    _ = (1 + 3 / 2 * (q / (1 - q))) * (c / γ₀) := by ring
    _ = _ := by rw [hval]

