-- Prove2me | solution 1 for Kyprianou.Ch06.discountedDefectiveRenewalRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T12:56:04.627409+00:00
-- url     : https://prove2.me/submissions/0fe75360-a619-4d6b-80e9-e905135ccd99

import Theorems.hex_31.hex_ac.Thm_Kyprianou_Ch06_defectiveRenewalSeriesRatio
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Ring
open scoped BigOperators
set_option autoImplicit false

/-- Geometrically discounted bounded renewal coefficients sum to the
resolvent of the first-renewal coefficient series. -/
theorem solution (a b : Nat → Complex) (r : Real)
    (hr : 0 ≤ r) (hr1 : r < 1)
    (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ n, ‖b n‖ ≤ 1)
    (hb0 : b 0 = 1)
    (hrec : ∀ n : Nat, b (n+1) = ∑ j ∈ Finset.range (n+1), a j*b (n-j)) :
    (1 - ∑' n, (r : Complex)^(n+1)*a n) ≠ 0 ∧
      (∑' n, (r : Complex)^n*b n) = 1 / (1 - ∑' n, (r : Complex)^(n+1)*a n) := by
  let A (n : Nat) := (r : Complex)^(n+1)*a n
  let B (n : Nat) := (r : Complex)^n*b n
  have hA : Summable (fun n => ‖A n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one hr hr1)
    intro n
    dsimp [A]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,pow_succ]
    calc r^n*r*‖a n‖ ≤ r^n*r*1 := mul_le_mul_of_nonneg_left (ha n) (by positivity)
         _ ≤ r^n := by rw [mul_one]; exact mul_le_of_le_one_right (by positivity) hr1.le
  have hB : Summable (fun n => ‖B n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one hr hr1)
    intro n
    dsimp [B]
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr]
    exact mul_le_of_le_one_right (by positivity) (hb n)
  have hB0 : B 0 = 1 := by simp [B,hb0]
  have hR (n : Nat) : B (n+1) = ∑ j ∈ Finset.range (n+1), A j*B (n-j) := by
    dsimp [A,B]
    rw [hrec n,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have he : j+1+(n-j)=n+1 := by have := Finset.mem_range.mp hj; omega
    rw [← he,pow_add]
    ring
  exact Kyprianou.Ch06.defectiveRenewalSeriesRatio A B hB0 hR hA hB
