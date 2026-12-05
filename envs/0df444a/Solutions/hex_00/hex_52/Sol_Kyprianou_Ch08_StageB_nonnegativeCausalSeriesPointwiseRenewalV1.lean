-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.nonnegativeCausalSeriesPointwiseRenewalV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:37:03.66012+00:00
-- url     : https://prove2.me/submissions/d0035c0d-e60f-41bc-ae99-0f4bb4dd1aa5

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

open MeasureTheory Filter Set
set_option autoImplicit false
set_option maxHeartbeats 350000

theorem solution (κ : ℝ → ℝ) (F : ℕ → ℝ → ℝ)
    (hκ : ∀ x, 0 ≤ κ x) (hF : ∀ n x, 0 ≤ F n x)
    (hF0 : F 0 = κ)
    (hFrec : ∀ n : ℕ, ∀ x : ℝ, F (n+1) x = ∫ y, κ y * F n (x-y))
    (hI : ∀ (n : ℕ) (x : ℝ), Integrable (fun y => κ y * F n (x-y)) volume)
    (hSum : ∀ x : ℝ, Summable (fun n => F n x)) :
    let R := fun x : ℝ => ∑' n : ℕ, F n x
    ∀ x : ℝ, R x = κ x + ∫ y, κ y * R (x-y) := by
  intro R x
  let A := fun n y => κ y * F n (x-y)
  have hAi : ∀ n, Integrable (A n) volume := fun n => hI n x
  have hEq (n : ℕ) : (∫ y, A n y) = F (n+1) x := (hFrec n x).symm
  have hsA : Summable (fun n => ∫ y, ‖A n y‖) := by
    have hn (n : ℕ) : (∫ y, ‖A n y‖) = F (n+1) x := by
      simp_rw [show ∀ y, ‖A n y‖ = A n y from fun y =>
        Real.norm_of_nonneg (mul_nonneg (hκ y) (hF n (x-y)))]
      exact hEq n
    simp_rw [hn]
    exact (summable_nat_add_iff 1).2 (hSum x)
  have hTail := integral_tsum_of_summable_integral_norm hAi hsA
  simp_rw [hEq] at hTail
  have hAB (y : ℝ) : (∑' n, A n y) = κ y * R (x-y) := by
    simp only [A, R, tsum_mul_left]
  simp_rw [hAB] at hTail
  calc
    R x = F 0 x + ∑' n, F (n+1) x := by
      change (∑' n : ℕ, F n x) = _
      exact tsum_eq_zero_add' ((summable_nat_add_iff 1).2 (hSum x))
    _ = _ := by rw [hF0, hTail]
