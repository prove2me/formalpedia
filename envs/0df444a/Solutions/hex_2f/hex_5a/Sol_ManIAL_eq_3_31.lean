-- Prove2me | solution 1 for ManIAL.eq_3_31
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-04T22:22:13.706717+00:00
-- url     : https://prove2.me/submissions/e938dc25-7f5a-442a-a7fc-1ad2915b5b50

import Mathlib
import Definitions.hex_b8.hex_bd.Def_ManIAL_dualStep

open ManIAL

theorem solution {n m : ℕ} (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (β₀ : ℝ) (hβ₀ : 0 < β₀) (x : ℕ → EuclideanSpace ℝ (Fin n))
    (y z : ℕ → EuclideanSpace ℝ (Fin m)) (hz0 : z 0 = 0)
    (hz : ∀ k : ℕ, z (k + 1) =
      z k - dualStep β₀ A (x 0) (y 0) k (x (k + 1)) (y (k + 1)) • (A (x (k + 1)) - y (k + 1))) :
    ∀ k : ℕ, ‖z k‖ ≤ β₀ * Real.pi ^ 2 / 6 * ‖A (x 0) - y 0‖ := by
  intro k
  set a := ‖A (x 0) - y 0‖ with ha
  have hl2p : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hstep : ∀ j : ℕ, ‖dualStep β₀ A (x 0) (y 0) j (x (j + 1)) (y (j + 1)) •
      (A (x (j + 1)) - y (j + 1))‖ ≤ β₀ * a / ((j : ℝ) + 1) ^ 2 := by
    intro j
    set v := A (x (j + 1)) - y (j + 1) with hv
    unfold dualStep
    rw [← ha, ← hv, norm_smul, Real.norm_eq_abs]
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hlogk : Real.log 2 ≤ Real.log ((j : ℝ) + 2) := Real.log_le_log (by norm_num) (by linarith)
    have hlk : 0 < Real.log ((j : ℝ) + 2) := lt_of_lt_of_le hl2p hlogk
    have hmin0 : 0 ≤ min (a * Real.log 2 ^ 2 / (‖v‖ * ((j : ℝ) + 1) ^ 2 * Real.log ((j : ℝ) + 2))) 1 :=
      le_min (div_nonneg (by positivity) (mul_nonneg (by positivity) hlk.le)) zero_le_one
    rw [abs_of_nonneg (mul_nonneg hβ₀.le hmin0)]
    by_cases hv0 : ‖v‖ = 0
    · rw [hv0, mul_zero]; exact div_nonneg (mul_nonneg hβ₀.le (norm_nonneg _)) (by positivity)
    have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hv0)
    calc β₀ * min (a * Real.log 2 ^ 2 / (‖v‖ * ((j : ℝ) + 1) ^ 2 * Real.log ((j : ℝ) + 2))) 1 * ‖v‖
        ≤ β₀ * (a * Real.log 2 ^ 2 / (‖v‖ * ((j : ℝ) + 1) ^ 2 * Real.log ((j : ℝ) + 2))) * ‖v‖ := by
          gcongr; exact min_le_left _ _
      _ = β₀ * a / ((j : ℝ) + 1) ^ 2 * (Real.log 2 ^ 2 / Real.log ((j : ℝ) + 2)) := by
          field_simp
      _ ≤ β₀ * a / ((j : ℝ) + 1) ^ 2 * 1 := by
          gcongr
          rw [div_le_one hlk]; nlinarith
      _ = β₀ * a / ((j : ℝ) + 1) ^ 2 := by ring
  have hsum : ∀ k : ℕ, ‖z k‖ ≤ ∑ j ∈ Finset.range k, β₀ * a / ((j : ℝ) + 1) ^ 2 := by
    intro k
    induction k with
    | zero => simp [hz0]
    | succ k ih =>
      rw [hz k, Finset.sum_range_succ]
      exact (norm_sub_le _ _).trans (add_le_add ih (hstep k))
  have hz2 : ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2 ≤ Real.pi ^ 2 / 6 := by
    have hs := hasSum_zeta_two
    have h := sum_le_hasSum (Finset.range (k + 1)) (fun i _ => by positivity) hs
    rw [Finset.sum_range_succ'] at h
    simpa using h
  calc ‖z k‖ ≤ ∑ j ∈ Finset.range k, β₀ * a / ((j : ℝ) + 1) ^ 2 := hsum k
    _ = β₀ * a * ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1) ^ 2 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring
    _ ≤ β₀ * a * (Real.pi ^ 2 / 6) := mul_le_mul_of_nonneg_left hz2 (by positivity)
    _ = β₀ * Real.pi ^ 2 / 6 * a := by ring
