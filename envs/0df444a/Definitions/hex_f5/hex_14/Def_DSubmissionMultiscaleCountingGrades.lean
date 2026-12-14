-- Prove2me | Definitions.hex_f5.hex_14.Def_DSubmissionMultiscaleCountingGrades
-- name    : DSubmissionMultiscaleCountingGrades
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:59:38.956913+00:00
-- url     : https://prove2.me/theorems/f5144376-311c-50ca-9d5d-b2651b24b173
-- title:
--   D module Submission.Multiscale.CountingGrades
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib

set_option autoImplicit false

/-! # Grade-row counting for the multiscale weight bound

* `sixteen_pow_le`: `16^t ≤ 4t · C(2t,t)²`, hence `4^t ≤ 2√t · C(2t,t)` (`four_pow_le_real`).
  A grade traversal visits every grade, so its row volume is `Σ_g C(2t,g) ≤ 4^t`, which
  is `O(√t)` rows of the central grade. The `√(u/k)` of the child widths cancels this factor.
* `sum_choose_le`: an injective family of grades has row sum at most `2^n`. -/

namespace Multiscale.CountingGrades
open Finset

theorem sixteen_pow_le : ∀ n : ℕ, 1 ≤ n → 16 ^ n ≤ 4 * n * (Nat.centralBinom n) ^ 2 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have e := Nat.succ_mul_centralBinom_succ n
    have key : (n + 1) * 16 ^ (n + 1) ≤ (n + 1) * (4 * (n + 1) * Nat.centralBinom (n + 1) ^ 2) := by
      have h1 : (n + 1) * (4 * (n + 1) * Nat.centralBinom (n + 1) ^ 2) =
          4 * ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
      rw [h1, e]
      have h2 : (n + 1) * 16 ^ (n + 1) = 16 * (n + 1) * 16 ^ n := by ring
      rw [h2]
      have h3 : 16 * (n + 1) * 16 ^ n ≤ 16 * (n + 1) * (4 * n * Nat.centralBinom n ^ 2) :=
        Nat.mul_le_mul_left _ ih
      refine h3.trans ?_
      have h4 : 4 * n * (n + 1) ≤ (2 * n + 1) ^ 2 := by nlinarith
      have h5 : 16 * (n + 1) * (4 * n * Nat.centralBinom n ^ 2) =
          16 * (4 * n * (n + 1)) * Nat.centralBinom n ^ 2 := by ring
      have h6 : 4 * (2 * (2 * n + 1) * Nat.centralBinom n) ^ 2 =
          16 * (2 * n + 1) ^ 2 * Nat.centralBinom n ^ 2 := by ring
      rw [h5, h6]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
    exact Nat.le_of_mul_le_mul_left key (Nat.succ_pos n)

/-- `4^t ≤ 2 √t · C(2t, t)` for `t ≥ 1`. -/
theorem four_pow_le_real (t : ℕ) (ht : 1 ≤ t) :
    (4 : ℝ) ^ t ≤ 2 * Real.sqrt t * ((2 * t).choose t : ℕ) := by
  have h := sixteen_pow_le t ht
  rw [Nat.centralBinom_eq_two_mul_choose] at h
  have hR : ((16 : ℝ) ^ t) ≤ 4 * t * (((2 * t).choose t : ℕ) : ℝ) ^ 2 := by exact_mod_cast h
  have hsq : ((4 : ℝ) ^ t) ^ 2 ≤ (2 * Real.sqrt t * ((2 * t).choose t : ℕ)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), ← pow_mul, mul_comm t 2, pow_mul]
    norm_num
    linarith
  have h0 : (0 : ℝ) ≤ 2 * Real.sqrt t * ((2 * t).choose t : ℕ) := by positivity
  have := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq h0] at this

/-- An injective family of grades has row sum at most `2^n`. -/
theorem sum_choose_le (n t : ℕ) (g : ℕ → ℕ) (hg : ∀ i < t, g i ≤ n)
    (hinj : ∀ i < t, ∀ j < t, g i = g j → i = j) :
    ∑ i ∈ range t, n.choose (g i) ≤ 2 ^ n := by
  rw [← Nat.sum_range_choose n, ← Finset.sum_image (f := fun j => n.choose j)
    (fun i hi j hj h => hinj i (mem_range.mp hi) j (mem_range.mp hj) h)]
  apply sum_le_sum_of_subset
  intro x hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  exact mem_range.mpr (Nat.lt_succ_of_le (hg i (mem_range.mp hi)))

/-- Source rows of one traversal: grades `t-i` and `i` for `i < t`. -/
theorem src_rows_le (t : ℕ) :
    ∑ i ∈ range t, ((2 * t).choose (t - i) + (2 * t).choose i) ≤ 2 * 4 ^ t := by
  rw [sum_add_distrib]
  have h1 := sum_choose_le (2 * t) t (fun i => t - i) (fun i _ => by omega)
    (fun i hi j hj h => by omega)
  have h2 := sum_choose_le (2 * t) t (fun i => i) (fun i hi => by omega)
    (fun i _ j _ h => h)
  have h4 : (2 : ℕ) ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
  omega

/-- Destination rows of one traversal: grades `t-i-1` and `i+1` for `i < t`. -/
theorem dst_rows_le (t : ℕ) :
    ∑ i ∈ range t, ((2 * t).choose (t - i - 1) + (2 * t).choose (i + 1)) ≤ 2 * 4 ^ t := by
  rw [sum_add_distrib]
  have h1 := sum_choose_le (2 * t) t (fun i => t - i - 1) (fun i _ => by omega)
    (fun i hi j hj h => by omega)
  have h2 := sum_choose_le (2 * t) t (fun i => i + 1) (fun i hi => by omega)
    (fun i _ j _ h => by omega)
  have h4 : (2 : ℕ) ^ (2 * t) = 4 ^ t := by rw [pow_mul]; norm_num
  omega

end Multiscale.CountingGrades


