-- Prove2me | Definitions.hex_a9.hex_38.Def_DSubmissionAdaptiveNativeMiddleLayerCost
-- name    : DSubmissionAdaptiveNativeMiddleLayerCost
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T17:00:01.443377+00:00
-- url     : https://prove2.me/theorems/a938dd80-b830-5f7d-ad06-d8cd2b07c365
-- title:
--   D module Submission.AdaptiveNative.MiddleLayerCost
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Active row count for the two middle-layer traversals

The boundary between levels `r - 1` and `r` has `choose (2 * t) r` padded
rows. The descending and ascending traversals cross each boundary once.
The cost here counts rows of the affine pencils. The physical routing cost
of applying a pencil remains a separate bound.
-/

namespace AdaptiveDFT.MiddleLayer

open Finset

def paddedRows (t : ℕ) : ℕ :=
  2 * ∑ r ∈ range t, (2 * t).choose (r + 1)

theorem choose_half (t : ℕ) :
    2 * (∑ r ∈ range t, (2 * t).choose r) + Nat.centralBinom t = 4 ^ t := by
  have reflected :
      (∑ r ∈ Ico (t + 1) (2 * t + 1), (2 * t).choose r) =
        ∑ r ∈ range t, (2 * t).choose r := by
    have mirror : (∑ r ∈ range t, (2 * t).choose (2 * t - r)) =
        ∑ r ∈ range t, (2 * t).choose r := by
      refine sum_congr rfl fun r hr => Nat.choose_symm ?_
      have := mem_range.mp hr
      omega
    calc
      _ = ∑ r ∈ Ico 0 t, (2 * t).choose (2 * t - r) := by
        have h := sum_Ico_reflect (fun r => (2 * t).choose r) 0
          (m := t) (n := 2 * t) (by omega)
        simpa only [show 2 * t + 1 - t = t + 1 by omega, Nat.sub_zero] using h.symm
      _ = _ := by rw [Nat.Ico_zero_eq_range, mirror]
  have full := Nat.sum_range_choose (2 * t)
  rw [← sum_range_add_sum_Ico _ (show t + 1 ≤ 2 * t + 1 by omega),
    sum_range_succ, reflected, ← Nat.centralBinom_eq_two_mul_choose,
    pow_mul] at full
  norm_num at full
  omega

/-- Exact number of padded active rows in both traversals. -/
theorem paddedRows_eq (t : ℕ) : paddedRows t + 2 = 4 ^ t + Nat.centralBinom t := by
  have shifts := sum_range_succ' (fun r => (2 * t).choose r) t
  rw [sum_range_succ, Nat.choose_zero_right, ← Nat.centralBinom_eq_two_mul_choose] at shifts
  unfold paddedRows
  have h := choose_half t
  omega

theorem central_square (t : ℕ) (ht : 1 ≤ t) :
    16 ^ t ≤ 4 * t * (Nat.centralBinom t) ^ 2 := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [Nat.centralBinom, Nat.choose]
  | succ t _ ih =>
    refine Nat.le_of_mul_le_mul_left (c := t + 1) ?_ (by omega)
    calc
      (t + 1) * 16 ^ (t + 1) = ((t + 1) * 16) * 16 ^ t := by
        rw [pow_succ]
        ring
      _ ≤ ((t + 1) * 16) * (4 * t * (Nat.centralBinom t) ^ 2) :=
        Nat.mul_le_mul_left _ ih
      _ = ((t + 1) * 16 * (4 * t)) * (Nat.centralBinom t) ^ 2 := by ring
      _ ≤ (4 * (2 * (2 * t + 1)) ^ 2) * (Nat.centralBinom t) ^ 2 := by
        apply Nat.mul_le_mul_right
        nlinarith
      _ = 4 * (2 * (2 * t + 1) * Nat.centralBinom t) ^ 2 := by ring
      _ = (t + 1) * (4 * (t + 1) * (Nat.centralBinom (t + 1)) ^ 2) := by
        rw [← Nat.succ_mul_centralBinom_succ]
        ring

/-- Square-root row charge with an explicit uniform constant. -/
theorem paddedRows_le (t : ℕ) (ht : 1 ≤ t) :
    (paddedRows t : ℝ) ≤ (2 * Real.sqrt t + 1) * Nat.centralBinom t := by
  have hnat := central_square t ht
  have hs : (16 : ℝ) ^ t ≤ 4 * (t : ℝ) * (Nat.centralBinom t : ℝ) ^ 2 := by
    exact_mod_cast hnat
  have hpow : ((4 : ℝ) ^ t) ^ 2 = 16 ^ t := by
    rw [← pow_mul, mul_comm t 2, pow_mul]
    norm_num
  have hrhs : (2 * Real.sqrt t * (Nat.centralBinom t : ℝ)) ^ 2 =
      4 * (t : ℝ) * (Nat.centralBinom t : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ))]
    ring
  have hle : (4 : ℝ) ^ t ≤ 2 * Real.sqrt t * (Nat.centralBinom t : ℝ) := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), hpow, hrhs]
    exact hs
  have hcount : (paddedRows t : ℝ) + 2 = (4 : ℝ) ^ t + (Nat.centralBinom t : ℝ) := by
    exact_mod_cast paddedRows_eq t
  linarith

end AdaptiveDFT.MiddleLayer


