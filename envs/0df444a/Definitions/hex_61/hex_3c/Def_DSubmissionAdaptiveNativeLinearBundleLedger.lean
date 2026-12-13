-- Prove2me | Definitions.hex_61.hex_3c.Def_DSubmissionAdaptiveNativeLinearBundleLedger
-- name    : DSubmissionAdaptiveNativeLinearBundleLedger
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:23:55.541314+00:00
-- url     : https://prove2.me/theorems/613c738f-4441-5ef1-a01a-76084a986b73
-- title:
--   D module Submission.AdaptiveNative.LinearBundleLedger
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Mathlib

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Normalize the charged child volume of a bundled middle traversal

Each active bundle visits disjoint child fibers occupying the whole
physical row. The traversal bound counts those occupied child cells.
This lemma converts the cell bound to a weighted recurrence budget.
-/

namespace AdaptiveDFT.LinearBundleLedger

open Finset
open scoped BigOperators

theorem bundled_ratio_le {k f m d u : ℕ} (hf : 0 < f) (hd : 0 < d)
    (hpack : 2 * m * f ≤ k) (hwidth : u ≤ 2 * d * f) :
    Real.sqrt (m : ℝ) * Real.sqrt (((u : ℝ) + 1) / ((k : ℝ) + 1)) ≤
      Real.sqrt (2 * (d : ℝ)) := by
  have hdf : 1 ≤ 2 * d * f := Nat.succ_le_of_lt (by positivity)
  have hwidth' : u + 1 ≤ 4 * d * f := by
    have h : 4 * d * f = 2 * (2 * d * f) := by ring
    omega
  have hprod : m * (u + 1) ≤ (2 * d) * (k + 1) := by
    calc
      _ ≤ m * (4 * d * f) := Nat.mul_le_mul_left _ hwidth'
      _ = 2 * d * (2 * m * f) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (hpack.trans (Nat.le_succ _))
  have hreal : (m : ℝ) * ((u : ℝ) + 1) ≤ (2 * (d : ℝ)) * ((k : ℝ) + 1) := by
    exact_mod_cast hprod
  rw [← Real.sqrt_mul (Nat.cast_nonneg m), ← mul_div_assoc]
  exact Real.sqrt_le_sqrt ((div_le_iff₀ (by positivity)).mpr hreal)

/-- Packing absorbs the growing traversal factor sqrt m. The
resulting multiplier has only square-root dependence on the largest
active axis bundle size per digit. -/
theorem bundled_axis_sum_le {k f m d visits : ℕ} (width : ℕ → ℕ)
    (hf : 0 < f) (hd : 0 < d) (hpack : 2 * m * f ≤ k)
    (hwidth : ∀ i ∈ range visits, width i ≤ 2 * d * f)
    {budget : ℝ} (hb : 0 ≤ budget)
    (hvol : (∑ i ∈ range visits, (2 : ℝ) ^ width i) ≤
      (2 : ℝ)^k * (budget * Real.sqrt (m : ℝ))) :
    (∑ i ∈ range visits, (2 : ℝ)^width i * Real.sqrt ((width i : ℝ) + 1) /
      ((2 : ℝ)^k * Real.sqrt ((k : ℝ) + 1))) ≤ budget * Real.sqrt (2 * (d : ℝ)) := by
  let C := (2 : ℝ) ^ k
  let r (u : ℕ) := Real.sqrt (((u : ℝ) + 1) / ((k : ℝ) + 1))
  have hp : 0 < C := by positivity
  have heq (i : ℕ) : (2 : ℝ)^width i * Real.sqrt ((width i : ℝ) + 1) /
      ((2 : ℝ)^k * Real.sqrt ((k : ℝ) + 1)) = ((2 : ℝ)^width i / C) * r (width i) := by
    unfold C r
    rw [Real.sqrt_div (by positivity)]
    ring
  have hr (i : ℕ) (hi : i ∈ range visits) : r (width i) ≤ r (2 * d * f) := by
    apply Real.sqrt_le_sqrt
    apply div_le_div_of_nonneg_right _ (by positivity)
    have h : (width i : ℝ) ≤ (2 * d * f : ℕ) := by exact_mod_cast hwidth i hi
    gcongr
  have hvol' : (∑ i ∈ range visits, (2 : ℝ)^width i) / C ≤ budget * Real.sqrt (m : ℝ) := by
    rw [div_le_iff₀ hp, mul_comm _ C]
    exact hvol
  simp only [heq]
  calc
    _ ≤ ∑ i ∈ range visits, ((2 : ℝ)^width i / C) * r (2 * d * f) := by
      apply sum_le_sum
      intro i hi
      exact mul_le_mul_of_nonneg_left (hr i hi) (by positivity)
    _ = ((∑ i ∈ range visits, (2 : ℝ)^width i) / C) * r (2 * d * f) := by
      rw [sum_div, sum_mul]
    _ ≤ (budget * Real.sqrt (m : ℝ)) * r (2 * d * f) :=
      mul_le_mul_of_nonneg_right hvol' (Real.sqrt_nonneg _)
    _ = budget * (Real.sqrt (m : ℝ) * r (2 * d * f)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (bundled_ratio_le hf hd hpack le_rfl) hb

end AdaptiveDFT.LinearBundleLedger


