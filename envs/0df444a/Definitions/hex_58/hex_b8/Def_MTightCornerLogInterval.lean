-- Prove2me | Definitions.hex_58.hex_b8.Def_MTightCornerLogInterval
-- name    : MTightCornerLogInterval
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:47:03.760784+00:00
-- url     : https://prove2.me/theorems/58b82a8d-eac8-55d4-8c7b-f90fba650239
-- title:
--   Matroid prophet module Submission.TightCorner.LogInterval
-- statement:
--   Module `Submission.TightCorner.LogInterval` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/LogInterval.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_67.hex_9f.Def_MTightCornerParameters
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace TightCorner

open Finset

def logPartial (z : ℚ) : ℕ → ℚ
  | 0 => 0
  | n + 1 => logPartial z n + 2 * z ^ (2 * n + 1) / (2 * n + 1)

def logTail (z : ℚ) (n : ℕ) : ℚ :=
  2 * z ^ (2 * n + 1) / ((2 * n + 1) * (1 - z ^ 2))

private theorem cast_logPartial (z : ℚ) (n : ℕ) :
    (logPartial z n : ℝ) = ∑ j ∈ range n, 2 * (z : ℝ) ^ (2 * j + 1) / (2 * j + 1) := by
  induction n with
  | zero => simp [logPartial]
  | succ n ih => simp [logPartial, sum_range_succ, ih]

/-- Two-sided rational atanh-series interval, with a geometric bound on the omitted terms. -/
theorem atanh_interval (z : ℚ) (hz : 0 ≤ z) (hz1 : z < 1) (n : ℕ) :
    (logPartial z n : ℝ) ≤ Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) ∧
    Real.log ((1 + (z : ℝ)) / (1 - (z : ℝ))) ≤ (logPartial z n + logTail z n : ℚ) := by
  let x : ℝ := z
  have hx : 0 ≤ x := by dsimp [x]; exact_mod_cast hz
  have hx1 : x < 1 := by dsimp [x]; exact_mod_cast hz1
  have hs := Real.hasSum_log_sub_log_of_abs_lt_one (x := x) (by rwa [abs_of_nonneg hx])
  let f := fun j : ℕ => 2 * x ^ (2 * j + 1) / (2 * j + 1)
  have hf : HasSum f (Real.log ((1 + x) / (1 - x))) := by
    rw [Real.log_div (by linarith) (by linarith)]
    convert hs using 1
    ext j
    dsimp [f]
    ring
  rw [cast_logPartial]
  constructor
  · rw [← hf.tsum_eq]
    exact hf.summable.sum_le_tsum _ (fun j _ => by positivity)
  · rw [Rat.cast_add, cast_logPartial, ← hf.tsum_eq, ← hf.summable.sum_add_tsum_nat_add n]
    change (∑ i ∈ range n, f i) + ∑' (i : ℕ), f (i + n) ≤
      (∑ i ∈ range n, f i) + (logTail z n : ℝ)
    apply add_le_add_right
    have hxs : x ^ 2 < 1 := by nlinarith [mul_nonneg hx (sub_nonneg.mpr hx1.le)]
    let c := 2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1)
    calc (∑' j, f (j + n)) ≤ ∑' (j : ℕ), c * (x ^ 2) ^ j := by
          apply ((summable_nat_add_iff n).2 hf.summable).tsum_le_tsum _
            ((summable_geometric_of_lt_one (sq_nonneg x) hxs).mul_left c)
          intro j
          dsimp [f, c]
          rw [← pow_mul, show 2 * (j + n) + 1 = (2 * n + 1) + 2 * j by omega, pow_add]
          have hd : 2 * (n : ℝ) + 1 ≤ 2 * ((j + n : ℕ) : ℝ) + 1 := by
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) j]
          calc 2 * (x ^ (2 * n + 1) * x ^ (2 * j)) / (2 * ((j + n : ℕ) : ℝ) + 1) ≤
              2 * (x ^ (2 * n + 1) * x ^ (2 * j)) / (2 * (n : ℝ) + 1) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hd
            _ = 2 * x ^ (2 * n + 1) / (2 * (n : ℝ) + 1) * x ^ (2 * j) := by ring
      _ = (logTail z n : ℝ) := by
        rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg x) hxs]
        simp [logTail, c, x, div_eq_mul_inv, mul_assoc, mul_inv_rev, mul_comm, mul_left_comm]

def zeta : ℚ := (1 - p) / (1 + p)

theorem decay_interval :
    (logPartial zeta 24 : ℝ) ≤ -Real.log (p : ℝ) ∧
    -Real.log (p : ℝ) ≤ (logPartial zeta 24 + logTail zeta 24 : ℚ) := by
  have he : (1 + (zeta : ℝ)) / (1 - (zeta : ℝ)) = (p : ℝ)⁻¹ := by
    norm_num [zeta, p, rho, t, ← Rat.cast_ofNat]
  simpa only [he, Real.log_inv] using atanh_interval zeta (by decide +kernel) (by decide +kernel) 24

theorem decay_lt_log : (d : ℝ) < -Real.log (p : ℝ) :=
  lt_of_lt_of_le (by exact_mod_cast (show d < logPartial zeta 24 by decide +kernel)) decay_interval.1

theorem decay_lt_partial20 : d < logPartial zeta 20 := by decide +kernel

/-- Cubic upper bound for `log (1 + x)` on `x ≥ 0`, sharper than `log (1 + x) ≤ x`:
the alternating-series truncation `x - x²/2 + x³/3` (integrate `1/(1+t) ≤ 1 - t + t²`). -/
theorem log_one_add_le {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + x ^ 3 / 3 := by
  have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) x, 0 ≤ t := by
    intro t ht
    rcases Set.mem_uIcc.mp ht with h | h
    · exact h.1
    · linarith [h.2]
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (fun t => Real.log (1 + t)) ((1 + t)⁻¹) t := by
    intro t ht
    have ht0 : 0 ≤ t := hmem t ht
    have h1 : (1 + t) ≠ 0 := by positivity
    have h := ((hasDerivAt_const t (1:ℝ)).add (hasDerivAt_id t)).log h1
    simpa using h
  have hcont : ContinuousOn (fun t => (1 + t)⁻¹) (Set.uIcc 0 x) := by
    apply ContinuousOn.inv₀
    · fun_prop
    · intro t ht
      have ht0 : 0 ≤ t := hmem t ht
      positivity
  have hlog : Real.log (1 + x) = ∫ t in (0:ℝ)..x, (1 + t)⁻¹ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [add_zero, Real.log_one, sub_zero] at h
    exact h.symm
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) x, (1 + t)⁻¹ ≤ 1 - t + t ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have hpos : (0:ℝ) < 1 + t := by linarith
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith [pow_nonneg ht0 3]
  have hpoly_int : IntervalIntegrable (fun t : ℝ => 1 - t + t ^ 2)
      MeasureTheory.volume 0 x := by
    apply ContinuousOn.intervalIntegrable
    fun_prop
  have hint : (∫ t in (0:ℝ)..x, (1 - t + t ^ 2)) = x - x ^ 2 / 2 + x ^ 3 / 3 := by
    have h1 : IntervalIntegrable (fun t : ℝ => (1:ℝ)) MeasureTheory.volume 0 x :=
      continuous_const.intervalIntegrable 0 x
    have h2 : IntervalIntegrable (fun t : ℝ => t) MeasureTheory.volume 0 x :=
      continuous_id.intervalIntegrable 0 x
    have h3 : IntervalIntegrable (fun t : ℝ => t ^ 2) MeasureTheory.volume 0 x :=
      (continuous_id.pow 2).intervalIntegrable 0 x
    rw [intervalIntegral.integral_add (h1.sub h2) h3,
      intervalIntegral.integral_sub h1 h2]
    simp [integral_id, integral_pow]
    ring
  rw [hlog, ← hint]
  exact intervalIntegral.integral_mono_on hx hcont.intervalIntegrable hpoly_int hle

/-- The cubic log bound is monotone on `[0, 1]`: if `0 ≤ x ≤ y ≤ 1` then
`cub x ≤ cub y` for `cub z = z - z²/2 + z³/3`. -/
theorem cub_mono {x y : ℝ} (hx : 0 ≤ x) (hy1 : y ≤ 1) (hxy : x ≤ y) :
    x - x ^ 2 / 2 + x ^ 3 / 3 ≤ y - y ^ 2 / 2 + y ^ 3 / 3 := by
  have hfact : (y - y ^ 2 / 2 + y ^ 3 / 3) - (x - x ^ 2 / 2 + x ^ 3 / 3) =
      (y - x) * (1 - (x + y) / 2 + (x ^ 2 + x * y + y ^ 2) / 3) := by ring
  have hpos : (0:ℝ) ≤ 1 - (x + y) / 2 + (x ^ 2 + x * y + y ^ 2) / 3 := by
    nlinarith [sq_nonneg (x - y), sq_nonneg x, sq_nonneg y, hx, hy1, hxy,
      mul_nonneg hx (show (0:ℝ) ≤ y by linarith [hx, hxy])]
  have hnonneg := mul_nonneg (by linarith : (0:ℝ) ≤ y - x) hpos
  rw [← hfact] at hnonneg
  linarith

end TightCorner


