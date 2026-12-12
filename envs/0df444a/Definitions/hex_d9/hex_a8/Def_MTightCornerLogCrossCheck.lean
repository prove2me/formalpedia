-- Prove2me | Definitions.hex_d9.hex_a8.Def_MTightCornerLogCrossCheck
-- name    : MTightCornerLogCrossCheck
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:51:09.522193+00:00
-- url     : https://prove2.me/theorems/d9a895a0-869e-5ce5-aff6-5c9599d52629
-- title:
--   Matroid prophet module Submission.TightCorner.LogCrossCheck
-- statement:
--   Module `Submission.TightCorner.LogCrossCheck` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/LogCrossCheck.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_58.hex_b8.Def_MTightCornerLogInterval

namespace TightCorner

private def atanhArg (x : ℚ) : ℚ := (x - 1) / (x + 1)
private def lnUpper (x : ℚ) (k : ℕ) : ℚ :=
  let z := atanhArg (x / 2 ^ k)
  logPartial z 24 + logTail z 24 + k * (logPartial (1 / 3) 24 + logTail (1 / 3) 24)

private theorem atanhArg_bounds {x : ℚ} (hx : 1 ≤ x) :
    0 ≤ atanhArg x ∧ atanhArg x < 1 := by
  have hx0 : 0 < x + 1 := by linarith
  unfold atanhArg
  exact ⟨div_nonneg (sub_nonneg.mpr hx) hx0.le, (div_lt_one hx0).2 (by linarith)⟩

private theorem atanhArg_identity {x : ℚ} (hx : 1 ≤ x) :
    (1 + (atanhArg x : ℝ)) / (1 - (atanhArg x : ℝ)) = (x : ℝ) := by
  have hx' : 1 ≤ (x : ℝ) := by exact_mod_cast hx
  simp only [atanhArg, Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_one]
  field_simp
  ring

/-- The range-reduced atanh upper bound used for both independent log tilt checks. -/
private theorem log_le_upper (x : ℚ) (k : ℕ) (hx : 1 ≤ x / 2 ^ k) :
    Real.log (x : ℝ) ≤ (lnUpper x k : ℝ) := by
  let y : ℚ := x / 2 ^ k
  have hy : 1 ≤ y := hx
  have hyR : 0 < (y : ℝ) := by exact_mod_cast (zero_lt_one.trans_le hy)
  have h := atanh_interval (atanhArg y) (atanhArg_bounds hy).1 (atanhArg_bounds hy).2 24
  rw [atanhArg_identity hy] at h
  have h2 := (atanh_interval (1 / 3) (by decide +kernel) (by decide +kernel) 24).2
  norm_num only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] at h2
  have he : (x : ℝ) = (y : ℝ) * (2 : ℝ) ^ k := by
    simp only [y, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat]
    field_simp
  rw [he, Real.log_mul hyR.ne' (by positivity), Real.log_pow]
  simp only [lnUpper, ← show y = x / 2 ^ k from rfl, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast]
  apply add_le_add
  · exact_mod_cast h.2
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast h2) (Nat.cast_nonneg _)

theorem generator_log_check :
    Real.log ((A / (u * v) : ℚ) : ℝ) < (mu : ℝ) * (-Real.log (p : ℝ)) := by
  calc Real.log ((A / (u * v) : ℚ) : ℝ) ≤ (lnUpper (A / (u * v)) 15 : ℝ) :=
      log_le_upper _ 15 (by decide +kernel)
    _ < (mu * logPartial zeta 24 : ℚ) := Rat.cast_lt.mpr (by decide +kernel)
    _ ≤ _ := by
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left decay_interval.1 (Rat.cast_nonneg.mpr (by decide +kernel))

theorem witness_log_check :
    Real.log ((((1 - p) / (w * v)) : ℚ) : ℝ) < (nu : ℝ) * (-Real.log (p : ℝ)) := by
  calc Real.log ((((1 - p) / (w * v)) : ℚ) : ℝ) ≤ (lnUpper ((1 - p) / (w * v)) 15 : ℝ) :=
      log_le_upper _ 15 (by decide +kernel)
    _ < (nu * logPartial zeta 24 : ℚ) := Rat.cast_lt.mpr (by decide +kernel)
    _ ≤ _ := by
      rw [Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left decay_interval.1 (Rat.cast_nonneg.mpr (by decide +kernel))

end TightCorner


