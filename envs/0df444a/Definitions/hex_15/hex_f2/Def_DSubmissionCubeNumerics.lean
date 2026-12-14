-- Prove2me | Definitions.hex_15.hex_f2.Def_DSubmissionCubeNumerics
-- name    : DSubmissionCubeNumerics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:27:30.242729+00:00
-- url     : https://prove2.me/theorems/15f2c56f-998d-5a26-85e8-2782ad69049a
-- title:
--   D module Submission.Cube.Numerics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7e.hex_d2.Def_DSubmissionMultiscaleNumerics
import Definitions.hex_52.hex_e3.Def_DSubmissionAdaptiveNativeOptimalCoefficientNumerics2
import Definitions.hex_6d.hex_9c.Def_DSubmissionMultiscalePolicy

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-! # The closest 40-digit rational above the full-cube coefficient

`cubeC = 1 / (2 (1 - 1/√2) √F_∞)`, `F_∞ = 1/log 3 - log(17/8)/(2 (log 3)^2)`, equals
`2.2075921852974291773004845697984122355847354699712075388016638866305632928508934…`.
Among rationals with numerator and denominator of at most 40 decimal digits, the
closest one above `cubeC` is `cubeUpper` below (its excess is about `1.35·10^-80`).
The proof reuses the 100-digit bounds on `log 3` and `log (17/8)` from
`Multiscale.Numerics` (their errors are below `10^-100`), plus a 100-digit upper
bound on `√2`; the numeric slack is about `1.2·10^-80`. -/

namespace Cube.Numerics
open Multiscale
noncomputable section

/-- The full-cube limit coefficient. -/
def cubeC : ℝ := 1 / (2 * (1 - 1 / Real.sqrt 2) * Real.sqrt Policy.Finf)

/-- The closest rational above `cubeC` with numerator and denominator of at most 40 digits. -/
def cubeUpper : ℚ :=
  9409002501120211902568056984452382989669 / 4262110802794192620739628339405243827532

/-- The fraction defining `cubeUpper` is reduced. -/
theorem cubeUpper_coprime :
    Nat.Coprime 9409002501120211902568056984452382989669
      4262110802794192620739628339405243827532 := by
  norm_num

theorem cubeUpper_num_den :
    cubeUpper.num = 9409002501120211902568056984452382989669 ∧
      cubeUpper.den = 4262110802794192620739628339405243827532 := by
  have he : cubeUpper = ((9409002501120211902568056984452382989669 : ℤ) : ℚ) /
      ((4262110802794192620739628339405243827532 : ℤ) : ℚ) := by
    unfold cubeUpper; push_cast; rfl
  have hc : Nat.Coprime (9409002501120211902568056984452382989669 : ℤ).natAbs
      (4262110802794192620739628339405243827532 : ℤ).natAbs := cubeUpper_coprime
  rw [he]
  refine ⟨Rat.num_div_eq_of_coprime (by norm_num) hc, ?_⟩
  have := Rat.den_div_eq_of_coprime (by norm_num) hc
  exact_mod_cast this

/-- `√2` from above, 100 digits. -/
def sqrtTwoUpper : ℝ :=
  (14142135623730950488016887242096980785696718753769480731766797379907324784621070388503875343276415728 : ℝ) / 10^100

theorem sqrt_two_lt : Real.sqrt 2 < sqrtTwoUpper :=
  (Real.sqrt_lt' (by norm_num [sqrtTwoUpper])).2 (by norm_num [sqrtTwoUpper])

theorem Finf_pos : 0 < Policy.Finf := Policy.Finf_pos

lemma two_sub_sqrt_two : 2 * (1 - 1 / Real.sqrt 2) = 2 - Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linear_combination h2

open AdaptiveDFT.OptimalCoefficientNumerics (logUpper) in
theorem cubeC_lt_cubeUpper : cubeC < (cubeUpper : ℝ) := by
  have hF := Numerics.Finf_gt
  have hF0 := Policy.Finf_pos
  have h2 := sqrt_two_lt
  have hq : (cubeUpper : ℝ) = (9409002501120211902568056984452382989669 : ℝ) /
      4262110802794192620739628339405243827532 := by
    unfold cubeUpper; push_cast; ring
  set q : ℝ := (cubeUpper : ℝ) with hqdef
  have hFL0 : (0 : ℝ) < 1 / logUpper - Numerics.logRatioUpper / (2 * Numerics.logThreeLower ^ 2) := by
    norm_num [logUpper, Numerics.logRatioUpper, Numerics.logThreeLower]
  have hnum : 1 < q ^ 2 * (6 - 4 * sqrtTwoUpper) *
      (1 / logUpper - Numerics.logRatioUpper / (2 * Numerics.logThreeLower ^ 2)) := by
    rw [hq]
    norm_num [sqrtTwoUpper, logUpper, Numerics.logRatioUpper, Numerics.logThreeLower]
  have hq0 : (0 : ℝ) < q := by rw [hq]; norm_num
  have hs6 : (0 : ℝ) < 6 - 4 * sqrtTwoUpper := by norm_num [sqrtTwoUpper]
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ht0 : 0 < 2 - Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hsF0 : 0 < Real.sqrt Policy.Finf := Real.sqrt_pos.2 hF0
  have hsF : Real.sqrt Policy.Finf ^ 2 = Policy.Finf := Real.sq_sqrt hF0.le
  have hsq : (q * ((2 - Real.sqrt 2) * Real.sqrt Policy.Finf)) ^ 2 =
      q ^ 2 * (6 - 4 * Real.sqrt 2) * Policy.Finf := by
    have h62 : (2 - Real.sqrt 2) ^ 2 = 6 - 4 * Real.sqrt 2 := by nlinarith
    rw [mul_pow, mul_pow, hsF, h62]; ring
  have hA : q ^ 2 * (6 - 4 * sqrtTwoUpper) ≤ q ^ 2 * (6 - 4 * Real.sqrt 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hB : q ^ 2 * (6 - 4 * sqrtTwoUpper) *
      (1 / logUpper - Numerics.logRatioUpper / (2 * Numerics.logThreeLower ^ 2)) ≤
      q ^ 2 * (6 - 4 * Real.sqrt 2) * Policy.Finf :=
    mul_le_mul hA hF.le hFL0.le (by nlinarith)
  have hkey : (1 : ℝ) ^ 2 < (q * ((2 - Real.sqrt 2) * Real.sqrt Policy.Finf)) ^ 2 := by
    rw [hsq]; linarith
  have hlt : 1 < q * ((2 - Real.sqrt 2) * Real.sqrt Policy.Finf) :=
    lt_of_pow_lt_pow_left₀ 2 (by positivity) hkey
  unfold cubeC
  rw [two_sub_sqrt_two, div_lt_iff₀ (by positivity)]
  exact hlt

lemma cubeC_mul :
    cubeC * (1 - Real.sqrt (1 / 2)) = Real.sqrt (1 / (4 * Policy.Finf)) := by
  have hF := Policy.Finf_pos
  have hfp : 0 < Real.sqrt Policy.Finf := Real.sqrt_pos.2 hF
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have ht : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one h2p]; nlinarith
  unfold cubeC
  have hne : Real.sqrt 2 - 1 ≠ 0 := ne_of_gt (by nlinarith)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_div (by norm_num), Real.sqrt_one,
    Real.sqrt_mul (by norm_num), h4]
  field_simp
  try exact div_self hne

lemma cubeC_pos : 0 < cubeC := by
  have hF := Policy.Finf_pos
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2p : 0 < Real.sqrt 2 := by positivity
  have ht : 0 < 1 - 1 / Real.sqrt 2 := by
    rw [sub_pos, div_lt_one h2p]; nlinarith
  have hfp : 0 < Real.sqrt Policy.Finf := Real.sqrt_pos.2 hF
  unfold cubeC; positivity

/-- Any coefficient above `cubeC` leaves room for an axis coefficient above the
local limit `√(1/(4F_∞))` and a contraction above `1/2`. -/
theorem cube_margins_of_gt {C : ℝ} (hC : cubeC < C) :
    ∃ a ρ : ℝ, Real.sqrt (1 / (4 * Policy.Finf)) < a ∧ 1 / 2 < ρ ∧ ρ < 1 ∧
      a + C * Real.sqrt ρ < C := by
  have hC0 : 0 < C := cubeC_pos.trans hC
  set s := Real.sqrt (1 / 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hs1 : s < 1 := by rw [hs, Real.sqrt_lt' (by norm_num)]; norm_num
  have hid := cubeC_mul
  set g := C * (1 - s) - Real.sqrt (1 / (4 * Policy.Finf)) with hg
  have hg0 : 0 < g := by
    rw [hg, ← hid]; nlinarith
  set δ := min (g / (2 * C)) ((1 - s) / 2) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by linarith)
  have hδ1 : δ ≤ g / (2 * C) := min_le_left _ _
  have hδ2 : δ ≤ (1 - s) / 2 := min_le_right _ _
  have hCδ : C * δ ≤ g / 2 := by
    calc C * δ ≤ C * (g / (2 * C)) := mul_le_mul_of_nonneg_left hδ1 hC0.le
      _ = g / 2 := by field_simp
  refine ⟨Real.sqrt (1 / (4 * Policy.Finf)) + g / 4, (s + δ) ^ 2, by linarith,
    by nlinarith, by nlinarith, ?_⟩
  rw [Real.sqrt_sq (by linarith)]
  nlinarith

end
end Cube.Numerics


