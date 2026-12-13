-- Prove2me | solution 1 for ElliottHalberstam.four_mul_distInt_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:09:41.962781+00:00
-- url     : https://prove2.me/submissions/05f8070c-e902-44e0-ae79-2a3a81085303

import Mathlib
import Definitions.hex_20.hex_86.Def_EH_LargeSieve

section
open Finset

namespace ElliottHalberstam

theorem eC_add (x y : ℝ) : eC (x + y) = eC x * eC y := by
  rw [eC, eC, eC, ← Complex.exp_add]; congr 1; push_cast; ring

theorem eC_intCast (n : ℤ) : eC n = 1 := by
  rw [eC, ← Complex.exp_int_mul_two_pi_mul_I n]; congr 1; push_cast; ring

variable {ι : Type*}

variable [DecidableEq ι]

end ElliottHalberstam
end

open Finset
open ElliottHalberstam
theorem solution (x : ℝ) : 4 * distInt x ≤ ‖eC x - 1‖ := by
  set t := x - round x with ht
  have hx : eC x = eC t := by
    have h : eC x = eC (t + (round x : ℤ)) := by congr 1; rw [ht]; ring
    rw [h, eC_add, eC_intCast, mul_one]
  rw [hx, distInt]
  have h1 : ‖eC t - 1‖ = ‖2 * Real.sin ((2 * Real.pi * t) / 2)‖ := by
    rw [eC, mul_comm]; exact Complex.norm_exp_I_mul_ofReal_sub_one _
  have hπ := Real.pi_pos
  have habs : |t| ≤ 1 / 2 := abs_sub_round x
  have h2 : 2 / Real.pi * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith)
  have h2' : 2 * |t| ≤ Real.sin (Real.pi * |t|) := by
    have e : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by field_simp
    rwa [e] at h2
  have h3 : |Real.sin ((2 * Real.pi * t) / 2)| = Real.sin (Real.pi * |t|) := by
    have e : (2 * Real.pi * t) / 2 = Real.pi * t := by ring
    rw [e]
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by rw [abs_of_nonneg h] at habs; nlinarith))
    · rw [abs_of_nonpos h, mul_neg, Real.sin_neg]
      rw [abs_of_nonpos h] at habs
      have : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
      rw [mul_neg, Real.sin_neg] at this
      exact abs_of_nonpos (by linarith)
  rw [h1, Real.norm_eq_abs, abs_mul, abs_two, h3]
  linarith
