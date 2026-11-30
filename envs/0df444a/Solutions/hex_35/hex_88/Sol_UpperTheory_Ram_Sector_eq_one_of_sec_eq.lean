-- Prove2me | solution 1 for UpperTheory.Ram.Sector.eq_one_of_sec_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:35:13.364397+00:00
-- url     : https://prove2.me/submissions/a0580673-bc8d-471a-a263-58be1b026f39

import Mathlib
import Definitions.hex_30.hex_14.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_Sector

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex
open UpperTheory UpperTheory.Ram UpperTheory.Ram.Sector
namespace UpperTheory.Ram.Sector
theorem _root_.solution {w : ℕ} (hw : 0 < w) {ζ z : ℂ} (hζ : ζ ^ w = 1) (hz : 0 < z.im) (hz' : 0 < (ζ * z).im)
    (h : sec w z = sec w (ζ * z)) : ζ = 1 := by
  have hp := Real.pi_pos
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hz0 : z ≠ 0 := fun e => by simp [e] at hz
  have hn : ‖ζ‖ = 1 := by
    have := congrArg norm hζ
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hw.ne').1 this
  have a0 : 0 ≤ arg z := arg_nonneg_iff.2 hz.le
  have b0 : 0 ≤ arg (ζ * z) := arg_nonneg_iff.2 hz'.le
  set a := arg z with ha
  set b := arg (ζ * z) with hb
  have hζe : ζ = exp (((b - a : ℝ) : ℂ) * I) := by
    have e1 := norm_mul_exp_arg_mul_I z
    have e2 := norm_mul_exp_arg_mul_I (ζ * z)
    rw [norm_mul, hn, one_mul] at e2
    have hz1 : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz0
    have e3 : exp ((b : ℂ) * I) = ζ * exp ((a : ℂ) * I) := by
      apply mul_left_cancel₀ hz1
      rw [e2]
      conv_lhs => rw [← e1]
      ring
    push_cast
    rw [sub_mul, exp_sub, e3, mul_div_assoc, div_self (exp_ne_zero _), mul_one]
  rw [hζe, ← exp_nat_mul, exp_eq_one_iff] at hζ
  obtain ⟨n, hn'⟩ := hζ
  have hn2 : (w : ℝ) * (b - a) = n * (2 * Real.pi) := by
    have : (((w : ℝ) * (b - a) : ℝ) : ℂ) * I = ((n * (2 * Real.pi) : ℝ) : ℂ) * I := by
      push_cast at hn' ⊢
      linear_combination hn'
    exact_mod_cast mul_right_cancel₀ I_ne_zero this
  unfold sec at h
  rw [← ha, ← hb] at h
  have x0 : 0 ≤ (w : ℝ) * a / (2 * Real.pi) := by positivity
  have y0 : 0 ≤ (w : ℝ) * b / (2 * Real.pi) := by positivity
  have l1 := Nat.floor_le x0
  have l2 := Nat.lt_floor_add_one ((w : ℝ) * a / (2 * Real.pi))
  have l3 := Nat.floor_le y0
  have l4 := Nat.lt_floor_add_one ((w : ℝ) * b / (2 * Real.pi))
  rw [h] at l1 l2
  have hd : (w : ℝ) * b / (2 * Real.pi) - (w : ℝ) * a / (2 * Real.pi) = n := by
    field_simp
    linarith
  have n1 : (n : ℝ) < 1 := by linarith
  have n2 : (-1 : ℝ) < n := by linarith
  have n0 : n = 0 := by
    have : n < 1 := by exact_mod_cast n1
    have : -1 < n := by exact_mod_cast n2
    omega
  rw [n0] at hn2
  have : b - a = 0 := by
    have h5 : (w : ℝ) * (b - a) = 0 := by simpa using hn2
    exact (mul_eq_zero.1 h5).resolve_left hw'.ne'
  rw [hζe, this]
  simp
end UpperTheory.Ram.Sector
