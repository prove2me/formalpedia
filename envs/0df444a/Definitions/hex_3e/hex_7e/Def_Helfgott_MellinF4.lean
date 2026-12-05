-- Prove2me | Definitions.hex_3e.hex_7e.Def_Helfgott_MellinF4
-- name    : Helfgott_MellinF4
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-05T13:08:42.994972+00:00
-- url     : https://prove2.me/theorems/3e7e2ceb-fdd7-534f-8d3d-7e8278dbb86b
-- title:
--   Mellin core MellinF4
-- statement:
--   External Lean formalization core, split part.
-- source:
--   calr3/ternary-goldbach, split for compile budget

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
import Definitions.hex_09.hex_6f.Def_Helfgott_MellinF1
import Definitions.hex_d1.hex_23.Def_Helfgott_MellinF2
import Definitions.hex_81.hex_a5.Def_Helfgott_MellinF3

/- ===== TernaryGoldbach/Explicit/LGrowthLeft.lean ===== -/

/-!
# Growth of `L(s, χ)` for `ℜs ≤ 1/4` (`χ` primitive, `≠ 1`)

From the functional equation `Λ(1 − s, χ) = q^{s−1/2} ε Λ(s, χ⁻¹)`, `Λ(s, χ) = Γℝ(s + κ) L(s, χ)`:
`|L(1 − s, χ)| = q^{σ−1/2} π^{1/2−σ} |Γ((s+κ)/2)| / |Γ((1−s+κ)/2)| · |L(s, χ⁻¹)|`. The numerator is at
most `Γ(ℜ)` (the Gamma integral), and the reflection formula bounds the denominator below by
`π e^{−π|t|/2}/24`. The resulting bound grows like `e^{π|t|/2}`, which is all that is needed.
-/

open Complex MeasureTheory Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

theorem norm_Gamma_le_Gamma_re {s : ℂ} (hs : 0 < s.re) : ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Complex.GammaIntegral, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : (0:ℝ) < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx']
  simp

theorem Gamma_le_one_of_mem {x : ℝ} (h1 : 1 ≤ x) (h2 : x ≤ 2) : Real.Gamma x ≤ 1 := by
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 1) (y := 2) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [Real.Gamma_one, Real.Gamma_two, max_self] at h
  exact h

theorem Gamma_le_24 {x : ℝ} (h1 : 3 / 8 ≤ x) (h2 : x ≤ 5) : Real.Gamma x ≤ 24 := by
  have h38 : Real.Gamma (3 / 8) ≤ 8 / 3 := by
    have e := Real.Gamma_add_one (s := 3 / 8) (by norm_num)
    have h := Gamma_le_one_of_mem (x := 3 / 8 + 1) (by norm_num) (by norm_num)
    rw [e] at h
    nlinarith
  have h5 : Real.Gamma 5 = 24 := by
    rw [show (5:ℝ) = ((4:ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have h := Real.convexOn_Gamma.le_max_of_mem_segment (x := 3 / 8) (y := 5) (z := x)
    (by norm_num) (by norm_num) (by rw [segment_eq_Icc (by norm_num)]; exact ⟨h1, h2⟩)
  rw [h5] at h
  exact h.trans (max_le (by linarith) le_rfl)

theorem norm_sin_le_exp (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  have h : ‖Complex.sin w‖ ≤ (Real.exp w.im + Real.exp (-w.im)) / 2 := by
    rw [Complex.sin, norm_div, norm_mul]
    simp only [Complex.norm_I, mul_one, Complex.norm_ofNat]
    rw [div_le_div_iff_of_pos_right (by norm_num)]
    refine (norm_sub_le _ _).trans (le_of_eq ?_)
    rw [Complex.norm_exp, Complex.norm_exp]
    simp [Complex.mul_re]
  refine h.trans ?_
  rcases le_total 0 w.im with hw | hw
  · rw [abs_of_nonneg hw]
    have := Real.exp_le_exp.2 (show -w.im ≤ w.im by linarith); linarith
  · rw [abs_of_nonpos hw]
    have := Real.exp_le_exp.2 (show w.im ≤ -w.im by linarith); linarith

/-- `|Γ(w)| ≥ π e^{−π|ℑw|}/24` for `−4 ≤ ℜw ≤ 5/8`, `ℑw ≠ 0`. -/
theorem norm_Gamma_ge {w : ℂ} (h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) (him : w.im ≠ 0) :
    π * Real.exp (-(π * |w.im|)) / 24 ≤ ‖Complex.Gamma w‖ := by
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    rw [Complex.sin_ne_zero_iff]
    intro k hk
    have := congrArg Complex.im hk
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.intCast_re, Complex.intCast_im, mul_zero] at this
    exact him ((mul_eq_zero.1 this).resolve_left Real.pi_ne_zero)
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hG1 : ‖Complex.Gamma (1 - w)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re hre1).trans (Gamma_le_24 (by simp; linarith) (by simp; linarith))
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  have hprod : ‖Complex.Gamma w‖ * ‖Complex.Gamma (1 - w)‖ = π / ‖Complex.sin (π * w)‖ := by
    rw [← norm_mul, hrefl, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  have hs0 : 0 < ‖Complex.sin (π * w)‖ := norm_pos_iff.2 hsin
  have hG1pos : 0 < ‖Complex.Gamma (1 - w)‖ := by
    rcases (norm_nonneg (Complex.Gamma (1 - w))).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hprod
      exact absurd hprod.symm (div_ne_zero Real.pi_ne_zero hs0.ne')
  have e1 : ‖Complex.Gamma w‖ = π / (‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖) := by
    rw [div_mul_eq_div_div, ← hprod]; field_simp
  rw [e1]
  have hden : ‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖ ≤ 24 * Real.exp (π * |w.im|) := by
    have := mul_le_mul hsinb hG1 hG1pos.le (Real.exp_pos _).le
    linarith
  calc π * Real.exp (-(π * |w.im|)) / 24 = π / (24 * Real.exp (π * |w.im|)) := by
        rw [Real.exp_neg]; field_simp
    _ ≤ π / (‖Complex.sin (π * w)‖ * ‖Complex.Gamma (1 - w)‖) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hden

/-! ## The gamma factors -/

theorem norm_cpow_pi (s : ℂ) : ‖(π : ℂ) ^ s‖ = π ^ s.re := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]

/-- `|Γℝ(s)| ≤ 24` for `3/4 ≤ ℜs ≤ 9`... and for `ℜs + 1` in the same range. -/
theorem norm_Gammaℝ_le {s : ℂ} (h1 : 3 / 4 ≤ s.re) (h2 : s.re ≤ 10) : ‖Gammaℝ s‖ ≤ 24 := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (s / 2).re = s.re / 2 := by simp
  have hpi : π ^ (-s / 2).re ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three])
    simp; linarith
  have hG : ‖Complex.Gamma (s / 2)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re (by rw [hre]; linarith)).trans (Gamma_le_24 (by rw [hre]; linarith)
      (by rw [hre]; linarith))
  calc π ^ (-s / 2).re * ‖Complex.Gamma (s / 2)‖ ≤ 1 * 24 :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ = 24 := by ring

/-- `|Γℝ(w)| ≥ 0.0628 e^{−π|ℑw|/2}` for `−8 ≤ ℜw ≤ 5/4`, `ℑw ≠ 0`. -/
theorem norm_Gammaℝ_ge {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 5 / 4) (him : w.im ≠ 0) :
    0.0628 * Real.exp (-(π * |w.im| / 2)) ≤ ‖Gammaℝ w‖ := by
  rw [Gammaℝ_def, norm_mul, norm_cpow_pi]
  have hre : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  have hG := norm_Gamma_ge (w := w / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
    (by rw [him2]; exact div_ne_zero him two_ne_zero)
  rw [him2, abs_div, abs_two] at hG
  have hpi : 0.48 ≤ π ^ (-w / 2).re := by
    have he : (-w / 2).re = -(w.re / 2) := by simp; ring
    rw [he]
    have : π ^ (-(5 / 8 : ℝ)) ≤ π ^ (-(w.re / 2)) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    refine le_trans ?_ this
    rw [Real.rpow_neg Real.pi_pos.le, le_inv_comm₀ (by norm_num) (by positivity)]
    have hx : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
    have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
      have := Real.pi_lt_d2
      calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
        _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
    rw [← h8] at h5
    exact (pow_le_pow_iff_left₀ hx (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5
  have hpi3 := Real.pi_gt_d2
  have e : π * |w.im| / 2 = π * (|w.im| / 2) := by ring
  rw [e]
  calc 0.0628 * Real.exp (-(π * (|w.im| / 2)))
      ≤ 0.48 * (π * Real.exp (-(π * (|w.im| / 2))) / 24) := by
        have := Real.exp_pos (-(π * (|w.im| / 2)))
        nlinarith
    _ ≤ π ^ (-w / 2).re * ‖Complex.Gamma (w / 2)‖ :=
        mul_le_mul hpi hG (by positivity) (by positivity)

/-- `|1/Γ(w)| ≤ (24/π) e^{π|ℑw|}` for `−4 ≤ ℜw ≤ 5/8` (reflection; also at the poles). -/
theorem norm_inv_Gamma_le {w : ℂ} (h1 : -4 ≤ w.re) (h2 : w.re ≤ 5 / 8) :
    ‖(Complex.Gamma w)⁻¹‖ ≤ 24 / π * Real.exp (π * |w.im|) := by
  by_cases hΓ : Complex.Gamma w = 0
  · rw [hΓ, inv_zero, norm_zero]; positivity
  have hre1 : 0 < (1 - w).re := by simp; linarith
  have hΓ1 : Complex.Gamma (1 - w) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hre1
  have hrefl := Complex.Gamma_mul_Gamma_one_sub w
  have hsin : Complex.sin (π * w) ≠ 0 := by
    intro h; rw [h, div_zero] at hrefl; exact mul_ne_zero hΓ hΓ1 hrefl
  have e : (Complex.Gamma w)⁻¹ = Complex.Gamma (1 - w) * Complex.sin (π * w) / π := by
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    rw [show Complex.Gamma w * Complex.Gamma (1 - w) * Complex.sin (w * π) =
      (Complex.Gamma w * Complex.Gamma (1 - w)) * Complex.sin (π * w) by ring, hrefl]
    field_simp
  have hG1 : ‖Complex.Gamma (1 - w)‖ ≤ 24 :=
    (norm_Gamma_le_Gamma_re hre1).trans (Gamma_le_24 (by simp; linarith) (by simp; linarith))
  have hsinb : ‖Complex.sin (π * w)‖ ≤ Real.exp (π * |w.im|) := by
    refine (norm_sin_le_exp _).trans (le_of_eq ?_)
    congr 1
    simp [abs_mul, abs_of_pos Real.pi_pos]
  rw [e, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [div_le_iff₀ Real.pi_pos]
  calc ‖Complex.Gamma (1 - w)‖ * ‖Complex.sin (π * w)‖ ≤ 24 * Real.exp (π * |w.im|) :=
        mul_le_mul hG1 hsinb (norm_nonneg _) (by norm_num)
    _ = 24 / π * Real.exp (π * |w.im|) * π := by field_simp

/-- `|1/Γℝ(w)| ≤ 16 e^{π|ℑw|/2}` for `−8 ≤ ℜw ≤ 5/4`. -/
theorem norm_inv_Gammaℝ_le {w : ℂ} (h1 : -8 ≤ w.re) (h2 : w.re ≤ 5 / 4) :
    ‖(Gammaℝ w)⁻¹‖ ≤ 16 * Real.exp (π * |w.im| / 2) := by
  rw [Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, norm_cpow_pi]
  have hre : (w / 2).re = w.re / 2 := by simp
  have him2 : (w / 2).im = w.im / 2 := by simp
  have hG := norm_inv_Gamma_le (w := w / 2) (by rw [hre]; linarith) (by rw [hre]; linarith)
  rw [him2, abs_div, abs_two] at hG
  have hpi : π ^ (-(-w / 2)).re ≤ 0.48⁻¹ := by
    have he : (-(-w / 2)).re = w.re / 2 := by simp; ring
    rw [he]
    have : π ^ (w.re / 2) ≤ π ^ (5 / 8 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) (by linarith)
    refine this.trans ?_
    have hx : 0 ≤ π ^ (5 / 8 : ℝ) := by positivity
    have h8 : (π ^ (5 / 8 : ℝ)) ^ 8 = π ^ 5 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]; norm_num
    have h5 : π ^ 5 ≤ (0.48⁻¹ : ℝ) ^ 8 := by
      have := Real.pi_lt_d2
      calc π ^ 5 ≤ 3.15 ^ 5 := pow_le_pow_left₀ Real.pi_pos.le this.le 5
        _ ≤ (0.48⁻¹ : ℝ) ^ 8 := by norm_num
    rw [← h8] at h5
    exact (pow_le_pow_iff_left₀ hx (by norm_num) (by norm_num : (8:ℕ) ≠ 0)).1 h5
  have hpi3 := Real.pi_gt_d2
  have e : π * |w.im| / 2 = π * (|w.im| / 2) := by ring
  rw [e]
  calc π ^ (-(-w / 2)).re * ‖(Complex.Gamma (w / 2))⁻¹‖
      ≤ 0.48⁻¹ * (24 / π * Real.exp (π * (|w.im| / 2))) :=
        mul_le_mul hpi hG (norm_nonneg _) (by norm_num)
    _ ≤ 16 * Real.exp (π * (|w.im| / 2)) := by
        have hE := Real.exp_pos (π * (|w.im| / 2))
        have : 0.48⁻¹ * (24 / π) ≤ 16 := by
          rw [show (0.48⁻¹ : ℝ) * (24 / π) = 50 / π by norm_num; ring, div_le_iff₀ Real.pi_pos]
          linarith
        nlinarith

/-! ## The bound -/

theorem norm_rootNumber {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive) :
    ‖DirichletCharacter.rootNumber χ‖ = 1 := by
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hg : ‖gaussSum χ ZMod.stdAddChar‖ = √N := by
    rw [← TernaryGoldbach.norm_sq_gaussSum_of_isPrimitive hχ, Real.sqrt_sq (norm_nonneg _)]
  rw [DirichletCharacter.rootNumber, norm_div, norm_div, hg, norm_pow, Complex.norm_I, one_pow,
    div_one, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have : ((1 / 2 : ℂ)).re = 1 / 2 := by norm_num
  rw [this, ← Real.sqrt_eq_rpow, div_self (Real.sqrt_pos.2 hN).ne']

/-- **Growth on the left**: for `χ` primitive, `χ ≠ 1`, `−8 ≤ ℜz ≤ 1/4`:
`|L(z, χ)| ≤ 512 q⁹ (q + 1)(|ℑz| + 9) e^{π|ℑz|/2}`. -/
theorem norm_LFunction_left {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {z : ℂ} (h1 : -8 ≤ z.re) (h2 : z.re ≤ 1 / 4) :
    ‖χ.LFunction z‖ ≤ 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) *
      Real.exp (π * |z.im| / 2) := by
  have hN : N ≠ 1 := by
    rintro rfl; exact hχ1 (Subsingleton.elim _ _)
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set s := 1 - z with hs
  have hz : z = 1 - s := by rw [hs]; ring
  have hsre : s.re = 1 - z.re := by simp [hs]
  have hsim : s.im = -z.im := by simp [hs]
  have hσ1 : 3 / 4 ≤ s.re := by rw [hsre]; linarith
  have hσ2 : s.re ≤ 9 := by rw [hsre]; linarith
  have hχi : χ⁻¹ ≠ 1 := fun h => hχ1 (inv_eq_one.1 h)
  have hGs : ‖DirichletCharacter.gammaFactor χ⁻¹ s‖ ≤ 24 := by
    rcases χ⁻¹.even_or_odd with he | ho
    · rw [he.gammaFactor_def]; exact norm_Gammaℝ_le hσ1 (by linarith)
    · rw [ho.gammaFactor_def]; exact norm_Gammaℝ_le (by simp; linarith) (by simp; linarith)
  have hΛ : DirichletCharacter.completedLFunction χ⁻¹ s =
      DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s := by
    have hGs0 : DirichletCharacter.gammaFactor χ⁻¹ s ≠ 0 := by
      rcases χ⁻¹.even_or_odd with he | ho
      · rw [he.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by linarith)
      · rw [ho.gammaFactor_def]; exact Gammaℝ_ne_zero_of_re_pos (by simp; linarith)
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ⁻¹ s (Or.inr hN)]
    field_simp
  have hG1 : ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖ ≤ 16 * Real.exp (π * |z.im| / 2) := by
    rcases χ.even_or_odd with he | ho
    · rw [he.gammaFactor_def, ← hz]; exact norm_inv_Gammaℝ_le h1 (by linarith)
    · rw [ho.gammaFactor_def, ← hz]
      have := norm_inv_Gammaℝ_le (w := z + 1) (by simp; linarith) (by simp; linarith)
      simpa using this
  have hL : χ.LFunction z = (N : ℂ) ^ (s - 1 / 2) * DirichletCharacter.rootNumber χ *
      (DirichletCharacter.gammaFactor χ⁻¹ s * χ⁻¹.LFunction s) *
        (DirichletCharacter.gammaFactor χ (1 - s))⁻¹ := by
    rw [DirichletCharacter.LFunction_eq_completed_div_gammaFactor χ z (Or.inr hN), hz,
      hχ.completedLFunction_one_sub s, hΛ, div_eq_mul_inv]
  rw [hL, norm_mul, norm_mul, norm_mul, norm_mul, norm_rootNumber hχ, mul_one,
    Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))]
  have hNp : (N : ℝ) ^ (s - 1 / 2).re ≤ (N : ℝ) ^ 9 := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by simp; linarith)
  have hLs : ‖χ⁻¹.LFunction s‖ ≤ ((N : ℝ) + 1) * (|z.im| + 9) / (3 / 4) := by
    refine (norm_LFunction_le hχi (by linarith)).trans ?_
    have hsn : ‖s‖ ≤ |z.im| + 9 := by
      refine (Complex.norm_le_abs_re_add_abs_im s).trans ?_
      rw [hsim, abs_neg, abs_of_pos (by linarith : (0:ℝ) < s.re)]; linarith
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hsn (by positivity)) (by norm_num) hσ1
  calc (N : ℝ) ^ (s - 1 / 2).re * (‖DirichletCharacter.gammaFactor χ⁻¹ s‖ * ‖χ⁻¹.LFunction s‖) *
        ‖(DirichletCharacter.gammaFactor χ (1 - s))⁻¹‖
      ≤ (N : ℝ) ^ 9 * (24 * (((N : ℝ) + 1) * (|z.im| + 9) / (3 / 4))) *
          (16 * Real.exp (π * |z.im| / 2)) := by
        gcongr
    _ = 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|z.im| + 9) * Real.exp (π * |z.im| / 2) := by ring

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/ZeroCount.lean ===== -/

/-!
# A crude count of the zeros of `L(s, χ)` (`χ ≠ 1`)

By Jensen's formula (`AnalyticOnNhd.sum_divisor_le`) on the discs `|s − (2 + iT)| ≤ 1.6 < 1.95`,
which stay in `ℜs ≥ 0.05` where `|L(s, χ)| ≤ (q + 1)|s|/ℜs`, and `|L(2 + iT, χ)| ≥ 2 − ζ(2)`:
the zeros (with multiplicity) in `|s − (2 + iT)| ≤ 1.6` — in particular those with `ℜs ≥ 1/2`,
`|ℑs − T| ≤ 1/2` — number at most `(log(q + 1) + log(|T| + 4) + 4.04)/0.1978`.
-/

open Complex MeasureTheory Set Filter Metric
open scoped Real

namespace TernaryGoldbach.Explicit

variable {q : ℕ} [NeZero q]

/-- `|L(s, χ) − 1| ≤ ζ(2) − 1` on `ℜs = 2`, so `|L(s, χ)| ≥ 2 − π²/6`. -/
theorem norm_LFunction_two_ge (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s.re = 2) :
    2 - π ^ 2 / 6 ≤ ‖χ.LFunction s‖ := by
  have hs1 : 1 < s.re := by rw [hs]; norm_num
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1, LSeries]
  have hsum := χ.LSeriesSummable_of_one_lt_re hs1
  rw [hsum.tsum_eq_add_tsum_ite 1]
  have h1 : LSeries.term (fun n => χ (n : ZMod q)) s 1 = 1 := by
    simp [LSeries.term]
  rw [h1]
  set c : ℕ → ℝ := fun n => if n = 1 then 0 else 1 / (n : ℝ) ^ 2
  have hc : HasSum c (π ^ 2 / 6 - 1) := by
    have h := hasSum_zeta_two
    have h' := h.summable.tsum_eq_add_tsum_ite 1
    rw [h.tsum_eq] at h'
    have : ∑' n, c n = π ^ 2 / 6 - 1 := by simp only [c]; norm_num at h' ⊢; linarith
    rw [← this]
    exact (h.summable.congr_cofinite (by
      filter_upwards [Filter.eventually_cofinite_ne 1] with n hn
      simp [c, hn])).hasSum
  have hb : ‖∑' n, (if n = 1 then 0 else LSeries.term (fun n => χ (n : ZMod q)) s n)‖ ≤
      π ^ 2 / 6 - 1 := by
    refine tsum_of_norm_bounded hc fun n => ?_
    by_cases hn : n = 1
    · simp [c, hn]
    · simp only [c, hn, ite_false]
      rw [LSeries.norm_term_eq]
      split_ifs with h0
      · simp [h0]
      · rw [hs]
        have hn0 : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h0
        have : ‖χ (n : ZMod q)‖ ≤ 1 := DirichletCharacter.norm_le_one _ _
        rw [Real.rpow_two]
        exact div_le_div_of_nonneg_right this (by positivity)
  have := norm_sub_norm_le (1 : ℂ) (-(∑' n, (if n = 1 then 0 else
    LSeries.term (fun n => χ (n : ZMod q)) s n)))
  rw [norm_one, norm_neg, sub_neg_eq_add] at this
  linarith

/-- **Crude zero count** (Jensen): the zeros of `L(s, χ)` with `|s − (2 + iT)| ≤ 1.6`, counted with
multiplicity, number at most `(log(q + 1) + log(|T| + 4) + 4.04) / 0.1978`. -/
theorem zero_count_disc {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall (2 + T * I) |(1.6 : ℝ)|) u : ℤ) : ℝ) ≤
      (Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + 4.04) / 0.1978 := by
  set c : ℂ := 2 + T * I with hc
  have hcre : c.re = 2 := by simp [hc]
  have hcn : ‖c‖ ≤ 2 + |T| := by
    refine (norm_add_le _ _).trans ?_
    simp [Complex.norm_real, Real.norm_eq_abs]
  set M : ℝ := ((q : ℝ) + 1) * (|T| + 4) / 0.05 with hM
  have hM1 : 1 ≤ M := by
    rw [hM, le_div_iff₀ (by norm_num)]
    have : (1:ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
    nlinarith [abs_nonneg T]
  have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall c |(1.95 : ℝ)|) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ).analyticAt z
  have hLc := norm_LFunction_two_ge χ hcre
  have hpi := Real.pi_lt_d4
  have hLc0 : (0.355 : ℝ) ≤ ‖χ.LFunction c‖ := by nlinarith [Real.pi_pos]
  have hfc : χ.LFunction c ≠ 0 := by
    intro h; rw [h, norm_zero] at hLc0; norm_num at hLc0
  have hbound : ∀ z ∈ sphere c |(1.95 : ℝ)|, ‖χ.LFunction z‖ ≤ M := by
    intro z hz
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ) < 1.95)] at hz
    have hre : 0.05 ≤ z.re := by
      have := Complex.abs_re_le_norm (z - c)
      rw [Complex.sub_re, hcre, hz] at this
      linarith [neg_abs_le (z.re - 2)]
    have hzn : ‖z‖ ≤ |T| + 4 := by
      have := norm_le_insert' z c
      have h2 : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
        calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
          _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      linarith
    refine (norm_LFunction_le hχ (by linarith)).trans ?_
    rw [hM]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hzn (by positivity))
      (by norm_num) hre
  have h := hf.sum_divisor_le (r := 1.6) (R := 1.95) (by norm_num) (by norm_num) hM1 hfc hbound
  refine h.trans ?_
  have hlogR : (0.1978 : ℝ) ≤ Real.log (1.95 / 1.6) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    have := Real.exp_bound' (x := 0.1978) (by norm_num) (by norm_num) (n := 4) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
    linarith
  have hnum : Real.log (M / ‖χ.LFunction c‖) ≤
      Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + 4.04 := by
    have hq1 : (0:ℝ) < (q : ℝ) + 1 := by positivity
    have hT4 : (0:ℝ) < |T| + 4 := by positivity
    have h1 : M / ‖χ.LFunction c‖ ≤ ((q : ℝ) + 1) * (|T| + 4) * 56.4 := by
      rw [div_le_iff₀ (by linarith), hM]
      have hp : (0:ℝ) < ((q : ℝ) + 1) * (|T| + 4) := by positivity
      rw [div_le_iff₀ (by norm_num)]
      nlinarith
    have h2 : Real.log (((q : ℝ) + 1) * (|T| + 4) * 56.4) =
        Real.log ((q : ℝ) + 1) + Real.log (|T| + 4) + Real.log 56.4 := by
      rw [Real.log_mul (by positivity) (by norm_num), Real.log_mul (by positivity) (by positivity)]
    have h3 : Real.log 56.4 ≤ 4.04 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      have := Real.exp_one_gt_d9
      calc (56.4 : ℝ) ≤ 2.7182818283 ^ 4 * 1.04 := by norm_num
        _ ≤ Real.exp 1 ^ 4 * Real.exp 0.04 := by
          gcongr
          have := Real.add_one_le_exp (0.04 : ℝ); linarith
        _ = Real.exp 4.04 := by rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hpos : 0 < M / ‖χ.LFunction c‖ := by
      have : 0 < M := by linarith
      positivity
    calc Real.log (M / ‖χ.LFunction c‖) ≤ Real.log (((q : ℝ) + 1) * (|T| + 4) * 56.4) :=
          Real.log_le_log hpos h1
      _ ≤ _ := by rw [h2]; linarith
  have hnum0 : 0 ≤ Real.log (M / ‖χ.LFunction c‖) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]
    have : ‖χ.LFunction c‖ ≤ M := by
      have := hbound
      -- `|L(c)| ≤ ζ(2) < 2 ≤ M`
      have hle : ‖χ.LFunction c‖ ≤ π ^ 2 / 6 := by
        rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hcre]; norm_num), LSeries]
        refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
        rw [LSeries.norm_term_eq]
        split_ifs with h0
        · simp [h0]
        · rw [hcre, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)
      have h20 : (20 : ℝ) ≤ M := by
        rw [hM, le_div_iff₀ (by norm_num)]
        have : (1:ℝ) ≤ (q : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q]
        nlinarith [abs_nonneg T]
      have hp2 : π ^ 2 < 10 := by nlinarith [Real.pi_pos]
      linarith
    linarith
  calc Real.log (M / ‖χ.LFunction c‖) / Real.log (1.95 / 1.6)
      ≤ Real.log (M / ‖χ.LFunction c‖) / 0.1978 := div_le_div_of_nonneg_left hnum0 (by norm_num) hlogR
    _ ≤ _ := div_le_div_of_nonneg_right hnum (by norm_num)

end TernaryGoldbach.Explicit


/- ===== TernaryGoldbach/Explicit/LogDerivL.lean ===== -/

/-!
# `L'/L(z, χ)` near height `T`: Landau's lemma for `L(s, χ)`

For `χ` primitive, `χ ≠ 1`, `T ∈ ℝ`, `c = 2 + iT`: `|L| ≤ B_T` on `|z − c| ≤ 10`, with
`B_T = 512 q⁹ (q + 1)(|T| + 22) e^{π(|T|+10)/2}` (`LGrowth` for `ℜz ≥ 1/4`, `LGrowthLeft` for
`ℜz ≤ 1/4`), and `|L(c)| ≥ 0.355`. Hence, for `|z − c| ≤ 5/2` (`ℜz ∈ [−1/2, 9/2]` on the line
`ℑz = T`), `|L'/L(z) − Σ_{|ρ − c| < 5} m_ρ/(z − ρ)| ≤ 4.8 log(B_T/0.355)`, and there are at most
`log(B_T/0.355)/log 2` zeros in `|ρ − c| ≤ 5`.
-/

open Complex Metric Set Filter
open scoped Real

namespace TernaryGoldbach.Explicit

/-- `B_T = 512 q⁹ (q + 1)(|T| + 22) e^{π(|T|+10)/2}`. -/
noncomputable def BT (N : ℕ) (T : ℝ) : ℝ :=
  512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * Real.exp (π * (|T| + 10) / 2)

theorem one_le_BT {N : ℕ} [NeZero N] (T : ℝ) : 512 ≤ BT N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
  have he : (1:ℝ) ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
  unfold BT
  have : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) * Real.exp (π * (|T| + 10) / 2) := by
    have h1 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by nlinarith
    have h2 : (1:ℝ) ≤ (N : ℝ) ^ 9 * ((N : ℝ) + 1) * (|T| + 22) := by nlinarith [abs_nonneg T]
    nlinarith
  nlinarith

theorem norm_L_le_BT {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {w : ℂ} (hw : w ∈ closedBall (2 + T * I) 10) :
    ‖χ.LFunction w‖ ≤ BT N T := by
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  rw [mem_closedBall, dist_eq_norm] at hw
  have hre := Complex.abs_re_le_norm (w - (2 + T * I))
  have him := Complex.abs_im_le_norm (w - (2 + T * I))
  simp only [Complex.sub_re, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
    Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, Complex.sub_im,
    Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add, add_zero] at hre him
  have hwim1 : |w.im| ≤ |T| + 10 := by
    have := abs_sub_abs_le_abs_sub w.im T; linarith [abs_sub_comm w.im T]
  have hre1 : -8 ≤ w.re := by linarith [neg_abs_le (w.re - 2)]
  have hre2 : w.re ≤ 12 := by linarith [le_abs_self (w.re - 2)]
  have he1 : Real.exp (π * |w.im| / 2) ≤ Real.exp (π * (|T| + 10) / 2) := by
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left hwim1 Real.pi_pos.le; linarith
  rcases le_total w.re (1 / 4) with h | h
  · refine (norm_LFunction_left hχ hχ1 hre1 h).trans ?_
    unfold BT
    have h1 : |w.im| + 9 ≤ |T| + 22 := by linarith
    have hA : 0 ≤ 512 * (N : ℝ) ^ 9 * ((N : ℝ) + 1) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hA) he1 (by positivity) (by positivity)
  · refine (norm_LFunction_le hχ1 (by linarith)).trans ?_
    have hwn : ‖w‖ ≤ |T| + 22 := by
      refine (Complex.norm_le_abs_re_add_abs_im w).trans ?_
      rw [abs_of_pos (by linarith : (0:ℝ) < w.re)]; linarith
    have h4 : ((N : ℝ) + 1) * ‖w‖ / w.re ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by
      rw [div_le_iff₀ (by linarith)]
      have hp : 0 ≤ 4 * ((N : ℝ) + 1) * (|T| + 22) := by positivity
      have h1 := mul_le_mul_of_nonneg_left hwn (by positivity : (0:ℝ) ≤ (N : ℝ) + 1)
      have h2 := mul_le_mul_of_nonneg_left h hp
      nlinarith
    refine h4.trans ?_
    have h9 : (1:ℝ) ≤ (N : ℝ) ^ 9 := one_le_pow₀ hN1
    have he : (1:ℝ) ≤ Real.exp (π * (|T| + 10) / 2) := Real.one_le_exp (by positivity)
    unfold BT
    have hp : 0 ≤ ((N : ℝ) + 1) * (|T| + 22) := by positivity
    calc 4 * ((N : ℝ) + 1) * (|T| + 22) = 4 * (((N : ℝ) + 1) * (|T| + 22)) := by ring
      _ ≤ 512 * (N : ℝ) ^ 9 * (((N : ℝ) + 1) * (|T| + 22)) * Real.exp (π * (|T| + 10) / 2) := by
        have : (4:ℝ) ≤ 512 * (N : ℝ) ^ 9 * Real.exp (π * (|T| + 10) / 2) := by nlinarith
        nlinarith
      _ = _ := by ring

theorem norm_LFunction_two_le {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : s.re = 2) : ‖χ.LFunction s‖ ≤ π ^ 2 / 6 := by
  rw [DirichletCharacter.LFunction_eq_LSeries χ (by rw [hs]; norm_num), LSeries]
  refine tsum_of_norm_bounded hasSum_zeta_two fun n => ?_
  rw [LSeries.norm_term_eq]
  split_ifs with h0
  · simp [h0]
  · rw [hs, Real.rpow_two]
    exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one _ _) (by positivity)

theorem norm_L_center_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (T : ℝ) :
    0.355 ≤ ‖χ.LFunction (2 + T * I)‖ := by
  have h := norm_LFunction_two_ge χ (s := 2 + T * I) (by simp)
  have hpi := Real.pi_lt_d4
  nlinarith [Real.pi_pos]

/-- **Landau for `L(s, χ)`** at `c = 2 + iT`, `R = 10`. -/
theorem logDeriv_L_near {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) {T : ℝ} {z : ℂ} (hz : z ∈ closedBall (2 + T * I) (10 / 4))
    (hLz : χ.LFunction z ≠ 0) :
    ‖logDeriv χ.LFunction z - ∑ u ∈ zerosIn χ.LFunction (2 + T * I) 10 (10 / 2),
        ((divB χ.LFunction (2 + T * I) 10 u).toNat : ℂ) / (z - u)‖ ≤
      4.8 * Real.log (BT N T / 0.355) := by
  have hc := norm_L_center_ge χ T
  have hc0 : χ.LFunction (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := one_le_BT (N := N) T
  have hcB : ‖χ.LFunction (2 + T * I)‖ < BT N T := by
    have := norm_LFunction_two_le χ (s := 2 + T * I) (by simp)
    have hpi := Real.pi_lt_d2
    nlinarith [Real.pi_pos]
  have h := landau (DirichletCharacter.differentiable_LFunction hχ1) hc0 (by norm_num : (0:ℝ) < 10)
    (fun w hw => norm_L_le_BT hχ hχ1 hw) hcB hz hLz
  refine h.trans ?_
  have hpos : 0 < BT N T / ‖χ.LFunction (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) ≤ Real.log (BT N T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  calc 48 * Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) / 10
      = 4.8 * Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) := by ring
    _ ≤ 4.8 * Real.log (BT N T / 0.355) := by gcongr

/-- **Zero count** in `|ρ − (2 + iT)| ≤ 5`: at most `log(B_T/0.355)/log 2`. -/
theorem zero_count_5 {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ.IsPrimitive)
    (hχ1 : χ ≠ 1) (T : ℝ) :
    ((∑ᶠ u, MeromorphicOn.divisor χ.LFunction (closedBall (2 + T * I) |(5 : ℝ)|) u : ℤ) : ℝ) ≤
      Real.log (BT N T / 0.355) / Real.log 2 := by
  have hc := norm_L_center_ge χ T
  have hc0 : χ.LFunction (2 + T * I) ≠ 0 := by
    intro h; rw [h, norm_zero] at hc; norm_num at hc
  have hB := one_le_BT (N := N) T
  have hf : AnalyticOnNhd ℂ χ.LFunction (closedBall (2 + T * I) |(10 : ℝ)|) := fun z _ =>
    (DirichletCharacter.differentiable_LFunction hχ1).analyticAt z
  have h := hf.sum_divisor_le (r := 5) (R := 10) (by norm_num) (by norm_num) (by linarith) hc0
    (fun w hw => norm_L_le_BT hχ hχ1 (sphere_subset_closedBall (by
      rwa [abs_of_pos (by norm_num : (0:ℝ) < 10)] at hw)))
  refine h.trans ?_
  have hpos : 0 < BT N T / ‖χ.LFunction (2 + T * I)‖ := div_pos (by linarith) (by linarith)
  have hle : Real.log (BT N T / ‖χ.LFunction (2 + T * I)‖) ≤ Real.log (BT N T / 0.355) :=
    Real.log_le_log hpos (div_le_div_of_nonneg_left (by linarith) (by norm_num) hc)
  rw [show (10:ℝ) / 5 = 2 by norm_num]
  exact div_le_div_of_nonneg_right hle (Real.log_nonneg (by norm_num))

end TernaryGoldbach.Explicit


