-- Prove2me | solution 1 for Gadjev2026Hardy.lem_euler_upper
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T22:31:33.082771+00:00
-- url     : https://prove2.me/submissions/406461f8-ad4d-4653-94d2-58cb08b18f6a

import Definitions.hex_32.hex_49.Def_Gadjev2026Hardy_Defs
import Mathlib
set_option autoImplicit false

namespace Gadjev2026Hardy
open Finset Real Filter

theorem hasDerivAt_rpow_q (x r : ℝ) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => t ^ r) (r * (x ^ r / x)) x := by
  have := Real.hasDerivAt_rpow_const (x := x) (p := r) (Or.inl hx.ne')
  rwa [Real.rpow_sub_one hx.ne'] at this

/-- `F' = f` for the upper Euler bound. -/
theorem hasDerivAt_Fu (q x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => -(q * (Real.log t ^ 2 - q * Real.log t + 3 / 2 * q ^ 2) /
        (2 * t ^ (2 / q))))
      ((Real.log x ^ 2 - 2 * q * Real.log x + 2 * q ^ 2) / x ^ (1 + 2 / q)) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have hN : HasDerivAt (fun t : ℝ => q * (Real.log t ^ 2 - q * Real.log t + 3 / 2 * q ^ 2))
      (q * (2 * Real.log x * x⁻¹ - q * x⁻¹)) x := by
    have := ((hl.pow 2).sub (hl.const_mul q)).add_const (3 / 2 * q ^ 2) |>.const_mul q
    refine this.congr_deriv ?_
    simp
  have hD : HasDerivAt (fun t : ℝ => 2 * t ^ (2 / q)) (2 * ((2 / q) * (x ^ (2 / q) / x))) x :=
    (hasDerivAt_rpow_q x (2 / q) hx).const_mul 2
  have hy : 0 < x ^ (2 / q) := Real.rpow_pos_of_pos hx _
  have h := (hN.div hD (by positivity)).neg
  refine h.congr_deriv ?_
  rw [Real.rpow_add hx, Real.rpow_one]
  field_simp
  ring

/-- `f' < 0` everywhere on `(0, ∞)`, in mean value form. -/
theorem hasDerivAt_fu (q x : ℝ) (hq : 0 < q) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ => (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2) / t ^ (1 + 2 / q))
      ((2 * Real.log x - 2 * q - (1 + 2 / q) * (Real.log x ^ 2 - 2 * q * Real.log x + 2 * q ^ 2))
        / (x * x ^ (1 + 2 / q))) x := by
  have hl := Real.hasDerivAt_log hx.ne'
  have hN : HasDerivAt (fun t : ℝ => Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2)
      (2 * Real.log x * x⁻¹ - 2 * q * x⁻¹) x := by
    refine (((hl.pow 2).sub (hl.const_mul (2 * q))).add_const (2 * q ^ 2)).congr_deriv ?_
    simp
  have hD := hasDerivAt_rpow_q x (1 + 2 / q) hx
  have hy : 0 < x ^ (1 + 2 / q) := Real.rpow_pos_of_pos hx _
  refine (hN.div hD hy.ne').congr_deriv ?_
  field_simp

theorem fu_deriv_neg (q L : ℝ) (hq : 0 < q) :
    2 * L - 2 * q - (1 + 2 / q) * (L ^ 2 - 2 * q * L + 2 * q ^ 2) < 0 := by
  have key : q * (2 * L - 2 * q - (1 + 2 / q) * (L ^ 2 - 2 * q * L + 2 * q ^ 2))
      = -(q + 2) * L ^ 2 + (2 * q ^ 2 + 6 * q) * L - (2 * q ^ 3 + 6 * q ^ 2) := by
    field_simp; ring
  have hneg : -(q + 2) * L ^ 2 + (2 * q ^ 2 + 6 * q) * L - (2 * q ^ 3 + 6 * q ^ 2) < 0 := by
    have h2 : (q + 2) * (-(q + 2) * L ^ 2 + (2 * q ^ 2 + 6 * q) * L - (2 * q ^ 3 + 6 * q ^ 2))
        = -((q + 2) * L - (q ^ 2 + 3 * q)) ^ 2 - q ^ 2 * (q + 3) * (q + 1) := by ring
    have : (q + 2) * (-(q + 2) * L ^ 2 + (2 * q ^ 2 + 6 * q) * L - (2 * q ^ 3 + 6 * q ^ 2)) < 0 := by
      rw [h2]; nlinarith [sq_nonneg ((q + 2) * L - (q ^ 2 + 3 * q)), mul_pos (mul_pos hq hq) (mul_pos (by linarith) (by linarith) : (0:ℝ) < (q + 3) * (q + 1))]
    exact neg_of_mul_neg_right this (by linarith)
  rw [← key] at hneg
  exact neg_of_mul_neg_right hneg hq.le

theorem step_upper (q a : ℝ) (hq : 0 < q) (ha : 0 < a) :
    (Real.log (a + 1) ^ 2 - 2 * q * Real.log (a + 1) + 2 * q ^ 2) / (a + 1) ^ (1 + 2 / q) ≤
      -(q * (Real.log (a + 1) ^ 2 - q * Real.log (a + 1) + 3 / 2 * q ^ 2) / (2 * (a + 1) ^ (2 / q)))
        - -(q * (Real.log a ^ 2 - q * Real.log a + 3 / 2 * q ^ 2) / (2 * a ^ (2 / q))) := by
  set f := fun t : ℝ => (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2) / t ^ (1 + 2 / q) with hf
  set F := fun t : ℝ => -(q * (Real.log t ^ 2 - q * Real.log t + 3 / 2 * q ^ 2) / (2 * t ^ (2 / q)))
    with hF
  change f (a + 1) ≤ F (a + 1) - F a
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope F f (by linarith : a < a + 1)
    (fun x hx => (hasDerivAt_Fu q x hq (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_Fu q x hq (by linarith [hx.1]))
  rw [show a + 1 - a = 1 by ring, div_one] at hcs
  have hc0 : 0 < c := by linarith [hc.1]
  obtain ⟨d, hd, hds⟩ := exists_hasDerivAt_eq_slope f
    (fun x => (2 * Real.log x - 2 * q - (1 + 2 / q) * (Real.log x ^ 2 - 2 * q * Real.log x + 2 * q ^ 2))
        / (x * x ^ (1 + 2 / q))) hc.2
    (fun x hx => (hasDerivAt_fu q x hq (by linarith [hx.1])).continuousAt.continuousWithinAt)
    (fun x hx => hasDerivAt_fu q x hq (by linarith [hx.1]))
  have hd0 : 0 < d := by linarith [hd.1]
  have hneg : (2 * Real.log d - 2 * q - (1 + 2 / q) *
      (Real.log d ^ 2 - 2 * q * Real.log d + 2 * q ^ 2)) / (d * d ^ (1 + 2 / q)) < 0 :=
    div_neg_of_neg_of_pos (fu_deriv_neg q _ hq) (mul_pos hd0 (Real.rpow_pos_of_pos hd0 _))
  rw [hds] at hneg
  have : f (a + 1) - f c < 0 := by
    have hpos : 0 < a + 1 - c := by linarith [hc.2]
    by_contra h
    exact absurd hneg (not_lt.2 (div_nonneg (not_lt.1 h) hpos.le))
  linarith

theorem lem_euler_upper_arch {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ k ∈ Icc i n, (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) /
        (k : ℝ) ^ (1 + 2 / conjExp p) <
      (Real.log i ^ 2 - 2 * conjExp p * Real.log i + 2 * conjExp p ^ 2) /
          (i : ℝ) ^ (1 + 2 / conjExp p) +
        conjExp p * (Real.log i ^ 2 - conjExp p * Real.log i + 3 / 2 * conjExp p ^ 2) /
          (2 * (i : ℝ) ^ (2 / conjExp p)) := by
  set q := conjExp p with hqdef
  have hq : 0 < q := by rw [hqdef]; unfold conjExp; exact div_pos (by linarith) (by linarith)
  set f := fun t : ℝ => (Real.log t ^ 2 - 2 * q * Real.log t + 2 * q ^ 2) / t ^ (1 + 2 / q) with hf
  set F := fun t : ℝ => -(q * (Real.log t ^ 2 - q * Real.log t + 3 / 2 * q ^ 2) / (2 * t ^ (2 / q)))
    with hF
  have hsum : ∀ m, i ≤ m → ∑ k ∈ Icc i m, f k ≤ f i + F m - F i := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have := step_upper q m hq hm0
      push_cast
      change _ + f ((m : ℝ) + 1) ≤ f i + F ((m : ℝ) + 1) - F i
      have h2 : f ((m : ℝ) + 1) ≤ F ((m : ℝ) + 1) - F m := this
      linarith
  have hFn : F n < 0 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hy := Real.rpow_pos_of_pos hn0 (2 / q)
    have hquad : 0 < Real.log n ^ 2 - q * Real.log n + 3 / 2 * q ^ 2 := by
      nlinarith [sq_nonneg (Real.log n - q / 2), sq_pos_of_pos hq]
    have : 0 < q * (Real.log n ^ 2 - q * Real.log n + 3 / 2 * q ^ 2) / (2 * (n : ℝ) ^ (2 / q)) := by
      positivity
    simp only [hF]; linarith
  have h := hsum n hin
  have hFi : -F i = q * (Real.log i ^ 2 - q * Real.log i + 3 / 2 * q ^ 2) / (2 * (i : ℝ) ^ (2 / q)) := by
    simp only [hF, neg_neg]
  calc ∑ k ∈ Icc i n, f k ≤ f i + F n - F i := h
    _ < f i + -F i := by linarith
    _ = _ := by rw [hFi]

end Gadjev2026Hardy

open Finset Real Filter

open Gadjev2026Hardy in
theorem solution {p : ℝ} (hp : 2 < p) {i n : ℕ} (hi : 1 ≤ i) (hin : i ≤ n) :
    ∑ k ∈ Icc i n, (Real.log k ^ 2 - 2 * conjExp p * Real.log k + 2 * conjExp p ^ 2) /
        (k : ℝ) ^ (1 + 2 / conjExp p) <
      (Real.log i ^ 2 - 2 * conjExp p * Real.log i + 2 * conjExp p ^ 2) /
          (i : ℝ) ^ (1 + 2 / conjExp p) +
        conjExp p * (Real.log i ^ 2 - conjExp p * Real.log i + 3 / 2 * conjExp p ^ 2) /
          (2 * (i : ℝ) ^ (2 / conjExp p)) :=
  Gadjev2026Hardy.lem_euler_upper_arch hp hi hin
