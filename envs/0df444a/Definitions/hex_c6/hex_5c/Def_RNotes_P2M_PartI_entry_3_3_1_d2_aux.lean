-- Prove2me | Definitions.hex_c6.hex_5c.Def_RNotes_P2M_PartI_entry_3_3_1_d2_aux
-- name    : RNotes_P2M_PartI_entry_3_3_1_d2_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-11T20:37:19.502556+00:00
-- url     : https://prove2.me/theorems/c65c6bdc-554f-517b-a84a-6adaf18a7689
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_3_3_1_d2_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_3_3_1_d2_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_3_3_1_d2_aux of the rnote repository at f810ff7f026e32b56f9960d07109ffda1a941ea0.

import Definitions.hex_b6.hex_e7.Def_RNotes_P2M_PartI_entry_3_3_1_d1
import Definitions.hex_e5.hex_d0.Def_RNotes_P2M_PartI_entry_3_3_1_c2_aux
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-! Auxiliary lemmas for Entry 3.3.1(d2) (real cube form).

The cleared complex identity and its ω-twists, whose product gives the cube
identity behind the real statement. -/
namespace RamanujanLostNotebook.PartI

noncomputable section

/-- The cubic continued fraction is real at a real point of `(0,1)`. -/
lemma d2_ch03Cubic_im_zero {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    (ch03Cubic (s : ℂ)).im = 0 := by
  have hn : ‖(s : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0]
    exact hs1
  have h3 : (s : ℂ) ^ 3 = ((s ^ 3 : ℝ) : ℂ) := by push_cast; ring
  rw [ch03Cubic_eq (s : ℂ) hn, h3,
    H_eq_real_of_pos (pow_pos hs0 3) (pow_lt_one₀ hs0.le hs1 (by norm_num)),
    ← Complex.ofReal_mul, Complex.ofReal_im]

/-- D2-1: the cleared form of the d1 identity. -/
lemma d2_cleared (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 + 4 * ch03Cubic x ^ 3 - 3 * ch03Cubic x) * x * eulerF (x^9)^3 =
      ch03Cubic x * eulerF x ^ 3 := by
  have hd1 := (entry_3_3_1_d1 x hx hx0).2.2.2.2.2
  have hGne : ch03Cubic x ≠ 0 := (entry_3_3_1_d1 x hx hx0).1
  have hEne : x * eulerF (x^9)^3 ≠ 0 := (entry_3_3_1_d1 x hx hx0).2.2.1
  have hV : 1 / ch03Cubic x + 4 * ch03Cubic x ^ 2 =
      (1 + 4 * ch03Cubic x ^ 3) / ch03Cubic x := by
    field_simp [hGne]
  have h := hd1
  rw [hV, div_eq_iff hGne] at h
  have hdiv : eulerF x ^ 3 / (x * eulerF (x^9)^3) * (x * eulerF (x^9)^3) =
      eulerF x ^ 3 :=
    div_mul_cancel₀ _ hEne
  linear_combination (x * eulerF (x^9)^3) * h + ch03Cubic x * hdiv

/-- D2-2, first twist. -/
lemma d2_twist1 (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega * ch03Cubic x) * x * eulerF (x^9)^3 =
      ch03Cubic x * eulerF (e331c2_omega*x) ^ 3 := by
  have hωx : ‖e331c2_omega*x‖ < 1 := by
    rw [norm_mul, e331c2_omega_norm, one_mul]; exact hx
  have h := d2_cleared (e331c2_omega*x) hωx (mul_ne_zero e331c2_omega_ne hx0)
  rw [e331c2_hC2 x hx] at h
  have hω9 : e331c2_omega^9 = 1 := by
    rw [show e331c2_omega^9 = (e331c2_omega^3)^3 by ring, e331c2_omega_pow3, one_pow]
  rw [show (e331c2_omega*x)^9 = x^9 by rw [mul_pow, hω9, one_mul]] at h
  have hω3 : (e331c2_omega * ch03Cubic x)^3 = ch03Cubic x^3 := by
    rw [mul_pow, e331c2_omega_pow3, one_mul]
  rw [hω3] at h
  have h' : e331c2_omega *
      ((1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega * ch03Cubic x) * x * eulerF (x^9)^3)
      = e331c2_omega * (ch03Cubic x * eulerF (e331c2_omega*x) ^ 3) := by
    linear_combination h
  exact mul_left_cancel₀ e331c2_omega_ne h'

/-- D2-2, second twist. -/
lemma d2_twist2 (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    (1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega^2 * ch03Cubic x) * x * eulerF (x^9)^3 =
      ch03Cubic x * eulerF (e331c2_omega^2*x) ^ 3 := by
  have hω2norm : ‖e331c2_omega^2‖ = 1 := by
    rw [norm_pow, e331c2_omega_norm]; norm_num
  have hω2x : ‖e331c2_omega^2*x‖ < 1 := by
    rw [norm_mul, hω2norm, one_mul]; exact hx
  have hωx : ‖e331c2_omega*x‖ < 1 := by
    rw [norm_mul, e331c2_omega_norm, one_mul]; exact hx
  have hc2 : ch03Cubic (e331c2_omega^2*x) = e331c2_omega^2 * ch03Cubic x := by
    rw [show e331c2_omega^2*x = e331c2_omega*(e331c2_omega*x) by ring,
      e331c2_hC2 (e331c2_omega*x) hωx, e331c2_hC2 x hx]; ring
  have h := d2_cleared (e331c2_omega^2*x) hω2x
    (mul_ne_zero (pow_ne_zero 2 e331c2_omega_ne) hx0)
  rw [hc2] at h
  have hω2pow9 : (e331c2_omega^2)^9 = 1 := by
    rw [← pow_mul, show 2*9 = 18 by norm_num,
      show e331c2_omega^18 = (e331c2_omega^3)^6 by ring, e331c2_omega_pow3, one_pow]
  rw [show (e331c2_omega^2*x)^9 = x^9 by rw [mul_pow, hω2pow9, one_mul]] at h
  have hω3 : (e331c2_omega^2 * ch03Cubic x)^3 = ch03Cubic x^3 := by
    rw [mul_pow, show (e331c2_omega^2)^3 = 1 by
      rw [← pow_mul, show 2*3 = 6 by norm_num,
        show e331c2_omega^6 = (e331c2_omega^3)^2 by ring, e331c2_omega_pow3, one_pow],
      one_mul]
  rw [hω3] at h
  have h' : e331c2_omega^2 *
      ((1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega^2 * ch03Cubic x) * x * eulerF (x^9)^3)
      = e331c2_omega^2 * (ch03Cubic x * eulerF (e331c2_omega^2*x) ^ 3) := by
    linear_combination h
  exact mul_left_cancel₀ (pow_ne_zero 2 e331c2_omega_ne) h'

/-- D2-3: the product of the three factors. -/
lemma d2_product (x : ℂ) :
    (1 + 4 * ch03Cubic x ^ 3 - 3 * ch03Cubic x) *
      (1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega * ch03Cubic x) *
      (1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega^2 * ch03Cubic x) =
    (1 + 4 * ch03Cubic x ^ 3)^3 - 27 * ch03Cubic x ^ 3 := by
  linear_combination (-3 * ch03Cubic x * (1 + 4 * ch03Cubic x ^ 3)^2 +
      9 * ch03Cubic x^2 * (1 + 4 * ch03Cubic x ^ 3) * e331c2_omega) *
      e331c2_omega_sq_add - 27 * ch03Cubic x^3 * e331c2_omega_pow3

/-- D2-4: the cube core. -/
lemma d2_cube_core (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ((1 + 4 * ch03Cubic x ^ 3)^3 - 27 * ch03Cubic x ^ 3) * x^3 * eulerF (x^9)^12 =
      ch03Cubic x ^ 3 * eulerF (x^3)^12 := by
  have h1 := d2_cleared x hx hx0
  have h2 := d2_twist1 x hx hx0
  have h3 := d2_twist2 x hx hx0
  have hprod := d2_product x
  have hC4 := e331c2_hC4gen x hx
  have h12 : ((1 + 4 * ch03Cubic x ^ 3 - 3 * ch03Cubic x) *
      (1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega * ch03Cubic x)) *
      (x * eulerF (x^9)^3)^2 =
      (ch03Cubic x * eulerF x^3) * (ch03Cubic x * eulerF (e331c2_omega*x)^3) := by
    linear_combination h1 *
        ((1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega * ch03Cubic x) * (x * eulerF (x^9)^3))
      + h2 * (ch03Cubic x * eulerF x^3)
  have h123 : ((1 + 4 * ch03Cubic x ^ 3 - 3 * ch03Cubic x) *
      (1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega * ch03Cubic x) *
      (1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega^2 * ch03Cubic x)) *
      (x * eulerF (x^9)^3)^3 =
      (ch03Cubic x * eulerF x^3) * (ch03Cubic x * eulerF (e331c2_omega*x)^3) *
        (ch03Cubic x * eulerF (e331c2_omega^2*x)^3) := by
    linear_combination h12 *
        ((1 + 4 * ch03Cubic x ^ 3 - 3 * e331c2_omega^2 * ch03Cubic x) * (x * eulerF (x^9)^3))
      + h3 * ((ch03Cubic x * eulerF x^3) * (ch03Cubic x * eulerF (e331c2_omega*x)^3))
  have hmul : ((1 + 4 * ch03Cubic x ^ 3)^3 - 27 * ch03Cubic x ^ 3) *
      (x * eulerF (x^9)^3)^3 =
      ch03Cubic x ^ 3 * (eulerF x * eulerF (e331c2_omega*x) *
        eulerF (e331c2_omega^2*x))^3 := by
    rw [hprod] at h123
    linear_combination h123
  have hC4cube : (eulerF x * eulerF (e331c2_omega*x) *
      eulerF (e331c2_omega^2*x))^3 * eulerF (x^9)^3 = eulerF (x^3)^12 := by
    have hcube := congrArg (fun t : ℂ => t^3) hC4
    linear_combination hcube
  have hfinal : ((1 + 4 * ch03Cubic x ^ 3)^3 - 27 * ch03Cubic x ^ 3) *
      x^3 * eulerF (x^9)^12 = ch03Cubic x ^ 3 * eulerF (x^3)^12 := by
    linear_combination (eulerF (x^9)^3) * hmul + (ch03Cubic x^3) * hC4cube
  exact hfinal

/-- D2-5: the cleared real identity. -/
lemma d2_W (x : ℂ) (hx : ‖x‖ < 1) (hx0 : x ≠ 0) :
    ((1/ch03Cubic x + 4*ch03Cubic x^2)^3 - 27) * x^3 * eulerF (x^9)^12 =
      eulerF (x^3)^12 := by
  have hGne : ch03Cubic x ≠ 0 := (entry_3_3_1_d1 x hx hx0).1
  have h := d2_cube_core x hx hx0
  have hG3ne : ch03Cubic x^3 ≠ 0 := pow_ne_zero 3 hGne
  have hWcube : ((1 + 4 * ch03Cubic x ^ 3)^3 - 27 * ch03Cubic x ^ 3) /
      ch03Cubic x ^ 3 = (1/ch03Cubic x + 4*ch03Cubic x^2)^3 - 27 := by
    field_simp [hGne]
  rw [← hWcube]
  have h' : ((1 + 4 * ch03Cubic x ^ 3)^3 - 27 * ch03Cubic x ^ 3) /
      ch03Cubic x ^ 3 * (x^3 * eulerF (x^9)^12) = eulerF (x^3)^12 := by
    rw [div_mul_eq_mul_div, div_eq_iff hG3ne]
    linear_combination h
  linear_combination h'

end
end RamanujanLostNotebook.PartI


