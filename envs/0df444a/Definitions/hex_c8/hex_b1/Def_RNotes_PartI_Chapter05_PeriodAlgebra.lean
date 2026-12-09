-- Prove2me | Definitions.hex_c8.hex_b1.Def_RNotes_PartI_Chapter05_PeriodAlgebra
-- name    : RNotes_PartI_Chapter05_PeriodAlgebra
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:37:07.294143+00:00
-- url     : https://prove2.me/theorems/c8b198c2-cbde-5a91-b9e0-ee5f0795e44e
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.PeriodAlgebra
-- statement:
--   Support module `RNotes.PartI.Chapter05.PeriodAlgebra` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 4 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.PeriodAlgebra of the rnote repository at 163a232e.

import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Periodic continued fraction algebra

This file provides the algebraic machinery for periodic continued fractions,
including the dominant root selection for quadratic equations.

Key results:
1. dominant_root: The dominant root of d²-d-w=0
2. period_value: The limit value for periodic CFs
-/

namespace RNotes.PartI.Chapter05.PeriodAlgebra

/-- Square of the principal square root. -/
private lemma half_sq (z : ℂ) :
    (z^(1/2 : ℂ))^2=z := by
  rw [show (1/2 : ℂ)=((2:ℕ):ℂ)⁻¹ by norm_num]
  exact Complex.cpow_nat_inv_pow z (by decide)

/-- The principal square root has nonnegative real part. -/
theorem half_re_nonneg (z : ℂ) : 0≤(z^(1/2 : ℂ)).re := by
  by_cases hz : z=0
  · subst z
    simp
  rw [Complex.cpow_def_of_ne_zero hz,Complex.exp_re]
  have hi : (Complex.log z*(1/2:ℂ)).im=(Complex.log z).im/2 := by
    norm_num [Complex.mul_im,Complex.div_re,Complex.div_im] <;>
      simp only [div_eq_mul_inv, one_mul]
  rw [hi]
  exact mul_nonneg (Real.exp_pos _).le
    (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (by linarith [Complex.neg_pi_lt_log_im z])
      (by linarith [Complex.log_im_le_pi z]))

/-- The dominant root of d²-d-w=0. -/
theorem dominant_root (w d : ℂ)
    (hw : 0<(1+4*w).re)
    (hd : d^2-d-w=0) (hbig : ‖w‖<‖d‖^2) :
    d=(1+(1+4*w)^(1/2:ℂ))/2 := by
  let s : ℂ := (1+4*w)^(1/2:ℂ)
  let p : ℂ := (1+s)/2
  let n : ℂ := (1-s)/2
  have hs : s^2=1+4*w := half_sq _
  have hs0 : 0≤ s.re := half_re_nonneg _
  have hsr : 0<s.re := by
    by_contra! hh
    have hzero : s.re=0 := le_antisymm hh hs0
    have he := congrArg Complex.re hs
    simp [pow_two,Complex.mul_re,hzero] at he
    have hw' : 0 < 1 + 4 * w.re := by
      norm_num [Complex.add_re, Complex.mul_re] at hw
      exact hw
    have hnonpos : -(s.im * s.im) ≤ 0 :=
      neg_nonpos.mpr (mul_self_nonneg s.im)
    rw [he] at hnonpos
    exact (not_lt_of_ge hnonpos) hw'
  have hf : (d-p)*(d-n)=0 := by
    dsimp [p,n]
    linear_combination hd-(1/4:ℂ)*hs
  rcases mul_eq_zero.mp hf with hp | hn
  · exact sub_eq_zero.mp hp
  · have hdn : d=n := sub_eq_zero.mp hn
    have hprod : p*n= -w := by
      dsimp [p,n]
      linear_combination -(1/4:ℂ)*hs
    have hns : ‖n‖^2 < ‖p‖^2 := by
      rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply,Complex.normSq_apply]
      dsimp [p,n]
      norm_num [Complex.div_re,Complex.div_im,Complex.add_re,
        Complex.sub_re,Complex.add_im,Complex.sub_im]
      nlinarith [hsr]
    have hnp : ‖n‖≤‖p‖ := by
      by_contra! hh
      nlinarith [sq_nonneg (‖n‖-‖p‖),norm_nonneg n,norm_nonneg p,
        mul_pos (sub_pos.mpr hh) (show 0<‖n‖+‖p‖ by linarith [norm_nonneg p])]
    have hle : ‖n‖^2≤‖w‖ := by
      calc
        ‖n‖^2=‖n‖*‖n‖ := by ring
        _≤‖p‖*‖n‖ := mul_le_mul_of_nonneg_right hnp (norm_nonneg n)
        _=‖w‖ := by rw [← norm_mul,hprod,norm_neg]
    rw [hdn] at hbig
    linarith

/-- The limit value for periodic continued fractions. -/
theorem period_value (p₀ p₁ q₀ q₁ L w : ℂ)
    (hq₀ : q₀≠0)
    (htrace : p₀+q₁=1)
    (hdet : p₀*q₁-p₁*q₀= -w)
    (hfix : p₀*L+p₁=(q₀*L+q₁)*L)
    (hbig : ‖w‖<‖q₀*L+q₁‖^2)
    (hw : 0<(1+4*w).re) :
    L=(p₀+(1/2)*(-1+(1+4*w)^(1/2:ℂ)))/q₀ := by
  let d := q₀*L+q₁
  have hd : d^2-d-w=0 := by
    dsimp [d]
    linear_combination -q₀*hfix+(q₀*L+q₁)*htrace-hdet
  have hr := dominant_root w d hw hd hbig
  change q₀*L+q₁=(1+(1+4*w)^(1/2:ℂ))/2 at hr
  apply (eq_div_iff hq₀).2
  linear_combination hr-htrace

end RNotes.PartI.Chapter05.PeriodAlgebra


