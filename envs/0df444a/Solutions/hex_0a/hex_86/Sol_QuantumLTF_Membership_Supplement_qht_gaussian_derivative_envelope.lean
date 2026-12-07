-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_gaussian_derivative_envelope
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T09:21:15.885839+00:00
-- url     : https://prove2.me/submissions/9ae541cc-6676-42ee-991f-fb7af3c87b5e

import Mathlib
set_option autoImplicit false

theorem oscillator_gaussian_uniform_envelope {a b d : ℂ} {u L : ℝ} (hu : 0 < u)
    (ha : u ≤ a.re) (hb : ‖b‖ ≤ L) (hd : ‖d‖ ≤ L) (x : ℝ) :
    ‖Complex.exp (-(a*(x:ℂ)^2)+b*x+d)‖ ≤
      Real.exp (L+L^2/(2*u))*Real.exp (-(u/2)*x^2) := by
  have hre : (-(a*(x:ℂ)^2)+b*x+d).re = -a.re*x^2+b.re*x+d.re := by
    rw [← Complex.ofReal_pow]
    simp only [Complex.add_re,Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    ring
  have hL : 0 ≤ L := (norm_nonneg b).trans hb
  have hlinear : b.re*x ≤ L*|x| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right ((Complex.abs_re_le_norm _).trans hb) (abs_nonneg _))
  have hy : L*|x| ≤ u/2*x^2+L^2/(2*u) := by
    have H : 0 ≤ (u*|x|-L)^2 := sq_nonneg _
    have H' : (u*|x|-L)^2 = u^2*x^2-2*u*L*|x|+L^2 := by
      rw [show (u*|x|-L)^2 = u^2*(|x|)^2-2*u*L*|x|+L^2 by ring,sq_abs]
    rw [H'] at H
    apply (mul_le_mul_iff_right₀ (show 0 < 2*u by positivity)).1
    field_simp [hu.ne']
    nlinarith
  rw [Complex.norm_exp,← Real.exp_add,hre]
  apply Real.exp_le_exp.mpr
  have ham := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  have hdm := (Complex.re_le_norm _).trans hd
  linarith

theorem solution {a b d : ℂ} {u L : ℝ} (hu : 0 < u)
    (ha : u ≤ a.re) (hb : ‖b‖ ≤ L) (hd : ‖d‖ ≤ L) (k : ℕ) (x : ℝ) :
    ‖iteratedDeriv k (fun z : ℂ => Complex.exp (-(a*(x:ℂ)^2)+b*x*z+d*z^2)) 0 /
      (Real.sqrt (k.factorial:ℝ):ℂ)‖ ≤
      Real.sqrt (k.factorial:ℝ)*Real.exp (L+L^2/(2*u))*Real.exp (-(u/2)*x^2) := by
  let G (z : ℂ) := Complex.exp (-(a*(x:ℂ)^2)+b*x*z+d*z^2)
  let C := Real.exp (L+L^2/(2*u))*Real.exp (-(u/2)*x^2)
  have hc : Differentiable ℂ G := by dsimp [G]; fun_prop
  have H (z : ℂ) (hz : z ∈ Metric.sphere (0:ℂ) 1) :
      ‖G z‖ ≤ C := by
    have hz' : ‖z‖ = 1 := by simpa [Metric.mem_sphere,dist_eq_norm] using hz
    have hb' : ‖b*z‖ ≤ L := by simpa [norm_mul,hz'] using hb
    have hd' : ‖d*z^2‖ ≤ L := by simpa [norm_mul,norm_pow,hz'] using hd
    have he := oscillator_gaussian_uniform_envelope hu ha hb' hd' x
    unfold G C
    rw [show -(a*(x:ℂ)^2)+b*x*z+d*z^2 = -(a*(x:ℂ)^2)+(b*z)*x+d*z^2 by ring]
    exact he
  have hnum := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k
    (by norm_num : (0:ℝ) < 1) hc.diffContOnCl H
  simp only [one_pow,div_one] at hnum
  have hfact : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [mul_assoc (Real.sqrt (k.factorial:ℝ))]
  change ‖iteratedDeriv k G 0 / (Real.sqrt (k.factorial:ℝ):ℂ)‖ ≤ Real.sqrt (k.factorial:ℝ)*C
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hfact)).2
  calc
    _ ≤ (k.factorial:ℝ)*C := hnum
    _ = _ := by
      rw [mul_right_comm,← pow_two,Real.sq_sqrt hfact.le]
