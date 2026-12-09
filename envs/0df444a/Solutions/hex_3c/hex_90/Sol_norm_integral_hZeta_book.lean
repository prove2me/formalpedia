-- Prove2me | solution 1 for norm_integral_hZeta_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T15:09:36.507891+00:00
-- url     : https://prove2.me/submissions/8970f6d9-edc6-440b-91ca-c54dcfd0260d

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI
import Definitions.hex_8f.hex_6e.Def_Helfgott_MellinRotate
import Definitions.hex_b9.hex_b1.Def_Helfgott_ZetaConsts
import Theorems.hex_c5.hex_ff.Thm_Helfgott_zetaF_func_eq_book
import Theorems.hex_3c.hex_f2.Thm_Helfgott_zetadatum_book
import Theorems.hex_42.hex_11.Thm_Helfgott_G_tail_uniform_book

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Topology
open Helfgott

theorem zetaF_of_ne_fact {s : ℂ} (hs : s ≠ 1) : zetaF s = (s - 1) * riemannZeta s :=
  zetaF_func_eq_book.2.2.2.2.2 s hs

theorem logB_fact : ∀ T : ℝ, Real.log (Bz T / 0.355) ≤ 2 + 37 + 2.6 * (abs (T)) :=
  zetadatum_book.1

theorem nz_strip_fact : ∀ s : ℂ, -1 < s.re → s.re < 0 → zetaF s ≠ 0 :=
  zetadatum_book.2.1

theorem ldbound_fact : ∀ y : ℝ, ‖logDeriv zetaF (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
    Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) :=
  zetadatum_book.2.2.1

theorem guniform_fact : ∀ (s : ℂ) (δ : ℝ), -1 ≤ s.re → s.re ≤ 1 →
    ‖Gr s δ 0‖ ≤ 112 * Real.exp (-(thetaD δ * (abs (s.im)))) :=
  G_tail_uniform_book.1

theorem mellin_fδ_eq (δ : ℝ) (s : ℂ) : mellin (fδ δ) s = Gr s δ 0 := by
  rw [show Gr s δ 0 = ∫ t in Ioi (0:ℝ), (t : ℂ) ^ (s - 1) *
      (((t ^ 2 * Real.exp (-t ^ 2 / 2) : ℝ) : ℂ) * cexp (2 * π * I * δ * t)) from ?_]
  · rw [mellin]
    rfl
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt (show (0:ℝ) < t from ht))
  simp only [Gr, Jr, Complex.ofReal_zero, zero_mul, mul_zero, Complex.exp_zero, mul_one]
  have e1 : (t : ℂ) ^ (s + 1) = (t : ℂ) ^ (s - 1) * (t : ℂ) ^ 2 := by
    rw [show s + 1 = (s - 1) + 2 by ring, Complex.cpow_add _ _ ht']
    norm_cast
  rw [e1]
  push_cast
  rw [Complex.exp_add]
  ring_nf

theorem zeta_ne_zero_of_zetaF_d {s : ℂ} (hs : s ≠ 1) (h : zetaF s ≠ 0) : riemannZeta s ≠ 0 := by
  intro h0; apply h; rw [zetaF_of_ne_fact hs, h0, mul_zero]

theorem logDeriv_zetaF_eq_d {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv zetaF s = 1 / (s - 1) + logDeriv riemannZeta s := by
  have hev : zetaF =ᶠ[𝓝 s] fun s => (s - 1) * riemannZeta s := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht using zetaF_of_ne_fact ht
  have hd : deriv zetaF s = 1 * riemannZeta s + (s - 1) * deriv riemannZeta s := by
    rw [hev.deriv_eq]
    exact ((hasDerivAt_id s).sub_const 1).mul (differentiableAt_riemannZeta hs).hasDerivAt |>.deriv
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.2 hs
  rw [logDeriv_apply, logDeriv_apply, hd, zetaF_of_ne_fact hs]
  field_simp

theorem norm_cpow_x_d {x : ℝ} (hx : 0 < x) (s : ℂ) : ‖(x : ℂ) ^ s‖ = x ^ s.re :=
  Complex.norm_cpow_eq_rpow_re_of_pos hx s

theorem integrable_exp_neg_abs {c : ℝ} (hc : 0 < c) :
    Integrable (fun t : ℝ => Real.exp (-(c * |t|))) := by
  set K := max 1 (2 / c ^ 2) with hK
  refine (integrable_inv_one_add_sq.const_mul K).mono' (by fun_prop) (Eventually.of_forall fun t => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (abs_nonneg t))
  have h2 : 1 + c ^ 2 * t ^ 2 / 2 ≤ Real.exp (c * |t|) := by
    have : (c * |t|) ^ 2 = c ^ 2 * t ^ 2 := by rw [mul_pow, sq_abs]
    nlinarith [mul_nonneg hc.le (abs_nonneg t)]
  have hK1 : 1 ≤ K := le_max_left _ _
  have hK2 : 2 / c ^ 2 ≤ K := le_max_right _ _
  have h3 : 1 + t ^ 2 ≤ K * (1 + c ^ 2 * t ^ 2 / 2) := by
    have : t ^ 2 ≤ K * (c ^ 2 * t ^ 2 / 2) := by
      have hc2 : 0 < c ^ 2 := by positivity
      calc t ^ 2 = (2 / c ^ 2) * (c ^ 2 * t ^ 2 / 2) := by field_simp
        _ ≤ K * (c ^ 2 * t ^ 2 / 2) := mul_le_mul_of_nonneg_right hK2 (by positivity)
    nlinarith
  rw [Real.exp_neg, inv_eq_one_div, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  nlinarith [Real.exp_pos (c * |t|)]

theorem integral_exp_neg_mul_abs {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, Real.exp (-(θ * |y|)) = 2 / θ := by
  have := integral_comp_abs (f := fun t => Real.exp (-(θ * t)))
  rw [this]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1) (r := θ) one_pos hθ
  simp only [sub_self, Real.rpow_zero, one_mul, Real.rpow_one, Real.Gamma_one, mul_one] at h
  rw [h]; ring

theorem integral_abs_mul_exp_neg_mul_abs {θ : ℝ} (hθ : 0 < θ) :
    ∫ y : ℝ, |y| * Real.exp (-(θ * |y|)) = 2 / θ ^ 2 := by
  have := integral_comp_abs (f := fun t => t * Real.exp (-(θ * t)))
  rw [this]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := θ) two_pos hθ
  have e : ∫ t in Ioi (0:ℝ), t * Real.exp (-(θ * t)) =
      ∫ t in Ioi (0:ℝ), t ^ ((2:ℝ) - 1) * Real.exp (-(θ * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    norm_num
  rw [e, h, Real.Gamma_two, Real.rpow_two]
  field_simp

theorem integrable_abs_mul_exp {θ : ℝ} (hθ : 0 < θ) :
    Integrable fun y : ℝ => |y| * Real.exp (-(θ * |y|)) := by
  refine ((integrable_exp_neg_abs (c := θ / 2) (by positivity)).const_mul (2 / θ)).mono'
    (by fun_prop) (Eventually.of_forall fun y => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have ha : θ / 2 * |y| ≤ Real.exp (θ / 2 * |y|) := by
    linarith [Real.add_one_le_exp (θ / 2 * |y|)]
  have hE : Real.exp (θ / 2 * |y|) * Real.exp (-(θ * |y|)) = Real.exp (-(θ / 2 * |y|)) := by
    rw [← Real.exp_add]; ring_nf
  calc |y| * Real.exp (-(θ * |y|)) = 2 / θ * (θ / 2 * |y| * Real.exp (-(θ * |y|))) := by
        field_simp
    _ ≤ 2 / θ * (Real.exp (θ / 2 * |y|) * Real.exp (-(θ * |y|))) := by gcongr
    _ = 2 / θ * Real.exp (-(θ / 2 * |y|)) := by rw [hE]

theorem thetaD_pos_d (δ : ℝ) : 0 < thetaD δ := by
  unfold thetaD; positivity

theorem norm_integral_hZeta_le_d (delta : ℝ) {x : ℝ} (hx : 0 < x) :
    ‖∫ y : ℝ, hZeta (fδ delta) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
      x ^ (-(1 / 2) : ℝ) * Vzc delta := by
  set θ := thetaD delta with hθ
  have hθ0 : 0 < θ := thetaD_pos_d delta
  set c₁ := 2 / Real.log 2 + 4.8 with hc₁
  have hl2 := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hc₁0 : 0 ≤ c₁ := by positivity
  have hc₁1 : 2 / 3 ≤ c₁ := by
    have : 0 ≤ 2 / Real.log 2 := by positivity
    rw [hc₁]; linarith
  set g : ℝ → ℝ := fun y => x ^ (-(1 / 2) : ℝ) * 112 * c₁ *
    (40 * Real.exp (-(θ * (abs (y)))) + 2.6 * ((abs (y)) * Real.exp (-(θ * (abs (y)))))) with hg
  have hgi : Integrable g :=
    (((integrable_exp_neg_abs hθ0).const_mul 40).add
      ((integrable_abs_mul_exp hθ0).const_mul 2.6)).const_mul _
  have hpt : ∀ y : ℝ, ‖hZeta (fδ delta) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤ g y := by
    intro y
    set s : ℂ := ((-1 / 2 : ℝ) : ℂ) + y * I with hs
    have hsre : s.re = -1 / 2 := by simp [hs]
    have hsim : s.im = y := by simp [hs]
    have hs1 : s ≠ 1 := by intro h; rw [h] at hsre; simp at hsre; norm_num at hsre
    have hz : riemannZeta s ≠ 0 :=
      zeta_ne_zero_of_zetaF_d hs1 (nz_strip_fact s (by rw [hsre]; norm_num) (by rw [hsre]; norm_num))
    rw [hZeta, norm_mul, norm_mul, norm_cpow_x_d hx, hsre, mellin_fδ_eq delta s]
    have hld : logDeriv riemannZeta s = logDeriv zetaF s - 1 / (s - 1) := by
      rw [logDeriv_zetaF_eq_d hs1 hz]; ring
    have hL := ldbound_fact y
    have hLB := logB_fact y
    have hL' : ‖logDeriv zetaF s‖ ≤ c₁ * (39 + 2.6 * (abs (y))) := by
      refine hL.trans ?_
      have e : Real.log (Bz y / 0.355) / Real.log 2 / (1 / 2) + 4.8 * Real.log (Bz y / 0.355) =
          c₁ * Real.log (Bz y / 0.355) := by rw [hc₁]; ring
      rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) hc₁0
    have hinv : ‖1 / (s - 1)‖ ≤ 2 / 3 := by
      rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.2 (sub_ne_zero.2 hs1))]
      have := Complex.abs_re_le_norm (s - 1)
      rw [Complex.sub_re, hsre] at this
      norm_num at this ⊢; linarith
    have hld' : ‖logDeriv riemannZeta s‖ ≤ c₁ * (40 + 2.6 * (abs (y))) := by
      rw [hld]; refine (norm_sub_le _ _).trans ?_
      linarith [hL', hinv, hc₁1, hc₁0, abs_nonneg y]
    have hGs := guniform_fact s delta (by rw [hsre]; norm_num) (by rw [hsre]; norm_num)
    rw [hsim] at hGs
    have hxp : 0 ≤ x ^ (-1 / 2 : ℝ) := Real.rpow_nonneg hx.le _
    have e2 : x ^ (-1 / 2 : ℝ) = x ^ (-(1 / 2) : ℝ) := by norm_num
    calc ‖logDeriv riemannZeta s‖ * (‖Gr s delta 0‖ * x ^ (-1 / 2 : ℝ))
        ≤ (c₁ * (40 + 2.6 * (abs (y)))) * (112 * Real.exp (-(θ * (abs (y)))) * x ^ (-1 / 2 : ℝ)) :=
          mul_le_mul hld' (mul_le_mul_of_nonneg_right hGs hxp) (by positivity) (by positivity)
      _ = g y := by rw [hg, e2]; ring
  refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
  rw [hg, integral_const_mul, integral_add ((integrable_exp_neg_abs hθ0).const_mul _)
    ((integrable_abs_mul_exp hθ0).const_mul _), integral_const_mul, integral_const_mul,
    integral_exp_neg_mul_abs hθ0, integral_abs_mul_exp_neg_mul_abs hθ0]
  unfold Vzc; rw [← hθ, ← hc₁]; ring

theorem solution :
    ∀ (delta : ℝ) {x : ℝ}, 0 < x →
      ‖∫ y : ℝ, hZeta (fδ delta) x (((-1 / 2 : ℝ) : ℂ) + y * I)‖ ≤
        x ^ (-(1 / 2) : ℝ) * Vzc delta := by
  intro delta x hx
  exact norm_integral_hZeta_le_d delta hx
