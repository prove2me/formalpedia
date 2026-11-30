-- Prove2me | Definitions.hex_49.hex_90.Def_FourBlockIP350_CV_G13A
-- name    : FourBlockIP350_CV_G13A
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:00.681606+00:00
-- url     : https://prove2.me/theorems/4990ec55-9125-4a56-8d00-77b8fd858446
-- title:
--   Convic minimization: cone lemma
-- statement:
--   Cone lemma (VGZC20, Lemma 1, rational-constant version). Let $m\ge 1$, $R = 1/(128m)$ and $r = R(1-1/(32768m^2))$. If $x, z\in\mathbb R^m$ satisfy $\|z\|\le 1$, $\|x\| \le R$ and $z$ lies outside the cone $x + \mathrm{cone}(x - B_r)$, then the inner product $\langle x, z\rangle$ is bounded by the shallow-cut depth used by the algorithm. This justifies the comparison cut of the fat step.
-- source:
--   Veselov, Gribanov, Zolotykh, Chirkov, A polynomial algorithm for minimizing discrete convic functions in fixed dimension, arXiv:2011.00598 (Theorem 2.9, Lemmas 1-5); used in the 4-block IP FPT algorithm

import Mathlib
import Definitions.hex_5d.hex_ab.Def_FourBlockIP350_CV_Base
section
namespace FourBlockIP350.CV.G13
open FourBlockIP350.CV
theorem num_key (M : ℝ) (hM : 1 ≤ M) :
    ((1 / (128 * M)) ^ 2 - (1 / (128 * M) * (1 - 1 / (32768 * M ^ 2))) ^ 2) *
        (1 - 4 * (1 / (128 * M)) ^ 2) ≤
      (1 / (128 * M) * (1 - 1 / (32768 * M ^ 2))) ^ 2 * (1 / (128 * M)) ^ 2 := by
  set R := 1 / (128 * M) with hRdef
  set e := 1 / (32768 * M ^ 2) with he
  have hR2 : R ^ 2 = 2 * e := by simp only [R, e]; field_simp; ring
  have he0 : 0 < e := by positivity
  have he1 : e ≤ 1 := by
    rw [he, div_le_one (by positivity)]; nlinarith
  have : (R * (1 - e)) ^ 2 * R ^ 2 - (R ^ 2 - (R * (1 - e)) ^ 2) * (1 - 4 * R ^ 2) =
      R ^ 2 * e ^ 2 * (13 - 6 * e) := by
    have h4 : R ^ 4 = (R ^ 2) ^ 2 := by ring
    nlinarith [hR2]
  nlinarith [mul_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg e)) (by linarith : (0:ℝ) ≤ 13 - 6 * e)]
theorem key_ineq (R r a p : ℝ) (hR0 : 0 < R) (hR128 : R ≤ 1 / 128) (hr0 : 0 ≤ r) (hrR : r ≤ R)
    (ha0 : 0 < a) (haR : a ≤ R) (hp2R : 2 * R < p)
    (hnum : (R ^ 2 - r ^ 2) * (1 - 4 * R ^ 2) ≤ r ^ 2 * R ^ 2) (hgt : r ^ 2 < a ^ 2) :
    (a ^ 2 - r ^ 2) * (1 - p ^ 2) ≤ r ^ 2 * (p - a) ^ 2 := by
  have hpa : R < p - a := by linarith
  have h4R : 0 ≤ 1 - 4 * R ^ 2 := by nlinarith [mul_le_mul hR128 hR128 hR0.le (by norm_num)]
  have hRr : 0 ≤ R ^ 2 - r ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 hrR) (add_nonneg hR0.le hr0)]
  have haR2 : a ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ ha0.le haR 2
  have hpR : R ^ 2 ≤ (p - a) ^ 2 := pow_le_pow_left₀ hR0.le hpa.le 2
  have hp4 : 4 * R ^ 2 ≤ p ^ 2 := by
    have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ 2 * R) hp2R.le 2
    nlinarith [this]
  have h1 : r ^ 2 * R ^ 2 ≤ r ^ 2 * (p - a) ^ 2 :=
    mul_le_mul_of_nonneg_left hpR (sq_nonneg r)
  have h2 : (a ^ 2 - r ^ 2) * (1 - p ^ 2) ≤ (R ^ 2 - r ^ 2) * (1 - 4 * R ^ 2) := by
    rcases le_or_gt (1 - p ^ 2) 0 with hq | hq
    · have h5 : (a ^ 2 - r ^ 2) * (1 - p ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) hq
      have h6 : 0 ≤ (R ^ 2 - r ^ 2) * (1 - 4 * R ^ 2) := mul_nonneg hRr h4R
      linarith
    · exact mul_le_mul (by linarith) (by linarith) hq.le hRr
  linarith
theorem cone_cut' {m : ℕ} (hm : 0 < m) (x z : EuclideanSpace ℝ (Fin m))
    (hx : ‖x‖ ≤ 1 / (128 * (m : ℝ))) (hz : ‖z‖ ≤ 1)
    (hout : ¬ ∃ w : EuclideanSpace ℝ (Fin m), ∃ t : ℝ, ‖w‖ ≤ rr m ∧ 0 ≤ t ∧ z - x = t • (x - w)) :
    inner ℝ x z ≤ ‖x‖ / (64 * (m : ℝ)) := by
  by_contra hlt
  push Not at hlt
  apply hout
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) < m := by linarith
  set R : ℝ := 1 / (128 * (m : ℝ)) with hR
  set r : ℝ := rr m with hr
  have hrdef : r = R * (1 - 1 / (32768 * (m : ℝ) ^ 2)) := rfl
  have hR0 : 0 < R := by positivity
  have he1 : 1 / (32768 * (m : ℝ) ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith
  have hr0 : 0 ≤ r := by rw [hrdef]; exact mul_nonneg hR0.le (by linarith)
  have hrR : r ≤ R := by
    rw [hrdef]; have : 0 < 1 / (32768 * (m : ℝ) ^ 2) := by positivity
    nlinarith
  have h64 : ‖x‖ / (64 * (m : ℝ)) = 2 * R * ‖x‖ := by rw [hR]; field_simp; ring
  rw [h64] at hlt
  set a := ‖x‖ with ha
  set X := inner ℝ x z with hX
  have ha0 : 0 < a := by
    rcases (norm_nonneg x).lt_or_eq with h | h
    · exact h
    · exfalso
      have h0 : a = 0 := h.symm
      have hx0 : x = 0 := norm_eq_zero.mp (by rw [← ha]; exact h0)
      rw [hX, hx0, inner_zero_left] at hlt
      have : 0 ≤ a := norm_nonneg x
      nlinarith
  set d := z - x with hd
  have hA : inner ℝ x x = a ^ 2 := by rw [ha]; exact real_inner_self_eq_norm_sq x
  have hzz : inner ℝ z z ≤ 1 := by
    rw [real_inner_self_eq_norm_sq]; nlinarith [norm_nonneg z]
  set D := inner ℝ x d with hD
  have hDX : D = X - a ^ 2 := by rw [hD, hd, inner_sub_right, hA]
  set N := inner ℝ d d with hN
  have hNX : N = inner ℝ z z - 2 * X + a ^ 2 := by
    rw [hN, hd, inner_sub_left, inner_sub_right, inner_sub_right, hA, real_inner_comm x z]; ring
  have haR : a ≤ R := hx
  have hDpos : R * a < D := by rw [hDX]; nlinarith
  have hD0 : 0 < D := lt_trans (mul_pos hR0 ha0) hDpos
  have hN0 : 0 < N := by
    rw [hN]
    rcases (real_inner_self_nonneg (x := d)).lt_or_eq with h | h
    · exact h
    · exfalso
      have : d = 0 := by
        have := (inner_self_eq_zero (𝕜 := ℝ) (x := d)).mp h.symm; exact this
      rw [hD, this, inner_zero_right] at hD0; exact lt_irrefl _ hD0
  have hkey : (a ^ 2 - r ^ 2) * N ≤ D ^ 2 := by
    rcases le_or_gt (a ^ 2) (r ^ 2) with h | h
    · nlinarith [sq_nonneg D]
    · have hN1 : N ≤ 1 - 2 * X + a ^ 2 := by rw [hNX]; linarith
      set p := X / a with hp
      have hXp : X = a * p := by rw [hp]; field_simp
      have hp2R : 2 * R < p := by
        rw [hp, lt_div_iff₀ ha0]; linarith
      have hpa : R < p - a := by linarith
      have hiden : D ^ 2 - (a ^ 2 - r ^ 2) * (1 - 2 * X + a ^ 2) =
          r ^ 2 * (p - a) ^ 2 - (a ^ 2 - r ^ 2) * (1 - p ^ 2) := by
        rw [hDX, hXp]; ring
      have hnum := num_key (m : ℝ) hM
      rw [← hR, ← hrdef] at hnum
      clear_value p X N D d a r R
      have hR128 : R ≤ 1 / 128 := by
        rw [hR, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      have hk := key_ineq R r a p hR0 hR128 hr0 hrR ha0 haR hp2R hnum h
      have h3 : (a ^ 2 - r ^ 2) * N ≤ (a ^ 2 - r ^ 2) * (1 - 2 * X + a ^ 2) :=
        mul_le_mul_of_nonneg_left hN1 (by linarith)
      linarith
  refine ⟨x - (D / N) • d, N / D, ?_, by positivity, ?_⟩
  · have hw2 : ‖x - (D / N) • d‖ ^ 2 = a ^ 2 - D ^ 2 / N := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right, hA,
        real_inner_comm x d]
      simp only [conj_trivial]
      rw [← hD, ← hN]; field_simp; ring
    have : ‖x - (D / N) • d‖ ^ 2 ≤ r ^ 2 := by
      rw [hw2]
      have : (a ^ 2 - r ^ 2) ≤ D ^ 2 / N := by rw [le_div_iff₀ hN0]; exact hkey
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr0 (by norm_num)).mp this
  · rw [sub_sub_cancel, smul_smul, div_mul_div_comm, mul_comm N D,
      div_self (mul_pos hD0 hN0).ne', one_smul]
end FourBlockIP350.CV.G13
end
namespace FourBlockIP350.CV
theorem cone_cut : type_of% @FourBlockIP350.CV.G13.cone_cut' := @FourBlockIP350.CV.G13.cone_cut'
end FourBlockIP350.CV


