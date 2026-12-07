-- Prove2me | solution 1 for Helfgott.gx_scale_le_of_le_one_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T14:32:49.299829+00:00
-- url     : https://prove2.me/submissions/0b5d7ff7-ddf1-4b6e-8d87-b273cfc9d112

import Mathlib
import Definitions.hex_f0.hex_95.Def_Helfgott_GhatY
open Real Set MeasureTheory Filter Topology
open Helfgott

noncomputable def Fs (s : ℝ) : ℝ := rexp eulerMascheroniConstant * Real.log s + 2.50637 / Real.log s


theorem exp_six_le : rexp 6 ≤ 670 := by
  have h := Real.exp_one_lt_d9
  have e : rexp 6 = rexp 1 ^ 6 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc rexp 1 ^ 6 ≤ 2.7182818286 ^ 6 := by gcongr
    _ ≤ 670 := by norm_num


theorem one_half_le_exp_gamma : 1.5 ≤ rexp eulerMascheroniConstant := by
  have h := Real.add_one_le_exp eulerMascheroniConstant
  have := Real.one_half_lt_eulerMascheroniConstant
  linarith


theorem Fs_hasDerivAt {s : ℝ} (hs : 1 < s) :
    HasDerivAt Fs (rexp eulerMascheroniConstant / s - 2.50637 / (s * Real.log s ^ 2)) s := by
  have hs0 : s ≠ 0 := by linarith
  have hl : Real.log s ≠ 0 := (Real.log_pos hs).ne'
  have h1 := Real.hasDerivAt_log hs0
  unfold Fs
  refine ((h1.const_mul (rexp eulerMascheroniConstant)).add
    ((hasDerivAt_const s (2.50637 : ℝ)).div h1 hl)).congr_deriv ?_
  field_simp
  ring


theorem Fs_monotoneOn : MonotoneOn Fs (Ici 6) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 6) ?_ ?_ ?_
  · intro s hs
    exact (Fs_hasDerivAt (by linarith [hs.out])).continuousAt.continuousWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    exact (Fs_hasDerivAt (by linarith [hs.out])).differentiableAt.differentiableWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    have hs6 : 6 < s := hs
    rw [(Fs_hasDerivAt (by linarith)).deriv]
    have hl : 1.79 ≤ Real.log s := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      have : rexp 1.79 ≤ 6 := by
        have h := Real.exp_bound' (x := 0.79) (by norm_num) (by norm_num) (n := 6) (by norm_num)
        norm_num [Finset.sum_range_succ, Nat.factorial] at h
        have e : rexp 1.79 = rexp 1 * rexp 0.79 := by rw [← Real.exp_add]; norm_num
        rw [e]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 0.79]
      linarith
    have hs0 : 0 < s := by linarith
    have hg := one_half_le_exp_gamma
    rw [sub_nonneg, div_le_div_iff₀ (by positivity) hs0]
    have : 2.50637 ≤ rexp eulerMascheroniConstant * Real.log s ^ 2 := by nlinarith
    nlinarith


theorem Fs_ge {s : ℝ} (hs : 1 < s) : 3.8 ≤ Fs s := by
  unfold Fs
  set t := Real.log s
  have ht : 0 < t := Real.log_pos hs
  have hc := one_half_le_exp_gamma
  have h1 : 3.8 * t ≤ 1.5 * t ^ 2 + 2.50637 := by nlinarith [sq_nonneg (t - 1.2667)]
  have h2 : (rexp eulerMascheroniConstant * t + 2.50637 / t) * t =
      rexp eulerMascheroniConstant * t ^ 2 + 2.50637 := by field_simp
  refine le_of_mul_le_mul_right ?_ ht
  rw [h2]; nlinarith


theorem Fr_eq_Fs (r : ℝ) : Fr r = Fs (Real.log r) := rfl


theorem Fr_monotoneOn : MonotoneOn Fr (Ici 670) := by
  intro a ha b hb hab
  have ha0 : 0 < a := by linarith [ha.out]
  have h6 : ∀ r ∈ Ici (670 : ℝ), (6 : ℝ) ≤ Real.log r := fun r hr => by
    rw [Real.le_log_iff_exp_le (by linarith [hr.out])]; exact exp_six_le.trans hr
  rw [Fr_eq_Fs, Fr_eq_Fs]
  exact Fs_monotoneOn (h6 a ha) (h6 b hb) (Real.log_le_log ha0 hab)


theorem Fr_pos {r : ℝ} (hr : 670 ≤ r) : 0 < Fr r := by
  have h6 : (6 : ℝ) ≤ Real.log r := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact exp_six_le.trans hr
  rw [Fr_eq_Fs]; linarith [Fs_ge (s := Real.log r) (by linarith)]


theorem R_le_R {z z' t t' : ℝ} (ht' : 1 ≤ 4 * t') (htt : t' ≤ t)
    (hb : 1 < 9 * z ^ (1 / 3 : ℝ) / (2.004 * t))
    (hbb : 9 * z ^ (1 / 3 : ℝ) / (2.004 * t) ≤ 9 * z' ^ (1 / 3 : ℝ) / (2.004 * t')) :
    R z' t' ≤ R z t := by
  unfold R
  have ht0 : 0 < t' := by linarith
  have hu := Real.log_le_log (by linarith) (show 4 * t' ≤ 4 * t by linarith)
  have hu0 : 0 ≤ Real.log (4 * t') := Real.log_nonneg ht'
  have hv0 : 0 < Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * t)) := Real.log_pos hb
  have hv := Real.log_le_log (by linarith) hbb
  have hq : Real.log (4 * t') / (2 * Real.log (9 * z' ^ (1 / 3 : ℝ) / (2.004 * t'))) ≤
      Real.log (4 * t) / (2 * Real.log (9 * z ^ (1 / 3 : ℝ) / (2.004 * t))) := by
    apply div_le_div₀ (hu0.trans hu) hu (by positivity) (by linarith)
  have hq0 : 0 ≤ Real.log (4 * t') / (2 * Real.log (9 * z' ^ (1 / 3 : ℝ) / (2.004 * t'))) :=
    div_nonneg hu0 (by linarith)
  have := Real.log_le_log (by linarith) (add_le_add_right hq 1)
  linarith



theorem R_nonneg {x t : ℝ} (ht1 : 1 ≤ t) (ht : t ≤ x ^ (1 / 3 : ℝ) / 3) : 0 ≤ R x t := by
  unfold R
  have h4 : 0 < Real.log (4 * t) := Real.log_pos (by linarith)
  have hb : 1 < 9 * x ^ (1 / 3 : ℝ) / (2.004 * t) := by
    rw [one_lt_div (by positivity)]; linarith
  have hl : 0 < Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)) := Real.log_pos hb
  have : 0 ≤ Real.log (1 + Real.log (4 * t) / (2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))) :=
    Real.log_nonneg (by
      have := div_pos h4 (by positivity : (0:ℝ) < 2 * Real.log (9 * x ^ (1 / 3 : ℝ) / (2.004 * t)))
      linarith)
  linarith



theorem Lg_monotoneOn : MonotoneOn Lg (Ici 1340) := by
  intro a ha b hb hab
  have ha' : (670 : ℝ) ≤ a / 2 := by linarith [ha.out]
  have hb' : (670 : ℝ) ≤ b / 2 := by linarith [hb.out]
  have hF := Fr_monotoneOn (show a / 2 ∈ Ici (670 : ℝ) from ha')
    (show b / 2 ∈ Ici (670 : ℝ) from hb') (by linarith)
  have hFa := Fr_pos ha'
  have hl := Real.log_le_log (by linarith [ha.out]) hab
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith [ha.out])
  unfold Lg
  have : Fr (a / 2) * (13 / 4 * Real.log a + 7.82) ≤ Fr (b / 2) * (13 / 4 * Real.log b + 7.82) :=
    mul_le_mul hF (by linarith) (by positivity) (by linarith)
  linarith



theorem solution {y n w : ℝ} (hy : 0 < y) (hw : 0 < w) (hw1 : w ≤ 1)
    (hn : 670 ≤ w * n) (hny : n ≤ y ^ (1 / 3 : ℝ) / 6) :
    gx (w * y) (w * n) ≤ gx y n / w := by
  have hn0 : 0 < n := by nlinarith
  have hn670 : 670 ≤ n := by nlinarith
  have hw13 : w ≤ w ^ (1 / 3 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hw hw1 (show (1 / 3 : ℝ) ≤ 1 by norm_num)
  have hY : 0 < y ^ (1 / 3 : ℝ) := by positivity
  have hwy : (w * y) ^ (1 / 3 : ℝ) = w ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) :=
    Real.mul_rpow hw.le hy.le
  -- `R`
  have hR : R (w * y) (2 * (w * n)) ≤ R y (2 * n) := by
    refine R_le_R (by nlinarith) (by nlinarith) ?_ ?_
    · rw [one_lt_div (by positivity)]; nlinarith
    · rw [hwy, div_le_div_iff₀ (by positivity) (by positivity)]
      have : y ^ (1 / 3 : ℝ) * (2.004 * (2 * (w * n))) ≤
          w ^ (1 / 3 : ℝ) * y ^ (1 / 3 : ℝ) * (2.004 * (2 * n)) := by
        have := mul_le_mul_of_nonneg_left hw13 (by positivity : (0:ℝ) ≤ y ^ (1 / 3 : ℝ) * 4.008 * n)
        nlinarith
      nlinarith
  have hR0 : 0 ≤ R (w * y) (2 * (w * n)) := R_nonneg (by nlinarith) (by
    rw [hwy]
    have := mul_le_mul_of_nonneg_left hw13 (by positivity : (0:ℝ) ≤ y ^ (1 / 3 : ℝ))
    nlinarith)
  have hl : Real.log (2 * (w * n)) ≤ Real.log (2 * n) := Real.log_le_log (by nlinarith) (by nlinarith)
  have hl0 : 0 ≤ Real.log (2 * (w * n)) := Real.log_nonneg (by nlinarith)
  have hF : Fr (w * n) ≤ Fr n :=
    Fr_monotoneOn (show w * n ∈ Ici (670 : ℝ) from hn) (show n ∈ Ici (670 : ℝ) from hn670) (by nlinarith)
  have hF0 := Fr_pos hn
  have hnum : (R (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) + 0.8764) * √(Fr (w * n)) + 2.511 ≤
      (R y (2 * n) * Real.log (2 * n) + 0.8764) * √(Fr n) + 2.511 := by
    have h1 : R (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) ≤ R y (2 * n) * Real.log (2 * n) :=
      mul_le_mul hR hl hl0 (hR0.trans hR)
    have h2 := Real.sqrt_le_sqrt hF
    have := mul_le_mul (add_le_add_right h1 0.8764) h2 (Real.sqrt_nonneg _) (by
      have := mul_nonneg (hR0.trans hR) (hl0.trans hl); linarith)
    linarith
  have hnum0 : 0 ≤ (R y (2 * n) * Real.log (2 * n) + 0.8764) * √(Fr n) + 2.511 := by
    have := mul_nonneg (hR0.trans hR) (hl0.trans hl); positivity
  have hsq : √(2 * (w * n)) = √w * √(2 * n) := by
    rw [show 2 * (w * n) = w * (2 * n) by ring, Real.sqrt_mul hw.le]
  have hsw : w ≤ √w := by
    rw [Real.le_sqrt hw.le hw.le]; nlinarith
  have hA : ((R (w * y) (2 * (w * n)) * Real.log (2 * (w * n)) + 0.8764) * √(Fr (w * n)) + 2.511) /
      √(2 * (w * n)) ≤ ((R y (2 * n) * Real.log (2 * n) + 0.8764) * √(Fr n) + 2.511) / √(2 * n) / w := by
    rw [div_div, hsq]
    calc _ ≤ ((R y (2 * n) * Real.log (2 * n) + 0.8764) * √(Fr n) + 2.511) / (√w * √(2 * n)) :=
          div_le_div_of_nonneg_right hnum (by positivity)
      _ ≤ _ := by
          apply div_le_div_of_nonneg_left hnum0 (by positivity)
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right hsw (Real.sqrt_nonneg _)
  have hL : Lg (2 * (w * n)) / (w * n) ≤ Lg (2 * n) / n / w := by
    rw [div_div, mul_comm n w]
    exact div_le_div_of_nonneg_right (Lg_monotoneOn (show 2 * (w * n) ∈ Ici (1340 : ℝ) by
      simp only [mem_Ici]; linarith) (show 2 * n ∈ Ici (1340 : ℝ) by simp only [mem_Ici]; linarith)
      (by nlinarith)) (by positivity)
  have hC : 3.8 * (w * y) ^ (-1 / 6 : ℝ) ≤ 3.8 * y ^ (-1 / 6 : ℝ) / w := by
    have h1 : w ^ (-1 / 6 : ℝ) ≤ w⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hw hw1 (by norm_num)
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0:ℝ) ≤ 3.8 * y ^ (-1 / 6 : ℝ))
    calc 3.8 * (w * y) ^ (-1 / 6 : ℝ) = 3.8 * y ^ (-1 / 6 : ℝ) * w ^ (-1 / 6 : ℝ) := by
          rw [Real.mul_rpow hw.le hy.le]; ring
      _ ≤ 3.8 * y ^ (-1 / 6 : ℝ) * w⁻¹ := this
      _ = 3.8 * y ^ (-1 / 6 : ℝ) / w := by ring
  have e : gx y n / w = ((R y (2 * n) * Real.log (2 * n) + 0.8764) * √(Fr n) + 2.511) / √(2 * n) / w +
      Lg (2 * n) / n / w + 3.8 * y ^ (-1 / 6 : ℝ) / w := by unfold gx; ring
  rw [e]
  unfold gx
  linarith


