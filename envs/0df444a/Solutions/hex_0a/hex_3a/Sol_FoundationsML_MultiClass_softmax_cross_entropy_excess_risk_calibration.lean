-- Prove2me | solution 1 for FoundationsML.MultiClass.softmax_cross_entropy_excess_risk_calibration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:49:37.538665+00:00
-- url     : https://prove2.me/submissions/ae5a134a-83fb-4ce2-b957-1032bc2a9355

import Mathlib

open Finset Real

theorem solution {K : ℕ} (q : Fin K → ℝ) (hq : ∀ c, 0 < q c) (hq1 : ∑ c, q c = 1) :
    let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, q c * (Real.log (∑ k, Real.exp (f k)) - f c)
    let soft : (Fin K → ℝ) → Fin K → ℝ := fun f c => Real.exp (f c) / ∑ k, Real.exp (f k)
    let fStar : Fin K → ℝ := fun c => Real.log (q c)
    (∀ f, W f - W fStar = ∑ c, q c * Real.log (q c / soft f c)) ∧
    (∀ f, ∑ c, (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2 ≤ W f - W fStar) ∧
    (∀ f, W fStar ≤ W f) ∧
    (∀ f (t m : Fin K), (∀ k, f k ≤ f t) → (∀ k, q k ≤ q m) →
      q m - q t ≤ 2 * Real.sqrt (W f - W fStar)) := by
  intro W soft fStar
  have hne : ∀ f : Fin K → ℝ, 0 < ∑ k, Real.exp (f k) := by
    intro f
    obtain ⟨c⟩ : Nonempty (Fin K) := by
      by_contra h; rw [not_nonempty_iff] at h; simp at hq1
    exact sum_pos (fun k _ => Real.exp_pos _) ⟨c, mem_univ c⟩
  have hsoft_pos : ∀ f c, 0 < soft f c := fun f c => div_pos (Real.exp_pos _) (hne f)
  have hsoft1 : ∀ f, ∑ c, soft f c = 1 := by
    intro f; simp only [soft]; rw [← sum_div, div_self (hne f).ne']
  have hlogsoft : ∀ f c, Real.log (soft f c) = f c - Real.log (∑ k, Real.exp (f k)) := by
    intro f c; simp only [soft]; rw [Real.log_div (Real.exp_pos _).ne' (hne f).ne', Real.log_exp]
  have hZstar : ∑ k, Real.exp (fStar k) = 1 := by
    simp only [fStar]; rw [← hq1]; exact sum_congr rfl fun k _ => Real.exp_log (hq k)
  have hkl : ∀ f, W f - W fStar = ∑ c, q c * Real.log (q c / soft f c) := by
    intro f
    simp only [W, hZstar, Real.log_one, zero_sub, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Real.log_div (hq c).ne' (hsoft_pos f c).ne', hlogsoft]
    simp only [fStar]; ring
  have hhel : ∀ f, ∑ c, (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2 ≤ W f - W fStar := by
    intro f
    rw [hkl]
    have hterm : ∀ c, 2 * (q c - Real.sqrt (q c) * Real.sqrt (soft f c)) ≤
        q c * Real.log (q c / soft f c) := by
      intro c
      have ha := Real.sqrt_pos.2 (hq c); have hb := Real.sqrt_pos.2 (hsoft_pos f c)
      have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
      have e1 : Real.log (q c / soft f c) = -2 * Real.log (Real.sqrt (soft f c) / Real.sqrt (q c)) := by
        rw [Real.log_div hb.ne' ha.ne', Real.log_div (hq c).ne' (hsoft_pos f c).ne',
          Real.log_sqrt (hsoft_pos f c).le, Real.log_sqrt (hq c).le]; ring
      rw [e1]
      have hqa : Real.sqrt (q c) ^ 2 = q c := Real.sq_sqrt (hq c).le
      have hid : Real.sqrt (q c) ^ 2 * (Real.sqrt (soft f c) / Real.sqrt (q c) - 1) =
          Real.sqrt (q c) * Real.sqrt (soft f c) - Real.sqrt (q c) ^ 2 := by
        field_simp
      have hm := mul_le_mul_of_nonneg_left hlog (sq_nonneg (Real.sqrt (q c)))
      rw [hid, hqa] at hm
      linarith
    calc ∑ c, (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2
        = ∑ c, 2 * (q c - Real.sqrt (q c) * Real.sqrt (soft f c)) := by
          have : ∀ c, (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2 =
              q c + soft f c - 2 * (Real.sqrt (q c) * Real.sqrt (soft f c)) := by
            intro c
            rw [sub_sq, Real.sq_sqrt (hq c).le, Real.sq_sqrt (hsoft_pos f c).le]; ring
          rw [sum_congr rfl fun c _ => this c]
          have h2 : ∀ c, 2 * (q c - Real.sqrt (q c) * Real.sqrt (soft f c)) =
              2 * q c - 2 * (Real.sqrt (q c) * Real.sqrt (soft f c)) := fun c => by ring
          have hs2 : ∑ c, 2 * q c = 2 := by rw [← mul_sum, hq1]; ring
          rw [sum_congr rfl fun c _ => h2 c, sum_sub_distrib, sum_sub_distrib, sum_add_distrib,
            hsoft1, hs2, hq1]; ring
      _ ≤ _ := sum_le_sum fun c _ => hterm c
  have hmin : ∀ f, W fStar ≤ W f := by
    intro f
    have := hhel f
    have : 0 ≤ ∑ c, (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2 :=
      sum_nonneg fun c _ => sq_nonneg _
    linarith
  refine ⟨hkl, hhel, hmin, fun f t m hft hqm => ?_⟩
  by_cases htm : t = m
  · subst htm; simp only [sub_self]; positivity
  -- pointwise bound
  set S := ∑ c, (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2
  have hS : S ≤ W f - W fStar := hhel f
  set a1 := Real.sqrt (q m); set b1 := Real.sqrt (soft f m)
  set a2 := Real.sqrt (q t); set b2 := Real.sqrt (soft f t)
  have hpair : (a1 - b1) ^ 2 + (a2 - b2) ^ 2 ≤ S := by
    have := sum_le_sum_of_subset_of_nonneg
      (f := fun c => (Real.sqrt (q c) - Real.sqrt (soft f c)) ^ 2) (subset_univ {m, t})
      (fun c _ _ => sq_nonneg _)
    rw [sum_pair (Ne.symm htm)] at this
    exact this
  have hpm_pt : soft f m ≤ soft f t := by
    simp only [soft]; exact div_le_div_of_nonneg_right (Real.exp_le_exp.2 (hft m)) (hne f).le
  have hq_sum : q m + q t ≤ 1 := by
    have := sum_le_sum_of_subset_of_nonneg (f := q) (subset_univ {m, t}) (fun c _ _ => (hq c).le)
    rw [sum_pair (Ne.symm htm)] at this; linarith
  have hp_sum : soft f m + soft f t ≤ 1 := by
    have := sum_le_sum_of_subset_of_nonneg (f := soft f) (subset_univ {m, t})
      (fun c _ _ => (hsoft_pos f c).le)
    rw [sum_pair (Ne.symm htm)] at this; linarith [hsoft1 f]
  have ha1 : a1 ^ 2 = q m := Real.sq_sqrt (hq m).le
  have hb1 : b1 ^ 2 = soft f m := Real.sq_sqrt (hsoft_pos f m).le
  have ha2 : a2 ^ 2 = q t := Real.sq_sqrt (hq t).le
  have hb2 : b2 ^ 2 = soft f t := Real.sq_sqrt (hsoft_pos f t).le
  have h0 : 0 ≤ a1 := Real.sqrt_nonneg _
  have h0' : 0 ≤ b1 := Real.sqrt_nonneg _
  have h0'' : 0 ≤ a2 := Real.sqrt_nonneg _
  have h0''' : 0 ≤ b2 := Real.sqrt_nonneg _
  -- e ≤ (q_m - p_m) + (p_t - q_t) = X u + Y v
  set X := a1 - b1; set Y := b2 - a2
  set u := a1 + b1; set v := a2 + b2
  have he : q m - q t ≤ X * u + Y * v := by
    have : X * u + Y * v = (q m - soft f m) + (soft f t - q t) := by
      simp only [X, Y, u, v]; nlinarith [ha1, hb1, ha2, hb2]
    rw [this]; linarith
  have huv : u ^ 2 + v ^ 2 ≤ 4 := by
    simp only [u, v]
    nlinarith [sq_nonneg (a1 - b1), sq_nonneg (a2 - b2)]
  have hXY : X ^ 2 + Y ^ 2 ≤ W f - W fStar := by
    simp only [X, Y]; nlinarith [hpair, hS]
  have hdiff0 : 0 ≤ q m - q t := by linarith [hqm t]
  have hsq : (q m - q t) ^ 2 ≤ 4 * (W f - W fStar) := by
    have hcs : (X * u + Y * v) ^ 2 ≤ (X ^ 2 + Y ^ 2) * (u ^ 2 + v ^ 2) := by
      nlinarith [sq_nonneg (X * v - Y * u)]
    have hXY0 : 0 ≤ X ^ 2 + Y ^ 2 := by positivity
    calc (q m - q t) ^ 2 ≤ (X * u + Y * v) ^ 2 := by
          exact pow_le_pow_left₀ hdiff0 he 2
      _ ≤ (X ^ 2 + Y ^ 2) * (u ^ 2 + v ^ 2) := hcs
      _ ≤ (X ^ 2 + Y ^ 2) * 4 := mul_le_mul_of_nonneg_left huv hXY0
      _ ≤ 4 * (W f - W fStar) := by linarith
  have hW0 : 0 ≤ W f - W fStar := by linarith [hmin f]
  calc q m - q t = Real.sqrt ((q m - q t) ^ 2) := (Real.sqrt_sq hdiff0).symm
    _ ≤ Real.sqrt (4 * (W f - W fStar)) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt (W f - W fStar) := by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
