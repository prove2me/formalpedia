-- Prove2me | solution 1 for FoundationsML.MultiClass.decoupled_exponential_formulation_calibration
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:46:04.763589+00:00
-- url     : https://prove2.me/submissions/d117efa7-509f-42b8-b585-8d699e29a1fa

import Mathlib

open Finset Real

theorem solution {K : ℕ} (q : Fin K → ℝ) (hq : ∀ c, 0 < q c) (hq1 : ∑ c, q c = 1) :
    let W : (Fin K → ℝ) → ℝ := fun f => ∑ c, (Real.exp (f c) - q c * f c)
    let fStar : Fin K → ℝ := fun c => Real.log (q c)
    (∀ f, W f - W fStar =
      ∑ c, q c * (Real.exp (f c - fStar c) - 1 - (f c - fStar c))) ∧
    (∀ f, ∑ c, (Real.sqrt (Real.exp (f c)) - Real.sqrt (q c)) ^ 2 ≤ W f - W fStar) ∧
    (∀ f, W fStar ≤ W f) ∧
    (∀ f, (∀ g, W f ≤ W g) → f = fStar) ∧
    (∀ f, (∀ g, W f ≤ W g) → ∀ i j, q i < q j → f i < f j) ∧
    (∀ f (t m : Fin K), (∀ k, f k ≤ f t) → (∀ k, q k ≤ q m) →
      q m - q t ≤ 2 * Real.sqrt (W f - W fStar)) := by
  intro W fStar
  have hexpS : ∀ c, Real.exp (fStar c) = q c := fun c => Real.exp_log (hq c)
  have hid : ∀ f, W f - W fStar =
      ∑ c, q c * (Real.exp (f c - fStar c) - 1 - (f c - fStar c)) := by
    intro f
    simp only [W, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [Real.exp_sub, hexpS]
    field_simp [(hq c).ne']
    ring
  have hhel : ∀ f, ∑ c, (Real.sqrt (Real.exp (f c)) - Real.sqrt (q c)) ^ 2 ≤ W f - W fStar := by
    intro f
    simp only [W, ← sum_sub_distrib]
    refine sum_le_sum fun c _ => ?_
    set a := Real.sqrt (q c); set b := Real.sqrt (Real.exp (f c))
    have ha : 0 < a := Real.sqrt_pos.2 (hq c)
    have hb : 0 < b := Real.sqrt_pos.2 (Real.exp_pos _)
    have ha2 : a ^ 2 = q c := Real.sq_sqrt (hq c).le
    have hb2 : b ^ 2 = Real.exp (f c) := Real.sq_sqrt (Real.exp_pos _).le
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha)
    have e1 : f c - fStar c = 2 * Real.log (b / a) := by
      rw [Real.log_div hb.ne' ha.ne']
      simp only [b, a, fStar]
      rw [Real.log_sqrt (Real.exp_pos _).le, Real.log_sqrt (hq c).le, Real.log_exp]; ring
    have hid2 : a ^ 2 * (b / a - 1) = a * b - a ^ 2 := by field_simp
    have hm := mul_le_mul_of_nonneg_left hlog (sq_nonneg a)
    rw [hid2] at hm
    have : q c * f c = q c * fStar c + q c * (2 * Real.log (b / a)) := by rw [← e1]; ring
    have hS : Real.exp (fStar c) = q c := hexpS c
    rw [ha2] at hm
    have hsq : (b - a) ^ 2 = Real.exp (f c) + q c - 2 * (a * b) := by
      rw [sub_sq, hb2, ha2]; ring
    rw [hsq, hS, this]
    linarith
  have hmin : ∀ f, W fStar ≤ W f := by
    intro f
    have := hhel f
    have : 0 ≤ ∑ c, (Real.sqrt (Real.exp (f c)) - Real.sqrt (q c)) ^ 2 :=
      sum_nonneg fun c _ => sq_nonneg _
    linarith
  have huniq : ∀ f, (∀ g, W f ≤ W g) → f = fStar := by
    intro f hf
    have h0 : W f - W fStar ≤ 0 := by linarith [hf fStar]
    have hS := (hhel f).trans h0
    have hz := (sum_eq_zero_iff_of_nonneg (fun c _ => sq_nonneg
      (Real.sqrt (Real.exp (f c)) - Real.sqrt (q c)))).1
      (le_antisymm hS (sum_nonneg fun c _ => sq_nonneg _))
    funext c
    have hc := hz c (mem_univ c)
    have : Real.sqrt (Real.exp (f c)) = Real.sqrt (q c) := by
      have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hc; linarith
    have h2 : Real.exp (f c) = q c := by
      have := congrArg (· ^ 2) this
      simpa [Real.sq_sqrt (Real.exp_pos _).le, Real.sq_sqrt (hq c).le] using this
    simp only [fStar]; rw [← h2, Real.log_exp]
  refine ⟨hid, hhel, hmin, huniq, fun f hf i j hij => ?_, fun f t m hft hqm => ?_⟩
  · rw [huniq f hf]; exact Real.log_lt_log (hq i) hij
  by_cases htm : t = m
  · subst htm; simp only [sub_self]; positivity
  set D := W f - W fStar
  set am := Real.sqrt (q m); set at' := Real.sqrt (q t)
  set bm := Real.sqrt (Real.exp (f m)); set bt := Real.sqrt (Real.exp (f t))
  have hpair : (bm - am) ^ 2 + (bt - at') ^ 2 ≤ D := by
    have := sum_le_sum_of_subset_of_nonneg
      (f := fun c => (Real.sqrt (Real.exp (f c)) - Real.sqrt (q c)) ^ 2) (subset_univ {m, t})
      (fun c _ _ => sq_nonneg _)
    rw [sum_pair (Ne.symm htm)] at this
    exact this.trans (hhel f)
  have hbt : bm ≤ bt := Real.sqrt_le_sqrt (Real.exp_le_exp.2 (hft m))
  have hq_sum : q m + q t ≤ 1 := by
    have := sum_le_sum_of_subset_of_nonneg (f := q) (subset_univ {m, t}) (fun c _ _ => (hq c).le)
    rw [sum_pair (Ne.symm htm)] at this; linarith
  have ham2 : am ^ 2 = q m := Real.sq_sqrt (hq m).le
  have hat2 : at' ^ 2 = q t := Real.sq_sqrt (hq t).le
  have ham0 : 0 ≤ am := Real.sqrt_nonneg _
  have hat0 : 0 ≤ at' := Real.sqrt_nonneg _
  have hdiff0 : 0 ≤ q m - q t := by linarith [hqm t]
  have hD0 : 0 ≤ D := by linarith [hmin f]
  -- a_m - a_t ≤ (a_m - b_m) + (b_t - a_t), so (a_m - a_t)^2 ≤ 2 D when a_m ≥ a_t
  have hamt : at' ≤ am := Real.sqrt_le_sqrt (hqm t)
  have hsq1 : (am - at') ^ 2 ≤ 2 * D := by
    have h1 : am - at' ≤ (am - bm) + (bt - at') := by linarith
    have h2 : 0 ≤ am - at' := by linarith
    nlinarith [sq_nonneg ((am - bm) - (bt - at'))]
  have hsum2 : (am + at') ^ 2 ≤ 2 := by nlinarith [sq_nonneg (am - at')]
  have hsq : (q m - q t) ^ 2 ≤ 4 * D := by
    have : q m - q t = (am - at') * (am + at') := by rw [← ham2, ← hat2]; ring
    rw [this, mul_pow]
    nlinarith [sq_nonneg (am - at'), sq_nonneg (am + at')]
  calc q m - q t = Real.sqrt ((q m - q t) ^ 2) := (Real.sqrt_sq hdiff0).symm
    _ ≤ Real.sqrt (4 * D) := Real.sqrt_le_sqrt hsq
    _ = 2 * Real.sqrt D := by
        rw [Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
