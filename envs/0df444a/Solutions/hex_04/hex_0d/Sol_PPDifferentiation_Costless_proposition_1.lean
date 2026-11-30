-- Prove2me | solution 1 for PPDifferentiation.Costless.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @vebis
-- created : 2026-10-20T19:03:34.247149+00:00
-- url     : https://prove2.me/submissions/01f99999-e7fc-4d06-9506-7dec27496e32

import Mathlib
import Definitions.hex_5b.hex_f5.Def_PPDifferentiation_Costless_Setting

set_option autoImplicit false
open MeasureTheory PPDifferentiation.Costless

lemma ppd_ramp_dec (k m : ℝ) (hk : 0 ≤ k) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    ∫ x in (0:ℝ)..1, max 0 (k * (m - x)) = k * m ^ 2 / 2 := by
  have hc : Continuous fun x : ℝ => max 0 (k * (m - x)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0:ℝ)..m, max 0 (k * (m - x)) = ∫ x in (0:ℝ)..m, k * (m - x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h0] at hx
    simp only
    exact max_eq_right (mul_nonneg hk (by linarith [hx.2]))
  have e2 : ∫ x in m..1, max 0 (k * (m - x)) = ∫ x in m..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h1] at hx
    simp only
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hk (by linarith [hx.1]))
  rw [e1, e2]
  have : ∫ x in (0:ℝ)..m, k * (m - x) = k * m ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => k * (m * x - x ^ 2 / 2))
      (f' := fun x => k * (m - x))]
    · ring
    · intro x _
      have := (((hasDerivAt_id x).const_mul m).sub ((hasDerivAt_pow 2 x).div_const 2)).const_mul k
      exact this.congr_deriv (by simp)
    · exact (by fun_prop : Continuous fun x : ℝ => k * (m - x)).intervalIntegrable _ _
  rw [this]; simp

lemma ppd_ramp_inc (k m : ℝ) (hk : 0 ≤ k) (h0 : 0 ≤ m) (h1 : m ≤ 1) :
    ∫ x in (0:ℝ)..1, max 0 (k * (x - m)) = k * (1 - m) ^ 2 / 2 := by
  have hc : Continuous fun x : ℝ => max 0 (k * (x - m)) := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := m)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
  have e1 : ∫ x in (0:ℝ)..m, max 0 (k * (x - m)) = ∫ x in (0:ℝ)..m, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h0] at hx
    simp only
    exact max_eq_left (mul_nonpos_of_nonneg_of_nonpos hk (by linarith [hx.2]))
  have e2 : ∫ x in m..1, max 0 (k * (x - m)) = ∫ x in m..1, k * (x - m) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le h1] at hx
    simp only
    exact max_eq_right (mul_nonneg hk (by linarith [hx.1]))
  rw [e1, e2]
  have : ∫ x in m..1, k * (x - m) = k * (1 - m) ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => k * (x ^ 2 / 2 - m * x))
      (f' := fun x => k * (x - m))]
    · ring
    · intro x _
      have := (((hasDerivAt_pow 2 x).div_const 2).sub ((hasDerivAt_id x).const_mul m)).const_mul k
      exact this.congr_deriv (by simp)
    · exact (by fun_prop : Continuous fun x : ℝ => k * (x - m)).intervalIntegrable _ _
  rw [this]; simp

lemma ppd_adv_eq (t xi xj x : ℝ) : adv t xi xj x = t * (xi - xj) * (2 * x - xi - xj) := by
  unfold adv; ring

lemma ppd_profPP_left (t : ℝ) (ht : 0 < t) (xA xB : ℝ) (hAB : xA ≤ xB)
    (h0 : 0 ≤ xA + xB) (h2 : xA + xB ≤ 2) :
    profPP t xA xB = t * (xB - xA) * (xA + xB)^2 / 4 := by
  have e : ∀ x, adv t xA xB x = (2 * t * (xB - xA)) * ((xA + xB) / 2 - x) := by
    intro x; rw [ppd_adv_eq]; ring
  unfold profPP
  simp_rw [e]
  rw [ppd_ramp_dec _ _ (by nlinarith) (by linarith) (by linarith)]
  ring

lemma ppd_profPP_right (t : ℝ) (ht : 0 < t) (xA xB : ℝ) (hAB : xA ≤ xB)
    (h0 : 0 ≤ xA + xB) (h2 : xA + xB ≤ 2) :
    profPP t xB xA = t * (xB - xA) * (2 - xA - xB)^2 / 4 := by
  have e : ∀ x, adv t xB xA x = (2 * t * (xB - xA)) * (x - (xA + xB) / 2) := by
    intro x; rw [ppd_adv_eq]; ring
  unfold profPP
  simp_rw [e]
  rw [ppd_ramp_inc _ _ (by nlinarith) (by linarith) (by linarith)]
  ring

/-- clamp to `[0,1]` -/
noncomputable def ppdCl (c : ℝ) : ℝ := max 0 (min 1 c)

lemma ppdCl_nonneg (c : ℝ) : 0 ≤ ppdCl c := le_max_left _ _

lemma ppdCl_le_one (c : ℝ) : ppdCl c ≤ 1 := by
  unfold ppdCl; exact max_le zero_le_one (min_le_left _ _)

lemma ppdCl_of_mem (c : ℝ) (h0 : 0 ≤ c) (h1 : c ≤ 1) : ppdCl c = c := by
  unfold ppdCl; rw [min_eq_right h1, max_eq_right h0]

lemma ppdCl_of_le0 (c : ℝ) (h : c ≤ 0) : ppdCl c = 0 := by
  unfold ppdCl; exact max_eq_left ((min_le_right _ _).trans h)

lemma ppdCl_of_ge1 (c : ℝ) (h : 1 ≤ c) : ppdCl c = 1 := by
  unfold ppdCl; rw [min_eq_left h]; exact max_eq_right zero_le_one

lemma ppdCl_le_c (c : ℝ) (h : 0 < c) : ppdCl c ≤ c := by
  unfold ppdCl; exact max_le h.le (min_le_right _ _)

lemma ppdCl_pos (c : ℝ) (h : 0 < ppdCl c) : 0 < c := by
  by_contra hc
  push_neg at hc
  have := ppdCl_of_le0 c hc
  linarith

lemma ppdCl_lt_one (c : ℝ) (h : ppdCl c < 1) : c < 1 := by
  by_contra hc
  push_neg at hc
  have := ppdCl_of_ge1 c hc
  linarith

lemma ppdCl_one_sub (c : ℝ) : ppdCl (1 - c) = 1 - ppdCl c := by
  rcases le_total c 0 with h | h
  · rw [ppdCl_of_le0 c h, ppdCl_of_ge1 (1 - c) (by linarith)]; norm_num
  · rcases le_total c 1 with h' | h'
    · rw [ppdCl_of_mem c h h', ppdCl_of_mem (1 - c) (by linarith) (by linarith)]
    · rw [ppdCl_of_ge1 c h', ppdCl_of_le0 (1 - c) (by linarith)]; norm_num

lemma ppd_vol_Iio (c : ℝ) : (volume (Set.Iio c ∩ Set.Icc (0:ℝ) 1)).toReal = ppdCl c := by
  rcases le_or_gt c 0 with h | h
  · have : Set.Iio c ∩ Set.Icc (0:ℝ) 1 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_empty_iff_false,
        iff_false]
      rintro ⟨h1, h2, _⟩; linarith
    rw [this, ppdCl_of_le0 c h]; simp
  · rcases le_or_gt c 1 with h' | h'
    · have : Set.Iio c ∩ Set.Icc (0:ℝ) 1 = Set.Ico 0 c := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
        constructor
        · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
        · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith⟩
      rw [this, Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), ppdCl_of_mem c h.le h']
      ring
    · have : Set.Iio c ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc]
        constructor
        · rintro ⟨_, h2⟩; exact h2
        · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, h2⟩
      rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), ppdCl_of_ge1 c h'.le]
      ring

lemma ppd_vol_Ioi (c : ℝ) : (volume (Set.Ioi c ∩ Set.Icc (0:ℝ) 1)).toReal = ppdCl (1 - c) := by
  rcases lt_or_ge c 0 with h | h
  · have : Set.Ioi c ∩ Set.Icc (0:ℝ) 1 = Set.Icc 0 1 := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc]
      constructor
      · rintro ⟨_, h2⟩; exact h2
      · rintro ⟨h1, h2⟩; exact ⟨by linarith, h1, h2⟩
    rw [this, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num), ppdCl_of_ge1 (1 - c) (by linarith)]
    ring
  · rcases lt_or_ge c 1 with h' | h'
    · have : Set.Ioi c ∩ Set.Icc (0:ℝ) 1 = Set.Ioc c 1 := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, _, h3⟩; exact ⟨h1, h3⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith, h2⟩
      rw [this, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith),
        ppdCl_of_mem (1 - c) (by linarith) (by linarith)]
    · have : Set.Ioi c ∩ Set.Icc (0:ℝ) 1 = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Icc, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, _, h3⟩; linarith
      rw [this, ppdCl_of_le0 (1 - c) (by linarith)]; simp

lemma ppd_set_dec (k m p : ℝ) (hk : 0 < k) : {x : ℝ | p < k * (m - x)} = Set.Iio (m - p / k) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Iio]
  have : p / k < m - x ↔ p < (m - x) * k := div_lt_iff₀ hk
  constructor
  · intro h
    have h2 : p / k < m - x := this.2 (by linarith [mul_comm k (m - x)])
    linarith
  · intro h
    have h2 := this.1 (by linarith : p / k < m - x)
    linarith [mul_comm k (m - x)]

lemma ppd_set_inc (k m p : ℝ) (hk : 0 < k) : {x : ℝ | p < k * (x - m)} = Set.Ioi (m + p / k) := by
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_Ioi]
  have : p / k < x - m ↔ p < (x - m) * k := div_lt_iff₀ hk
  constructor
  · intro h
    have h2 : p / k < x - m := this.2 (by linarith [mul_comm k (x - m)])
    linarith
  · intro h
    have h2 := this.1 (by linarith : p / k < x - m)
    linarith [mul_comm k (x - m)]

lemma ppd_tie_null (k : ℝ) (hk : k ≠ 0) (f : ℝ → ℝ) (hf : ∀ x y, f x = f y → x = y) (d : ℝ) :
    volume ({x : ℝ | d = k * f x} ∩ Set.Icc (0:ℝ) 1) = 0 := by
  apply Set.Subsingleton.measure_zero
  intro x hx y hy
  have h1 : d = k * f x := hx.1
  have h2 : d = k * f y := hy.1
  exact hf x y (mul_left_cancel₀ hk (h1.symm.trans h2))

lemma ppd_adv_left (t xi xj k m : ℝ) (hk : k = 2 * t * (xj - xi)) (hm : m = (xi + xj) / 2) (x : ℝ) :
    adv t xi xj x = k * (m - x) := by
  rw [ppd_adv_eq, hk, hm]; ring

lemma ppd_adv_right (t xi xj k m : ℝ) (hk : k = 2 * t * (xi - xj)) (hm : m = (xi + xj) / 2) (x : ℝ) :
    adv t xi xj x = k * (x - m) := by
  rw [ppd_adv_eq, hk, hm]; ring

lemma ppd_leadShare_left (t xi xj p k m : ℝ) (ht : 0 < t) (h : xi < xj)
    (hk : k = 2 * t * (xj - xi)) (hm : m = (xi + xj) / 2) :
    leadShare t xi xj p = ppdCl (m - p / k) := by
  have hk0 : 0 < k := by rw [hk]; nlinarith
  unfold leadShare
  simp only [ppd_adv_left t xi xj k m hk hm]
  rw [ppd_set_dec k m p hk0, ppd_vol_Iio]

lemma ppd_leadShare_right (t xi xj p k m : ℝ) (ht : 0 < t) (h : xj < xi)
    (hk : k = 2 * t * (xi - xj)) (hm : m = (xi + xj) / 2) :
    leadShare t xi xj p = ppdCl ((1 - m) - p / k) := by
  have hk0 : 0 < k := by rw [hk]; nlinarith
  unfold leadShare
  simp only [ppd_adv_right t xi xj k m hk hm]
  rw [ppd_set_inc k m p hk0, ppd_vol_Ioi]
  congr 1; ring

lemma ppd_uShare_left (t xi xj pi pj k m : ℝ) (ht : 0 < t) (h : xi < xj)
    (hk : k = 2 * t * (xj - xi)) (hm : m = (xi + xj) / 2) :
    uShare t xi xj pi pj = ppdCl ((m + pj / k) - pi / k) := by
  have hk0 : 0 < k := by rw [hk]; nlinarith
  unfold uShare
  simp only [ppd_adv_left t xi xj k m hk hm]
  have e : {x : ℝ | pi - pj = k * (m - x)} ∩ Set.Icc (0:ℝ) 1 ⊆ {x : ℝ | pi - pj = k * (m - x)} :=
    Set.inter_subset_left
  rw [ppd_tie_null k hk0.ne' (fun x => m - x) (fun x y hxy => by simpa using hxy), ppd_set_dec k m _ hk0,
    ppd_vol_Iio]
  simp only [ENNReal.toReal_zero, zero_div, add_zero]
  congr 1; ring

lemma ppd_uShare_right (t xi xj pi pj k m : ℝ) (ht : 0 < t) (h : xj < xi)
    (hk : k = 2 * t * (xi - xj)) (hm : m = (xi + xj) / 2) :
    uShare t xi xj pi pj = ppdCl (((1 - m) + pj / k) - pi / k) := by
  have hk0 : 0 < k := by rw [hk]; nlinarith
  unfold uShare
  simp only [ppd_adv_right t xi xj k m hk hm]
  rw [ppd_tie_null k hk0.ne' (fun x => x - m) (fun x y hxy => by simpa using hxy), ppd_set_inc k m _ hk0,
    ppd_vol_Ioi]
  simp only [ENNReal.toReal_zero, zero_div, add_zero]
  congr 1; ring

lemma ppd_leadProf_left (t xi xj p k m : ℝ) (ht : 0 < t) (h : xi < xj)
    (hk : k = 2 * t * (xj - xi)) (hm : m = (xi + xj) / 2) :
    leadProf t xi xj p = p * ppdCl (m - p / k) := by
  unfold leadProf; rw [ppd_leadShare_left t xi xj p k m ht h hk hm]

lemma ppd_leadProf_right (t xi xj p k m : ℝ) (ht : 0 < t) (h : xj < xi)
    (hk : k = 2 * t * (xi - xj)) (hm : m = (xi + xj) / 2) :
    leadProf t xi xj p = p * ppdCl ((1 - m) - p / k) := by
  unfold leadProf; rw [ppd_leadShare_right t xi xj p k m ht h hk hm]

lemma ppd_uProf_left (t xi xj pi pj k m : ℝ) (ht : 0 < t) (h : xi < xj)
    (hk : k = 2 * t * (xj - xi)) (hm : m = (xi + xj) / 2) :
    uProf t xi xj pi pj = pi * ppdCl ((m + pj / k) - pi / k) := by
  unfold uProf; rw [ppd_uShare_left t xi xj pi pj k m ht h hk hm]

lemma ppd_uProf_right (t xi xj pi pj k m : ℝ) (ht : 0 < t) (h : xj < xi)
    (hk : k = 2 * t * (xi - xj)) (hm : m = (xi + xj) / 2) :
    uProf t xi xj pi pj = pi * ppdCl (((1 - m) + pj / k) - pi / k) := by
  unfold uProf; rw [ppd_uShare_right t xi xj pi pj k m ht h hk hm]

/-- price bound -/
lemma ppd_G1 (k M : ℝ) (hk : 0 < k) (q : ℝ) : q * ppdCl (M - q / k) ≤ k * M ^ 2 / 4 := by
  obtain ⟨u, rfl⟩ : ∃ u, q = k * u := ⟨q / k, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hk.ne']
  have hM : 0 ≤ k * M ^ 2 / 4 := by positivity
  rcases le_or_gt u 0 with h | h
  · have : k * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le h
    nlinarith [ppdCl_nonneg (M - u)]
  · have hku : 0 < k * u := mul_pos hk h
    rcases le_or_gt (M - u) 0 with h2 | h2
    · rw [ppdCl_of_le0 _ h2]; linarith
    · have := ppdCl_le_c _ h2
      have h3 : k * u * ppdCl (M - u) ≤ k * u * (M - u) := mul_le_mul_of_nonneg_left this hku.le
      nlinarith [mul_nonneg hk.le (sq_nonneg (M / 2 - u))]

lemma ppd_G1_attain (k M : ℝ) (hk : 0 < k) (h0 : 0 ≤ M) (h2 : M ≤ 2) :
    (k * M / 2) * ppdCl (M - (k * M / 2) / k) = k * M ^ 2 / 4 := by
  have : M - (k * M / 2) / k = M / 2 := by field_simp; ring
  rw [this, ppdCl_of_mem _ (by linarith) (by linarith)]; ring

lemma ppd_G2 (k M q : ℝ) (hk : 0 < k) (hM : M ≠ 0) (h : k * M ^ 2 / 4 ≤ q * ppdCl (M - q / k)) :
    q = k * M / 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, q = k * u := ⟨q / k, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hk.ne'] at h
  have hM2 : 0 < k * M ^ 2 / 4 := by positivity
  have hku : 0 < k * u := by
    by_contra hc
    push_neg at hc
    nlinarith [ppdCl_nonneg (M - u)]
  have hu : 0 < u := by
    by_contra hc
    push_neg at hc
    nlinarith
  have hcl : 0 < ppdCl (M - u) := by
    by_contra hc
    push_neg at hc
    nlinarith [ppdCl_nonneg (M - u)]
  have h2 := ppdCl_le_c _ (ppdCl_pos _ hcl)
  have h3 : k * u * ppdCl (M - u) ≤ k * u * (M - u) := mul_le_mul_of_nonneg_left h2 hku.le
  have h4 : k * (M / 2 - u) ^ 2 ≤ 0 := by nlinarith
  have h5 : (M / 2 - u) ^ 2 ≤ 0 := by
    by_contra hc; push_neg at hc; nlinarith [mul_pos hk hc]
  have h6 : M / 2 - u = 0 := by nlinarith [sq_nonneg (M / 2 - u)]
  have : u = M / 2 := by linarith
  rw [this]; ring

lemma ppd_uniform_prices (t : ℝ) (ht : 0 < t) (xA xB : ℝ) (hAB : xA < xB)
    (hlo : -2 < xA + xB) (hhi : xA + xB < 4) :
    IsPriceNE t xA xB (t * (xB - xA) * (2 + xA + xB) / 3) (t * (xB - xA) * (4 - xA - xB) / 3) ∧
    uProf t xA xB (t * (xB - xA) * (2 + xA + xB) / 3) (t * (xB - xA) * (4 - xA - xB) / 3) =
      t * (xB - xA) * (2 + xA + xB)^2 / 18 ∧
    uProf t xB xA (t * (xB - xA) * (4 - xA - xB) / 3) (t * (xB - xA) * (2 + xA + xB) / 3) =
      t * (xB - xA) * (4 - xA - xB)^2 / 18 := by
  have hd : 0 < xB - xA := by linarith
  have hk0 : 0 < 2 * t * (xB - xA) := by positivity
  set k : ℝ := 2 * t * (xB - xA) with hk
  set m : ℝ := (xA + xB) / 2 with hm
  have hk' : k = 2 * t * (xB - xA) := hk
  have hm' : m = (xA + xB) / 2 := hm
  have hm2 : m = (xB + xA) / 2 := by rw [hm']; ring
  set pA : ℝ := t * (xB - xA) * (2 + xA + xB) / 3 with hpA
  set pB : ℝ := t * (xB - xA) * (4 - xA - xB) / 3 with hpB
  have eA : ∀ q r, uProf t xA xB q r = q * ppdCl ((m + r / k) - q / k) := fun q r =>
    ppd_uProf_left t xA xB q r k m ht hAB hk' hm'
  have eB : ∀ q r, uProf t xB xA q r = q * ppdCl (((1 - m) + r / k) - q / k) := fun q r =>
    ppd_uProf_right t xB xA q r k m ht hAB hk' hm2
  have MA : m + pB / k = (xA + xB + 2) / 3 := by
    rw [hpB, hm', hk']; field_simp; ring
  have MB : (1 - m) + pA / k = (4 - xA - xB) / 3 := by
    rw [hpA, hm', hk']; field_simp; ring
  have pA' : pA = k * ((xA + xB + 2) / 3) / 2 := by rw [hpA, hk']; ring
  have pB' : pB = k * ((4 - xA - xB) / 3) / 2 := by rw [hpB, hk']; ring
  have vA : uProf t xA xB pA pB = k * ((xA + xB + 2) / 3) ^ 2 / 4 := by
    rw [eA, MA, pA']
    exact ppd_G1_attain k _ hk0 (by linarith) (by linarith)
  have vB : uProf t xB xA pB pA = k * ((4 - xA - xB) / 3) ^ 2 / 4 := by
    rw [eB, MB, pB']
    exact ppd_G1_attain k _ hk0 (by linarith) (by linarith)
  refine ⟨⟨fun q => ?_, fun q => ?_⟩, ?_, ?_⟩
  · rw [vA, eA q, MA]; exact ppd_G1 k _ hk0 q
  · rw [vB, eB q, MB]; exact ppd_G1 k _ hk0 q
  · rw [vA, hk']; ring
  · rw [vB, hk']; ring
lemma ppd_opt_core (F : ℝ → ℝ) (k M : ℝ) (hk : 0 < k) (hF : ∀ q, F q = q * ppdCl (M - q / k))
    (h0 : 0 ≤ M) (h2 : M ≤ 2) :
    (∀ q, F q ≤ F (k * M / 2)) ∧ F (k * M / 2) = k * M ^ 2 / 4 ∧
      (M ≠ 0 → ∀ p, (∀ q, F q ≤ F p) → p = k * M / 2) := by
  have hatt : F (k * M / 2) = k * M ^ 2 / 4 := by
    rw [hF]; exact ppd_G1_attain k M hk h0 h2
  refine ⟨fun q => ?_, hatt, fun hM p hp => ?_⟩
  · rw [hatt, hF]; exact ppd_G1 k M hk q
  · apply ppd_G2 k M p hk hM
    have := hp (k * M / 2)
    rw [hatt, hF p] at this
    exact this

lemma ppd_follow_left (t xi xj k m M : ℝ) (ht : 0 < t) (h : xi < xj)
    (hk : k = 2 * t * (xj - xi)) (hm : m = (xi + xj) / 2) (hM : M = m)
    (h0 : 0 ≤ M) (h2 : M ≤ 2) :
    followProf t xi xj (k * M / 2) = k * (1 - M / 2) ^ 2 / 2 := by
  have hk0 : 0 < k := by rw [hk]; nlinarith
  unfold followProf
  have e : ∀ x, k * M / 2 - adv t xi xj x = k * (x - M / 2) := by
    intro x; rw [ppd_adv_left t xi xj k m hk hm, hM]; ring
  simp_rw [e]
  exact ppd_ramp_inc k (M / 2) hk0.le (by linarith) (by linarith)

lemma ppd_follow_right (t xi xj k m M : ℝ) (ht : 0 < t) (h : xj < xi)
    (hk : k = 2 * t * (xi - xj)) (hm : m = (xi + xj) / 2) (hM : M = 1 - m)
    (h0 : 0 ≤ M) (h2 : M ≤ 2) :
    followProf t xi xj (k * M / 2) = k * (1 - M / 2) ^ 2 / 2 := by
  have hk0 : 0 < k := by rw [hk]; nlinarith
  unfold followProf
  have e : ∀ x, k * M / 2 - adv t xi xj x = k * ((1 - M / 2) - x) := by
    intro x; rw [ppd_adv_right t xi xj k m hk hm, hM]; ring
  simp_rw [e]
  exact ppd_ramp_dec k (1 - M / 2) hk0.le (by linarith) (by linarith)

lemma ppdCl_pos_of (c : ℝ) (h : 0 < c) : 0 < ppdCl c := by
  unfold ppdCl; exact lt_max_of_lt_right (lt_min one_pos h)

lemma ppdCl_lt_one_of (c : ℝ) (h : c < 1) : ppdCl c < 1 := by
  unfold ppdCl; exact max_lt zero_lt_one (lt_of_le_of_lt (min_le_right _ _) h)

lemma ppd_BR (k M p : ℝ) (hk : 0 < k)
    (hp : ∀ q, q * ppdCl (M - q / k) ≤ p * ppdCl (M - p / k))
    (hpos : 0 < p * ppdCl (M - p / k)) (hlt : ppdCl (M - p / k) < 1) : p = k * M / 2 := by
  obtain ⟨u, rfl⟩ : ∃ u, p = k * u := ⟨p / k, by field_simp⟩
  rw [mul_div_cancel_left₀ _ hk.ne'] at hp hpos hlt
  have hcl_nn := ppdCl_nonneg (M - u)
  have hu : 0 < u := by
    by_contra h
    push_neg at h
    have h1 : k * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk.le h
    have := mul_nonpos_of_nonpos_of_nonneg h1 hcl_nn
    linarith
  have hclpos : 0 < ppdCl (M - u) := by
    by_contra h
    have h0 : ppdCl (M - u) = 0 := le_antisymm (not_lt.1 h) hcl_nn
    rw [h0] at hpos; simp at hpos
  have hc0 := ppdCl_pos _ hclpos
  have hc1 := ppdCl_lt_one _ hlt
  have hcl : ppdCl (M - u) = M - u := ppdCl_of_mem _ hc0.le hc1.le
  rw [hcl] at hp
  rcases le_or_gt M 2 with hM2 | hM2
  · have h1 := hp (k * M / 2)
    rw [ppd_G1_attain k M hk (by linarith) hM2] at h1
    have h5 : k * (M / 2 - u) ^ 2 ≤ 0 := by nlinarith
    have h5' : (M / 2 - u) ^ 2 ≤ 0 := by
      by_contra hc; push_neg at hc; nlinarith [mul_pos hk hc]
    have h6 : M / 2 - u = 0 := by nlinarith [sq_nonneg (M / 2 - u)]
    have : u = M / 2 := by linarith
    rw [this]; ring
  · exfalso
    have h1 := hp (k * (M - 1))
    have e : M - k * (M - 1) / k = 1 := by field_simp; ring
    rw [e, ppdCl_of_ge1 1 le_rfl] at h1
    have hu1 : 0 < u - 1 := by linarith
    have hu2 : 0 < u - (M - 1) := by linarith
    nlinarith [mul_pos hk (mul_pos hu1 hu2)]

lemma ppd_NE_eq (t xA xB pA pB : ℝ) (ht : 0 < t) (hAB : xA < xB) (h0 : 0 < xA + xB)
    (h2 : xA + xB < 2) (hNE : IsPriceNE t xA xB pA pB) :
    pA = t * (xB - xA) * (2 + xA + xB) / 3 ∧ pB = t * (xB - xA) * (4 - xA - xB) / 3 := by
  have hd : 0 < xB - xA := by linarith
  have hk0 : 0 < 2 * t * (xB - xA) := by positivity
  set k : ℝ := 2 * t * (xB - xA) with hk
  set m : ℝ := (xA + xB) / 2 with hm
  have hk' : k = 2 * t * (xB - xA) := hk
  have hm' : m = (xA + xB) / 2 := hm
  have hm2 : m = (xB + xA) / 2 := by rw [hm']; ring
  have hm0 : 0 < m := by rw [hm']; linarith
  have hm1 : m < 1 := by rw [hm']; linarith
  obtain ⟨hA, hB⟩ := hNE
  obtain ⟨MA, hMA⟩ : ∃ MA, MA = m + pB / k := ⟨_, rfl⟩
  obtain ⟨MB, hMB⟩ : ∃ MB, MB = (1 - m) + pA / k := ⟨_, rfl⟩
  have eA : ∀ q, uProf t xA xB q pB = q * ppdCl (MA - q / k) := fun q => by
    rw [ppd_uProf_left t xA xB q pB k m ht hAB hk' hm', hMA]
  have eB : ∀ q, uProf t xB xA q pA = q * ppdCl (MB - q / k) := fun q => by
    rw [ppd_uProf_right t xB xA q pA k m ht hAB hk' hm2, hMB]
  have hA' : ∀ q, q * ppdCl (MA - q / k) ≤ pA * ppdCl (MA - pA / k) := fun q => by
    have := hA q; rwa [eA, eA] at this
  have hB' : ∀ q, q * ppdCl (MB - q / k) ≤ pB * ppdCl (MB - pB / k) := fun q => by
    have := hB q; rwa [eB, eB] at this
  have hshare : ppdCl (MB - pB / k) = 1 - ppdCl (MA - pA / k) := by
    rw [← ppdCl_one_sub]; congr 1; rw [hMA, hMB]; ring
  have A0 : 0 ≤ pA * ppdCl (MA - pA / k) := by have := hA' 0; simpa using this
  have B0 : 0 ≤ pB * ppdCl (MB - pB / k) := by have := hB' 0; simpa using this
  have hpA : pA = k * (pA / k) := by field_simp
  have hpB : pB = k * (pB / k) := by field_simp
  -- MA > 0
  have hMApos : 0 < MA := by
    by_contra hneg
    push_neg at hneg
    have hpBneg : pB < 0 := by
      have : pB / k < 0 := by rw [hMA] at hneg; linarith
      nlinarith
    have haB : ppdCl (MB - pB / k) ≤ 0 := by
      by_contra hc
      push_neg at hc
      nlinarith [mul_neg_of_neg_of_pos hpBneg hc]
    have haB0 : ppdCl (MB - pB / k) = 0 := le_antisymm haB (ppdCl_nonneg _)
    have haA1 : ppdCl (MA - pA / k) = 1 := by rw [haB0] at hshare; linarith
    have hc1 : 1 ≤ MA - pA / k := by
      by_contra hc
      push_neg at hc
      have := ppdCl_lt_one_of _ hc
      linarith
    have : pA < 0 := by
      have h3 : pA / k ≤ MA - 1 := by linarith
      have h4 : pA / k < 0 := by linarith
      nlinarith
    rw [haA1] at A0
    linarith
  -- A earns a positive profit
  have hApos : 0 < pA * ppdCl (MA - pA / k) := by
    have h1 := hA' (k * MA / 2)
    have e : MA - (k * MA / 2) / k = MA / 2 := by field_simp; ring
    rw [e] at h1
    have : 0 < k * MA / 2 * ppdCl (MA / 2) := mul_pos (by positivity) (ppdCl_pos_of _ (by linarith))
    linarith
  have hpApos : 0 < pA := by
    by_contra hc
    push_neg at hc
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (ppdCl_nonneg (MA - pA / k))]
  have haApos : 0 < ppdCl (MA - pA / k) := by
    by_contra hc
    have h0' : ppdCl (MA - pA / k) = 0 := le_antisymm (not_lt.1 hc) (ppdCl_nonneg _)
    rw [h0'] at hApos; simp at hApos
  have hMBpos : 0 < MB := by
    rw [hMB]; have : 0 < pA / k := by positivity
    linarith
  have hBpos : 0 < pB * ppdCl (MB - pB / k) := by
    have h1 := hB' (k * MB / 2)
    have e : MB - (k * MB / 2) / k = MB / 2 := by field_simp; ring
    rw [e] at h1
    have : 0 < k * MB / 2 * ppdCl (MB / 2) := mul_pos (by positivity) (ppdCl_pos_of _ (by linarith))
    linarith
  have haBpos : 0 < ppdCl (MB - pB / k) := by
    by_contra hc
    have h0' : ppdCl (MB - pB / k) = 0 := le_antisymm (not_lt.1 hc) (ppdCl_nonneg _)
    rw [h0'] at hBpos; simp at hBpos
  have haAlt : ppdCl (MA - pA / k) < 1 := by linarith
  have haBlt : ppdCl (MB - pB / k) < 1 := by linarith
  have r1 := ppd_BR k MA pA hk0 hA' hApos haAlt
  have r2 := ppd_BR k MB pB hk0 hB' hBpos haBlt
  have s1 : k * MA / 2 = (k * m + pB) / 2 := by rw [hMA]; field_simp
  have s2 : k * MB / 2 = (k * (1 - m) + pA) / 2 := by rw [hMB]; field_simp
  rw [s1] at r1
  rw [s2] at r2
  have f1 : pA = k * (1 + m) / 3 := by nlinarith
  have f2 : pB = k * (2 - m) / 3 := by nlinarith
  constructor
  · rw [f1, hk', hm']; ring
  · rw [f2, hk', hm']; ring

lemma ppd_dominance (t : ℝ) (ht : 0 < t) (xA xB : ℝ) (hAB : xA < xB)
    (h0 : 0 < xA + xB) (h2 : xA + xB < 2) :
    PPStrictlyDominant t xA xB ∧
    profPP t xA xB = t * (xB - xA) * (xA + xB)^2 / 4 ∧
    profPP t xB xA = t * (xB - xA) * (2 - xA - xB)^2 / 4 := by
  have hd : 0 < xB - xA := by linarith
  have hk0' : 0 < 2 * t * (xB - xA) := by positivity
  obtain ⟨k, hk'⟩ : ∃ k, k = 2 * t * (xB - xA) := ⟨_, rfl⟩
  obtain ⟨m, hm'⟩ : ∃ m, m = (xA + xB) / 2 := ⟨_, rfl⟩
  have hk0 : 0 < k := by rw [hk']; exact hk0'
  have hm2 : m = (xB + xA) / 2 := by rw [hm']; ring
  have hm0 : 0 < m := by rw [hm']; linarith
  have hm1 : m < 1 := by rw [hm']; linarith
  have coreA := ppd_opt_core (leadProf t xA xB) k m hk0
    (fun q => ppd_leadProf_left t xA xB q k m ht hAB hk' hm') hm0.le (by linarith)
  have coreB := ppd_opt_core (leadProf t xB xA) k (1 - m) hk0
    (fun q => ppd_leadProf_right t xB xA q k m ht hAB hk' hm2) (by linarith) (by linarith)
  have LA : ∀ p, IsLeaderOpt t xA xB p → p = k * m / 2 := fun p hp => coreA.2.2 hm0.ne' p hp
  have LB : ∀ p, IsLeaderOpt t xB xA p → p = k * (1 - m) / 2 :=
    fun p hp => coreB.2.2 (by linarith) p hp
  have PA := ppd_profPP_left t ht xA xB hAB.le h0.le h2.le
  have PB := ppd_profPP_right t ht xA xB hAB.le h0.le h2.le
  obtain ⟨hNE0, hv1, hv2⟩ := ppd_uniform_prices t ht xA xB hAB (by linarith) (by linarith)
  have NEeq : ∀ pA pB, IsPriceNE t xA xB pA pB →
      pA = t * (xB - xA) * (2 + xA + xB) / 3 ∧ pB = t * (xB - xA) * (4 - xA - xB) / 3 :=
    fun pA pB h => ppd_NE_eq t xA xB pA pB ht hAB h0 h2 h
  have foL := ppd_follow_left t xA xB k m m ht hAB hk' hm' rfl hm0.le (by linarith)
  have foR := ppd_follow_right t xB xA k m (1 - m) ht hAB hk' hm2 rfl (by linarith) (by linarith)
  have P1 : 0 < t * (xB - xA) * (xA + xB) ^ 2 := mul_pos (mul_pos ht hd) (pow_pos h0 2)
  have P2 : 0 < t * (xB - xA) * (2 - xA - xB) ^ 2 :=
    mul_pos (mul_pos ht hd) (pow_pos (by linarith) 2)
  have P3 : 0 < t * (xB - xA) * (2 + xA + xB) ^ 2 :=
    mul_pos (mul_pos ht hd) (pow_pos (by linarith) 2)
  have P4 : 0 < t * (xB - xA) * (4 - xA - xB) ^ 2 :=
    mul_pos (mul_pos ht hd) (pow_pos (by linarith) 2)
  refine ⟨?_, PA, PB⟩
  unfold PPStrictlyDominant
  refine ⟨⟨k * m / 2, coreA.1⟩, ⟨k * (1 - m) / 2, coreB.1⟩, ⟨_, _, hNE0⟩, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [LA p hp, coreA.2.1, PA, hk', hm']
    nlinarith
  · intro pA pB p hne hp
    obtain ⟨e1, e2⟩ := NEeq pA pB hne
    subst e1 e2
    rw [hv1, LB p hp, foR, hk', hm']
    nlinarith
  · intro p hp
    rw [LB p hp, coreB.2.1, PB, hk', hm']
    nlinarith
  · intro pA pB p hne hp
    obtain ⟨e1, e2⟩ := NEeq pA pB hne
    subst e1 e2
    rw [hv2, LA p hp, foL, hk', hm']
    nlinarith
lemma ppd_profPP_zero_left (t : ℝ) (ht : 0 < t) (xA xB : ℝ) (hAB : xA ≤ xB)
    (h : xA + xB ≤ 0) : profPP t xA xB = 0 := by
  unfold profPP
  have : ∀ x ∈ Set.uIcc (0:ℝ) 1, max 0 (adv t xA xB x) = 0 := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    apply max_eq_left
    rw [ppd_adv_eq]
    have : 0 ≤ t * (xB - xA) := mul_nonneg ht.le (by linarith)
    nlinarith [hx.1, hx.2]
  rw [intervalIntegral.integral_congr this]; simp

lemma ppd_profPP_zero_right (t : ℝ) (ht : 0 < t) (xi xj : ℝ) (hij : xj ≤ xi)
    (h : 2 ≤ xi + xj) : profPP t xi xj = 0 := by
  unfold profPP
  have : ∀ x ∈ Set.uIcc (0:ℝ) 1, max 0 (adv t xi xj x) = 0 := by
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    apply max_eq_left
    rw [ppd_adv_eq]
    have : 0 ≤ t * (xi - xj) := mul_nonneg ht.le (by linarith)
    nlinarith [hx.1, hx.2]
  rw [intervalIntegral.integral_congr this]; simp

lemma ppd_profPP_self (t a : ℝ) : profPP t a a = 0 := by
  unfold profPP
  have : ∀ x ∈ Set.uIcc (0:ℝ) 1, max 0 (adv t a a x) = 0 := by
    intro x _
    rw [ppd_adv_eq]; simp
  rw [intervalIntegral.integral_congr this]; simp

lemma ppd_profPP_reflect (t xi xj : ℝ) : profPP t (1 - xi) (1 - xj) = profPP t xi xj := by
  unfold profPP
  have e : ∀ x, adv t (1 - xi) (1 - xj) x = adv t xi xj (1 - x) := by
    intro x; unfold adv; ring
  simp_rw [e]
  have := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := 1)
    (fun x => max 0 (adv t xi xj x)) 1
  simpa using this

lemma ppd_exists_pos (t : ℝ) (ht : 0 < t) (b : ℝ) : ∃ x, 0 < profPP t x b := by
  rcases lt_trichotomy b (1 / 2) with h | h | h
  · refine ⟨1 - b, ?_⟩
    rw [ppd_profPP_right t ht b (1 - b) (by linarith) (by linarith) (by linarith)]
    nlinarith
  · refine ⟨0, ?_⟩
    rw [ppd_profPP_left t ht 0 b (by linarith) (by linarith) (by linarith)]
    rw [h]; nlinarith
  · refine ⟨1 - b, ?_⟩
    rw [ppd_profPP_left t ht (1 - b) b (by linarith) (by linarith) (by linarith)]
    nlinarith

lemma ppd_FOC (t : ℝ) (ht : 0 < t) (a b : ℝ) (hab : a < b) (h0 : 0 < a + b) (h2 : a + b < 2)
    (hmax : ∀ x, profPP t x b ≤ profPP t a b) : b = 3 * a := by
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, P = fun x => t * ((b - x) * (x + b) ^ 2) / 4 := ⟨_, rfl⟩
  have hloc : ∀ x, -b < x → x < b → x < 2 - b → profPP t x b = P x := by
    intro x h1 h2' h3
    rw [ppd_profPP_left t ht x b h2'.le (by linarith) (by linarith), hP]
    ring
  have ha1 : -b < a := by linarith
  have ha2 : a < min b (2 - b) := lt_min hab (by linarith)
  have hlm : IsLocalMax P a := by
    have hn := Ioo_mem_nhds ha1 ha2
    filter_upwards [hn] with x hx
    have h := hmax x
    rw [hloc x hx.1 (lt_of_lt_of_le hx.2 (min_le_left _ _)) (lt_of_lt_of_le hx.2 (min_le_right _ _)),
      hloc a ha1 hab (by linarith)] at h
    exact h
  have h1 : HasDerivAt (fun x : ℝ => b - x) (-1) a := by
    simpa using (hasDerivAt_id a).const_sub b
  have h2' : HasDerivAt (fun x : ℝ => (x + b) ^ 2) (2 * (a + b)) a := by
    exact (((hasDerivAt_id a).add_const b).pow 2).congr_deriv (by simp)
  have h3 := ((h1.mul h2').const_mul t).div_const 4
  have hd : HasDerivAt P (t * (-1 * (a + b) ^ 2 + (b - a) * (2 * (a + b))) / 4) a := by
    rw [hP]; exact h3
  have h0' := hlm.hasDerivAt_eq_zero hd
  have h4 : t * ((a + b) * (b - 3 * a)) = 0 := by linear_combination 4 * h0'
  rcases mul_eq_zero.1 h4 with h | h
  · exact absurd h ht.ne'
  · rcases mul_eq_zero.1 h with h | h
    · exact absurd h h0.ne'
    · linarith

lemma ppd_bound34 (t : ℝ) (ht : 0 < t) (x : ℝ) : profPP t x (3 / 4) ≤ t / 8 := by
  rcases le_or_gt x (-3 / 4) with h1 | h1
  · rw [ppd_profPP_zero_left t ht x (3 / 4) (by linarith) (by linarith)]; linarith
  rcases le_or_gt x (3 / 4) with h2 | h2
  · rw [ppd_profPP_left t ht x (3 / 4) h2 (by linarith) (by linarith)]
    have := mul_nonneg ht.le (mul_nonneg (sq_nonneg (x - 1 / 4)) (by linarith : (0:ℝ) ≤ x + 5 / 4))
    nlinarith
  rcases le_or_gt x (5 / 4) with h3 | h3
  · rw [ppd_profPP_right t ht (3 / 4) x h2.le (by linarith) (by linarith)]
    have h5 : (x - 3 / 4) * (2 - 3 / 4 - x) ^ 2 ≤ 1 / 2 := by nlinarith [sq_nonneg (2 - 3 / 4 - x)]
    nlinarith
  · rw [ppd_profPP_zero_right t ht x (3 / 4) (by linarith) (by linarith)]; linarith

theorem solution (t : ℝ) (ht : 0 < t) :
    IsPosEqPP t (1/4) (3/4) ∧
    (∀ a b : ℝ, a ≤ b → IsPosEqPP t a b → a = 1/4 ∧ b = 3/4) ∧
    PPStrictlyDominant t (1/4) (3/4) ∧
    profPP t (1/4) (3/4) = t / 8 ∧ profPP t (3/4) (1/4) = t / 8 := by
  have V1 : profPP t (1/4) (3/4) = t / 8 := by
    rw [ppd_profPP_left t ht (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)]; ring
  have V2 : profPP t (3/4) (1/4) = t / 8 := by
    rw [ppd_profPP_right t ht (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)]; ring
  refine ⟨⟨fun x => ?_, fun x => ?_⟩, ?_, ?_, V1, V2⟩
  · rw [V1]; exact ppd_bound34 t ht x
  · rw [V2]
    have := ppd_profPP_reflect t (1 - x) (1 / 4)
    have e : profPP t x (1 / 4) = profPP t (1 - x) (3 / 4) := by
      have := ppd_profPP_reflect t x (1 / 4)
      rw [← this]; norm_num
    rw [e]; exact ppd_bound34 t ht _
  · intro a b hab ⟨hA, hB⟩
    obtain ⟨xa, hxa⟩ := ppd_exists_pos t ht b
    obtain ⟨xb, hxb⟩ := ppd_exists_pos t ht a
    have pA : 0 < profPP t a b := lt_of_lt_of_le hxa (hA xa)
    have pB : 0 < profPP t b a := lt_of_lt_of_le hxb (hB xb)
    have hne : a < b := by
      rcases hab.lt_or_eq with h | h
      · exact h
      · subst h; rw [ppd_profPP_self] at pA; exact absurd pA (lt_irrefl _)
    have h0 : 0 < a + b := by
      by_contra hc
      push_neg at hc
      rw [ppd_profPP_zero_left t ht a b hne.le hc] at pA
      exact absurd pA (lt_irrefl _)
    have h2 : a + b < 2 := by
      by_contra hc
      push_neg at hc
      rw [ppd_profPP_zero_right t ht b a hne.le (by linarith)] at pB
      exact absurd pB (lt_irrefl _)
    have f1 := ppd_FOC t ht a b hne h0 h2 hA
    have f2 := ppd_FOC t ht (1 - b) (1 - a) (by linarith) (by linarith) (by linarith) (by
      intro x
      have e1 : profPP t x (1 - a) = profPP t (1 - x) a := by
        have := ppd_profPP_reflect t (1 - x) a
        rw [← this]; simp
      rw [e1, ppd_profPP_reflect t b a]
      exact hB (1 - x))
    constructor <;> linarith
  · obtain ⟨hd, _, _⟩ := ppd_dominance t ht (1/4) (3/4) (by norm_num) (by norm_num) (by norm_num)
    exact hd
