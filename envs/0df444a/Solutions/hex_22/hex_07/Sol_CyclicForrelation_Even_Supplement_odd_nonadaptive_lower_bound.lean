-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.odd_nonadaptive_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:37:04.060116+00:00
-- url     : https://prove2.me/submissions/8cd32a06-726a-42d8-8c95-ede1ca6e31ad

import Theorems.hex_94.hex_73.Thm_CyclicForrelation_Even_Supplement_odd_collision_lower_bound
import Theorems.hex_05.hex_84.Thm_CyclicForrelation_Even_Supplement_odd_biased_lower_bound
import Theorems.hex_f7.hex_48.Thm_CyclicForrelation_Even_achievable_mono_accuracy
import Definitions.hex_78.hex_d0.Def_CyclicForrelation_Even_complexity

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε < 1 / 2) :
    (m : ℝ) / 96 * evenScale n m ε ≤ (nonadaptiveComplexity n (2 * m + 1) ε : ℝ) := by
  -- The least cost is attained and is below every achievable cost.
  have hspec : ∀ e : ℝ, 0 ≤ e →
      Achievable n (2 * m + 1) e (2 / 3) (nonadaptiveComplexity n (2 * m + 1) e) := by
    intro e he
    classical
    unfold nonadaptiveComplexity
    rw [dif_pos he]
    convert Nat.find_spec (achievable_nonempty n (2 * m + 1) e he)
  have hmin : ∀ e : ℝ, 0 ≤ e → ∀ q : ℕ, Achievable n (2 * m + 1) e (2 / 3) q →
      nonadaptiveComplexity n (2 * m + 1) e ≤ q := by
    intro e he q hq
    classical
    unfold nonadaptiveComplexity
    rw [dif_pos he]
    convert Nat.find_min' (achievable_nonempty n (2 * m + 1) e he) hq
  -- Elementary facts.
  have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hmn : m ≠ 0 := by omega
  have hN1 : (1 : ℝ) ≤ (cubeSize n : ℝ) := by
    have h : 1 ≤ cubeSize n := by
      first
        | exact Nat.one_le_two_pow
        | exact Nat.two_pow_pos n
        | (unfold cubeSize; exact Nat.one_le_two_pow)
    exact_mod_cast h
  have hN0 : (0 : ℝ) ≤ (cubeSize n : ℝ) := by linarith
  have h96 : (9216 : ℝ) ≤ 96 ^ m := by
    calc (9216 : ℝ) = 96 ^ 2 := by norm_num
      _ ≤ 96 ^ m := by
        first
          | exact pow_le_pow_right₀ (by norm_num) hm
          | exact pow_le_pow_right (by norm_num) hm
  have h96pos : (0 : ℝ) < 96 ^ m := by positivity
  -- m-th roots are monotone on [0, ∞).
  have root : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ^ m ≤ b ^ m → a ≤ b := by
    intro a b ha hb h
    by_contra hc
    push Not at hc
    have hlt : b ^ m < a ^ m := by
      first
        | exact pow_lt_pow_left₀ hc hb hmn
        | exact pow_lt_pow_left₀ hc hb m hmn
        | exact pow_lt_pow_left hc hb hmn
        | exact pow_lt_pow_left hc hb m hmn
        | exact (pow_lt_pow_iff_left₀ hb ha hmn).2 hc
        | exact (pow_lt_pow_iff_left hb ha hmn).2 hc
    linarith
  -- The accuracy-dependent scale s = N^(1-1/m) ε^(-2/m) satisfies s^m = N^(m-1)/ε².
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ)) * ε ^ (-2 / (m : ℝ)) :=
    ⟨_, rfl⟩
  have hE : evenScale n m ε = min (cubeSize n : ℝ) s := by
    rw [hs]
    rfl
  have hs0 : 0 ≤ s := by
    rw [hs]
    exact mul_nonneg (Real.rpow_nonneg hN0 _) (Real.rpow_nonneg hε.le _)
  have hsm : s ^ m = (cubeSize n : ℝ) ^ (m - 1) / ε ^ 2 := by
    have c1 : (1 - 1 / (m : ℝ)) * (m : ℝ) = ((m - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (show 1 ≤ m by omega), Nat.cast_one]
      field_simp
      try ring
    have c2 : (-2 / (m : ℝ)) * (m : ℝ) = -2 := by
      field_simp
      try ring
    have e1 : ((cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m = (cubeSize n : ℝ) ^ (m - 1) := by
      rw [← Real.rpow_natCast ((cubeSize n : ℝ) ^ (1 - 1 / (m : ℝ))) m, ← Real.rpow_mul hN0, c1,
        Real.rpow_natCast]
    have e2 : (ε ^ (-2 / (m : ℝ))) ^ m = 1 / ε ^ 2 := by
      rw [← Real.rpow_natCast (ε ^ (-2 / (m : ℝ))) m, ← Real.rpow_mul hε.le, c2,
        Real.rpow_neg hε.le, Real.rpow_two, one_div]
    rw [hs, mul_pow, e1, e2]
    ring
  have hNm : (cubeSize n : ℝ) ^ m = (cubeSize n : ℝ) * (cubeSize n : ℝ) ^ (m - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  -- Fix R = R^na_ε(T_{2m}) and x = R/m.
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = nonadaptiveComplexity n (2 * m + 1) ε := ⟨_, rfl⟩
  rw [hE, ← hR]
  have hRach : Achievable n (2 * m + 1) ε (2 / 3) R := by
    rw [hR]
    exact hspec ε hε.le
  have hx0 : (0 : ℝ) ≤ (R : ℝ) / m := by positivity
  have hxm : (0 : ℝ) ≤ ((R : ℝ) / m) ^ m := by positivity
  have key : min (cubeSize n : ℝ) s / 96 ≤ (R : ℝ) / m := by
    by_cases h8 : 1 / 16 ≤ ε
    · -- ε ≥ 1/8: Eq. (14) already dominates the accuracy-dependent scale.
      have hL := odd_collision_lower_bound n m hm ε hε hε1 R hRach
      have he2 : (1 / 256 : ℝ) ≤ ε ^ 2 := by nlinarith
      have hD : (3 : ℝ) ≤ ε ^ 2 * 96 ^ m := by
        have := mul_le_mul he2 h96 (by norm_num) (by positivity)
        linarith
      have hs96 : (s / 96) ^ m ≤ ((R : ℝ) / m) ^ m := by
        rw [div_pow, hsm, div_div, div_le_iff₀ (by positivity)]
        have := mul_le_mul_of_nonneg_left hD hxm
        linarith
      have hmin_s := min_le_right (cubeSize n : ℝ) s
      have := root _ _ (by positivity) hx0 hs96
      linarith
    · push Not at h8
      by_cases hN3 : 3 ≤ (cubeSize n : ℝ) * ε ^ 2
      · -- √(3/N) ≤ ε < 1/8: Eq. (18).
        have hL := odd_biased_lower_bound n m hm ε hε h8.le hN3 R hRach
        have hs96 : (s / 96) ^ m ≤ ((R : ℝ) / m) ^ m := by
          rw [div_pow, hsm, div_div, div_le_iff₀ (by positivity)]
          have h2304 : (2304 : ℝ) ≤ 96 ^ m := by linarith
          have := mul_le_mul_of_nonneg_left h2304 (mul_nonneg (sq_nonneg ε) hxm)
          nlinarith
        have hmin_s := min_le_right (cubeSize n : ℝ) s
        have := root _ _ (by positivity) hx0 hs96
        linarith
      · -- ε < √(3/N): saturation at scale N.
        push Not at hN3
        have hN96 : ((cubeSize n : ℝ) / 96) ^ m ≤ ((R : ℝ) / m) ^ m := by
          by_cases h768 : (768 : ℝ) ≤ (cubeSize n : ℝ)
          · -- N ≥ 192: monotonicity down to ε₀ = √(3/N) ≤ 1/8, then Eq. (18) at ε₀.
            have hNpos : (0 : ℝ) < (cubeSize n : ℝ) := by linarith
            obtain ⟨e0, he0⟩ : ∃ e0 : ℝ, e0 = Real.sqrt (3 / (cubeSize n : ℝ)) := ⟨_, rfl⟩
            have he0sq : e0 ^ 2 = 3 / (cubeSize n : ℝ) := by
              rw [he0]
              exact Real.sq_sqrt (by positivity)
            have he0nn : 0 ≤ e0 := by
              rw [he0]
              exact Real.sqrt_nonneg _
            have hNe : (cubeSize n : ℝ) * e0 ^ 2 = 3 := by
              rw [he0sq]
              field_simp
            have he0small : e0 ^ 2 ≤ 1 / 256 := by
              rw [he0sq, div_le_iff₀ hNpos]
              linarith
            have he0le : e0 ≤ 1 / 16 := by nlinarith
            have he0pos : 0 < e0 := by
              rcases he0nn.lt_or_eq with h | h
              · exact h
              · rw [← h] at hNe
                norm_num at hNe
            have hεsq : ε ^ 2 < e0 ^ 2 := by
              rw [he0sq, lt_div_iff₀ hNpos]
              linarith
            have hεe0 : ε ≤ e0 := by nlinarith
            have hach0 := hspec e0 he0nn
            have hL := odd_biased_lower_bound n m hm e0 he0pos he0le hNe.ge
              (nonadaptiveComplexity n (2 * m + 1) e0) hach0
            have hle0 : nonadaptiveComplexity n (2 * m + 1) e0 ≤ R :=
              hmin e0 he0nn R (achievable_mono_accuracy n (2 * m + 1) ε e0 hεe0 (2 / 3) R hRach)
            have hle0R : (nonadaptiveComplexity n (2 * m + 1) e0 : ℝ) ≤ (R : ℝ) := by
              exact_mod_cast hle0
            have hx0x : ((nonadaptiveComplexity n (2 * m + 1) e0 : ℝ) / m) ^ m ≤
                ((R : ℝ) / m) ^ m := by
              have hdiv : (nonadaptiveComplexity n (2 * m + 1) e0 : ℝ) / m ≤ (R : ℝ) / m := by
                first
                  | (rw [div_le_div_iff_of_pos_right hm0]; exact hle0R)
                  | exact div_le_div_of_nonneg_right hle0R hm0.le
                  | (gcongr)
              first
                | exact pow_le_pow_left₀ (by positivity) hdiv m
                | exact pow_le_pow_left (by positivity) hdiv m
            have hmul := mul_le_mul_of_nonneg_left hL hN0
            have hre : (cubeSize n : ℝ) *
                (2304 * e0 ^ 2 * ((nonadaptiveComplexity n (2 * m + 1) e0 : ℝ) / m) ^ m) =
                6912 * ((nonadaptiveComplexity n (2 * m + 1) e0 : ℝ) / m) ^ m := by
              have : (cubeSize n : ℝ) *
                  (2304 * e0 ^ 2 * ((nonadaptiveComplexity n (2 * m + 1) e0 : ℝ) / m) ^ m) =
                  2304 * ((cubeSize n : ℝ) * e0 ^ 2) *
                    ((nonadaptiveComplexity n (2 * m + 1) e0 : ℝ) / m) ^ m := by ring
              rw [this, hNe]
              ring
            have h6912 : (6912 : ℝ) ≤ 96 ^ m := by linarith
            have h3 := mul_le_mul_of_nonneg_left h6912 hxm
            rw [div_pow, div_le_iff₀ h96pos]
            linarith
          · -- N < 192: Eq. (14) already gives the saturation scale.
            push Not at h768
            have hL := odd_collision_lower_bound n m hm ε hε hε1 R hRach
            have h1 := mul_le_mul_of_nonneg_left hL hN0
            have h2 := mul_le_mul_of_nonneg_right h768.le hxm
            have h2304 : (2304 : ℝ) ≤ 96 ^ m := by linarith
            have h3 := mul_le_mul_of_nonneg_left h2304 hxm
            rw [div_pow, div_le_iff₀ h96pos]
            nlinarith
        have hmin_N := min_le_left (cubeSize n : ℝ) s
        have := root _ _ (by positivity) hx0 hN96
        linarith
  rw [le_div_iff₀ hm0] at key
  linarith

