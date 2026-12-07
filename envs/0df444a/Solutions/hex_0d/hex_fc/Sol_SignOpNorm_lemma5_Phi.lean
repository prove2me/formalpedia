-- Prove2me | solution 1 for SignOpNorm.lemma5_Phi
-- status  : ACCEPTED   (prove)
-- author  : @mathandai2026
-- created : 2026-12-07T18:59:57.564816+00:00
-- url     : https://prove2.me/submissions/239f21a7-10b0-4928-a2da-ff947e4c8fd6

import Definitions.hex_5d.hex_b7.Def_SignOpNorm_Basic
open SignOpNorm

theorem solution (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (b ≤ a →
      Phi a b = b ∧ M * (a + b) - Phi a b = M * a - (1 - M) * b ∧
      (2 * M - 1) * a ≤ M * a - (1 - M) * b ∧ 0 ≤ (2 * M - 1) * a) ∧
    (a < b →
      Phi a b = 2 * a - a ^ 2 / b ∧ M * (a + b) - Phi a b = (a - c0 * b) ^ 2 / b ∧
      0 ≤ (a - c0 * b) ^ 2 / b) ∧
    (Phi a b ≤ M * (a + b) ∧ (Phi a b = M * (a + b) ↔ a = c0 * b) ∧ Phi a b ≤ b) := by
  -- Numerics: `s = √3`, `c₀ = s - 1`, `M = c₀² = 4 - 2s`.
  obtain ⟨s, hs_eq⟩ : ∃ s, s = Real.sqrt 3 := ⟨_, rfl⟩
  have hs : s ^ 2 = 3 := by rw [hs_eq]; exact Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := by rw [hs_eq]; exact Real.sqrt_nonneg 3
  have hsU : s < 7 / 4 := by nlinarith
  have hsL : 3 / 2 < s := by nlinarith
  have hc0 : c0 = s - 1 := by rw [hs_eq]; rfl
  have hMc : M = c0 ^ 2 := rfl
  have hM : M = 4 - 2 * s := by rw [hMc, hc0]; linear_combination hs
  have hM1 : 0 < 2 * M - 1 := by rw [hM]; linarith
  have hMle : M ≤ 1 := by rw [hM]; linarith
  have hc0lt : c0 < 1 := by rw [hc0]; linarith
  -- Integrals.
  have hint_lin : ∀ u v : ℝ, ∫ x in u..v, 2 * b * x = b * (v ^ 2 - u ^ 2) := by
    intro u v
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  have hcont : Continuous (fun x : ℝ => min (2 * a) (2 * b * x)) :=
    continuous_const.min (continuous_const.mul continuous_id)
  have hPhi1 : b ≤ a → Phi a b = b := by
    intro hba
    unfold Phi
    rw [intervalIntegral.integral_congr (g := fun x => 2 * b * x) (fun x hx => by
      rw [Set.uIcc_of_le zero_le_one] at hx
      show min (2 * a) (2 * b * x) = 2 * b * x
      apply min_eq_right
      nlinarith [mul_le_mul_of_nonneg_left hx.2 hb])]
    rw [hint_lin]
    ring
  have hPhi2 : a < b → Phi a b = 2 * a - a ^ 2 / b := by
    intro hab
    have hbpos : 0 < b := lt_of_le_of_lt ha hab
    obtain ⟨r, hr⟩ : ∃ r, r = a / b := ⟨_, rfl⟩
    have hr0 : 0 ≤ r := by rw [hr]; exact div_nonneg ha hb
    have hr1 : r ≤ 1 := by rw [hr]; exact (div_le_one hbpos).mpr hab.le
    have hbr : b * r = a := by rw [hr]; field_simp
    unfold Phi
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := r)
      (hcont.intervalIntegrable 0 r) (hcont.intervalIntegrable r 1)]
    rw [intervalIntegral.integral_congr (a := 0) (b := r) (g := fun x => 2 * b * x)
      (fun x hx => by
        rw [Set.uIcc_of_le hr0] at hx
        show min (2 * a) (2 * b * x) = 2 * b * x
        apply min_eq_right
        nlinarith [mul_le_mul_of_nonneg_left hx.2 hb])]
    rw [intervalIntegral.integral_congr (a := r) (b := 1) (g := fun _ => 2 * a)
      (fun x hx => by
        rw [Set.uIcc_of_le hr1] at hx
        show min (2 * a) (2 * b * x) = 2 * a
        apply min_eq_left
        nlinarith [mul_le_mul_of_nonneg_left hx.1 hb])]
    rw [hint_lin, intervalIntegral.integral_const, smul_eq_mul, hr]
    field_simp
    ring
  -- Case `b ≤ a`.
  have part1 : b ≤ a →
      Phi a b = b ∧ M * (a + b) - Phi a b = M * a - (1 - M) * b ∧
      (2 * M - 1) * a ≤ M * a - (1 - M) * b ∧ 0 ≤ (2 * M - 1) * a := by
    intro hba
    rw [hPhi1 hba]
    refine ⟨rfl, by ring, ?_, mul_nonneg hM1.le ha⟩
    nlinarith [mul_le_mul_of_nonneg_left hba (by linarith : (0 : ℝ) ≤ 1 - M)]
  -- Case `a < b`.
  have part2 : a < b →
      Phi a b = 2 * a - a ^ 2 / b ∧ M * (a + b) - Phi a b = (a - c0 * b) ^ 2 / b ∧
      0 ≤ (a - c0 * b) ^ 2 / b := by
    intro hab
    have hbpos : 0 < b := lt_of_le_of_lt ha hab
    rw [hPhi2 hab]
    refine ⟨rfl, ?_, div_nonneg (sq_nonneg _) hbpos.le⟩
    rw [eq_div_iff hbpos.ne']
    have hcancel : a ^ 2 / b * b = a ^ 2 := div_mul_cancel₀ _ hbpos.ne'
    rw [hMc, hc0]
    linear_combination a * b * hs + hcancel
  refine ⟨part1, part2, ?_⟩
  rcases le_or_gt b a with hba | hab
  · obtain ⟨hP, hD, hD2, -⟩ := part1 hba
    refine ⟨by nlinarith [mul_nonneg hM1.le ha], ⟨fun heq => ?_, fun heq => ?_⟩, by linarith⟩
    · have hle : (2 * M - 1) * a ≤ 0 := by linarith
      have ha0 : a = 0 := by
        by_contra h
        have := mul_pos hM1 (lt_of_le_of_ne ha (Ne.symm h))
        linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0]
      ring
    · have hb0 : b = 0 := by
        by_contra h
        have := mul_pos (by linarith : (0 : ℝ) < 1 - c0) (lt_of_le_of_ne hb (Ne.symm h))
        nlinarith
      have ha0 : a = 0 := by rw [heq, hb0]; ring
      rw [hP, hb0, ha0]
      ring
  · obtain ⟨hP, hD, hD2⟩ := part2 hab
    have hbpos : 0 < b := lt_of_le_of_lt ha hab
    refine ⟨by linarith, ⟨fun heq => ?_, fun heq => ?_⟩, ?_⟩
    · have h0 : (a - c0 * b) ^ 2 / b = 0 := by linarith
      rcases div_eq_zero_iff.mp h0 with h0 | h0
      · have := (pow_eq_zero_iff (n := 2) (by norm_num)).mp h0
        linarith
      · linarith
    · have h0 : (a - c0 * b) ^ 2 / b = 0 := by rw [heq]; simp
      linarith
    · have h2 : 2 * a - b ≤ a ^ 2 / b := by
        rw [le_div_iff₀ hbpos]
        nlinarith [sq_nonneg (a - b)]
      rw [hP]
      linarith
