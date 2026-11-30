-- Prove2me | solution 1 for PubFrequency.lemma_EC_6
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:06:29.436356+00:00
-- url     : https://prove2.me/submissions/aa94cfa7-ab98-4e2a-a38f-42ceca6e16be

import Mathlib

private lemma ec6_P1 (s' : ℝ) (_hs0 : 0 ≤ s') (hs_le : s' ≤ 3 / 10) :
    0 < ((177 / 100 : ℝ) ^ 2 - 2) * (3 + 5 / 2 * s' ^ 2) *
      (2 - (177 / 100 : ℝ) * s') - (177 / 100 : ℝ) ^ 2 * (2 * (1 - 2 * s' ^ 2)) := by
  let d : ℝ := s' - 18 / 100
  have hd_hi : 0 ≤ 12 / 100 - d := by dsimp [d]; linarith
  have hcube : 0 ≤ d ^ 2 * (12 / 100 - d) := mul_nonneg (sq_nonneg d) hd_hi
  have hs_eq : s' = d + 18 / 100 := by dsimp [d]; ring
  rw [hs_eq]
  nlinarith [sq_nonneg (d + 1 / 500)]

private lemma ec6_P2 (s' : ℝ) (hs_ge : 3 / 10 ≤ s') (hs_le : s' ≤ 100 / 177) :
    0 < ((177 / 100 : ℝ) ^ 2 - 2) * (3 + 2 * s' ^ 2) *
      (2 - (177 / 100 : ℝ) * s') - (177 / 100 : ℝ) ^ 2 * (2 * (1 - 2 * s' ^ 2)) := by
  let d : ℝ := s' - 3 / 10
  have hd_nn : 0 ≤ d := by dsimp [d]; linarith
  have hd_hi : 0 ≤ 100 / 177 - s' := by linarith
  have hcube : 0 ≤ d ^ 2 * (100 / 177 - s') := mul_nonneg (sq_nonneg d) hd_hi
  have hs_eq : s' = d + 3 / 10 := by dsimp [d]; ring
  rw [hs_eq] at hcube ⊢
  nlinarith [sq_nonneg d]

private lemma ec6_b_lower (t s w B u : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (_hs0 : 0 < s) (hs2 : s ^ 2 = t) (hw_lo2 : 1 + 2 * t < w)
    (hB_rel : B * (1 - 2 * t) = (w + 2) / 2) (hB_gt : 3 / 2 < B)
    (hu_lt1 : u < 1) (hu_lt_s : u < (177 / 100 : ℝ) * s) :
    2 < B * (2 - u) := by
  have _ := ht0
  have h1_2t : 0 < 1 - 2 * t := by linarith only [ht1]
  by_cases hcmp : (177 / 100 : ℝ) * s ≤ 1
  · have hs_le : s ≤ 100 / 177 := by linarith only [hcmp]
    have hB_lo : (3 + 2 * t) / (2 * (1 - 2 * t)) < B := by
      have hmul : (3 + 2 * t) / 2 < B * (1 - 2 * t) := by
        rw [hB_rel]
        linarith only [hw_lo2]
      rw [div_lt_iff₀ (mul_pos zero_lt_two h1_2t)]
      linarith only [hmul]
    have hpos_num : 0 < (3 + 2 * t) * (2 - (177 / 100 : ℝ) * s) - 4 * (1 - 2 * t) := by
      rw [← hs2]
      have hcoeff : (12 : ℝ) * s ^ 2 - (354 / 100 : ℝ) * s ^ 3 ≥ 9 * s ^ 2 := by
        have : (3 : ℝ) - (354 / 100 : ℝ) * s ≥ 0 := by linarith only [hs_le]
        nlinarith [sq_nonneg s]
      nlinarith [sq_nonneg (s - 3 / 10)]
    have h2_gt : 2 < ((3 + 2 * t) / (2 * (1 - 2 * t))) * (2 - (177 / 100 : ℝ) * s) := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ (mul_pos zero_lt_two h1_2t)]
      calc 2 * (2 * (1 - 2 * t)) = 4 * (1 - 2 * t) := by ring
        _ < (3 + 2 * t) * (2 - (177 / 100 : ℝ) * s) := by linarith only [hpos_num]
    have hmono : ((3 + 2 * t) / (2 * (1 - 2 * t))) * (2 - (177 / 100 : ℝ) * s) < B * (2 - u) := by
      have h01 : 0 < 2 - (177 / 100 : ℝ) * s := by linarith only [hcmp]
      have h02 : (2 - (177 / 100 : ℝ) * s) < 2 - u := by linarith only [hu_lt_s]
      calc ((3 + 2 * t) / (2 * (1 - 2 * t))) * (2 - (177 / 100 : ℝ) * s)
          < B * (2 - (177 / 100 : ℝ) * s) := mul_lt_mul_of_pos_right hB_lo h01
        _ < B * (2 - u) := mul_lt_mul_of_pos_left h02 (by linarith only [hB_gt])
    linarith only [h2_gt, hmono]
  · have hs_gt : 1 < (177 / 100 : ℝ) * s := lt_of_not_ge hcmp
    have hs_half : 1 / 2 < s := by linarith only [hs_gt]
    have ht_gt : 1 / 4 < t := by
      rw [← hs2]
      nlinarith only [hs_half]
    have hB_gt2 : 2 < B := by
      have h1 : 2 * (1 - 2 * t) < (w + 2) / 2 := by linarith only [hw_lo2, ht_gt]
      have hmul : 2 * (1 - 2 * t) < B * (1 - 2 * t) := by linarith only [h1, hB_rel]
      exact lt_of_mul_lt_mul_right hmul h1_2t.le
    calc (2 : ℝ) < B := hB_gt2
      _ = B * 1 := (mul_one B).symm
      _ < B * (2 - u) := mul_lt_mul_of_pos_left (by linarith only [hu_lt1]) (by linarith only [hB_gt])

private lemma ec6_dimless (t s w B : ℝ) (ht0 : 0 < t) (ht1 : t < 1 / 2)
    (hs0 : 0 < s) (hs2 : s ^ 2 = t) (hw0 : 0 ≤ w) (hw2 : w ^ 2 = 6 * t + 1)
    (hBdef : B = (w + 2) / (2 * (1 - 2 * t))) :
    ∃ u : ℝ,
      Real.sqrt (2 * t) < u ∧ u < 1 ∧ u < (177 / 100 : ℝ) * s ∧
      2 < B * (2 - u) ∧
      u ^ 2 * (B * (2 - u) - 1) - 2 * t * B * (2 - u) = 0 ∧
      (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        r ^ 2 * (B * (2 - r) - 1) - 2 * t * B * (2 - r) = 0 → r = u) ∧
      3 / 2 < B := by
  have hw_lo2 : 1 + 2 * t < w := by
    have hsq : (1 + 2 * t) ^ 2 < w ^ 2 := by rw [hw2]; nlinarith
    nlinarith
  have h1_2t : 0 < 1 - 2 * t := by linarith only [ht1]
  have hB_rel : B * (1 - 2 * t) = (w + 2) / 2 := by
    rw [hBdef]
    field_simp [h1_2t.ne']
  have hB_gt : 3 / 2 < B := by
    have h1 : 3 / 2 < (w + 2) / 2 := by linarith only [hw_lo2, ht0]
    have hmul : (w + 2) / 2 * (1 - 2 * t) < (w + 2) / 2 := by nlinarith
    have h2 : (w + 2) / 2 < B := by
      nth_rw 2 [← hB_rel] at hmul
      exact lt_of_mul_lt_mul_right hmul h1_2t.le
    linarith only [h1, h2]
  let g : ℝ → ℝ := fun u => u ^ 2 * (B * (2 - u) - 1) - 2 * t * B * (2 - u)
  have hg_cont : Continuous g := by fun_prop
  have hg_neg2 : 0 < g (-2) := by
    have h1 : g (-2) = 8 * B * (2 - t) - 4 := by dsimp [g]; ring
    rw [h1]
    nlinarith
  have hg_zero : g 0 < 0 := by
    have h1 : g 0 = -4 * t * B := by dsimp [g]; ring
    rw [h1]
    nlinarith
  have hg_lo : g (Real.sqrt (2 * t)) < 0 := by
    have hsq : Real.sqrt (2 * t) ^ 2 = 2 * t := Real.sq_sqrt (by linarith only [ht0])
    have h1 : g (Real.sqrt (2 * t)) = -2 * t := by
      dsimp [g]
      calc Real.sqrt (2 * t) ^ 2 * (B * (2 - Real.sqrt (2 * t)) - 1) -
            2 * t * B * (2 - Real.sqrt (2 * t))
          = 2 * t * (B * (2 - Real.sqrt (2 * t)) - 1) - 2 * t * B * (2 - Real.sqrt (2 * t)) := by
              rw [hsq]
        _ = -2 * t := by ring
    linarith only [h1, ht0]
  have hg_one : 0 < g 1 := by
    have h1 : g 1 = B * (1 - 2 * t) - 1 := by dsimp [g]; ring
    rw [h1, hB_rel]
    linarith only [hw_lo2, ht0]
  have hg_two : g 2 < 0 := by
    have h1 : g 2 = -4 := by dsimp [g]; ring
    linarith only [h1]
  let u_hi : ℝ := min 1 ((177 / 100 : ℝ) * s)
  have hg_hi : 0 < g u_hi := by
    by_cases hcmp : 1 ≤ (177 / 100 : ℝ) * s
    · have hu : u_hi = 1 := min_eq_left hcmp
      rwa [hu]
    · have hlt : (177 / 100 : ℝ) * s < 1 := lt_of_not_ge hcmp
      have hu : u_hi = (177 / 100 : ℝ) * s := min_eq_right hlt.le
      rw [hu]
      have hfac : g ((177 / 100 : ℝ) * s) =
          t * (((177 / 100 : ℝ) ^ 2 - 2) * B * (2 - (177 / 100 : ℝ) * s) - (177 / 100 : ℝ) ^ 2) := by
        dsimp [g]
        calc ((177 / 100 : ℝ) * s) ^ 2 * (B * (2 - (177 / 100 : ℝ) * s) - 1) -
              2 * t * B * (2 - (177 / 100 : ℝ) * s)
            = (177 / 100 : ℝ) ^ 2 * s ^ 2 * (B * (2 - (177 / 100 : ℝ) * s) - 1) -
                2 * t * B * (2 - (177 / 100 : ℝ) * s) := by ring
          _ = (177 / 100 : ℝ) ^ 2 * t * (B * (2 - (177 / 100 : ℝ) * s) - 1) -
                2 * t * B * (2 - (177 / 100 : ℝ) * s) := by rw [hs2]
          _ = t * (((177 / 100 : ℝ) ^ 2 - 2) * B * (2 - (177 / 100 : ℝ) * s) -
                (177 / 100 : ℝ) ^ 2) := by ring
      rw [hfac]
      refine mul_pos ht0 ?_
      have hc0 : (0 : ℝ) < (177 / 100 : ℝ) ^ 2 - 2 := by norm_num
      have h2_sub : 0 < 2 - (177 / 100 : ℝ) * s := by linarith only [hlt]
      have hscaled : 0 < ((177 / 100 : ℝ) ^ 2 - 2) * (B * (2 * (1 - 2 * t))) *
          (2 - (177 / 100 : ℝ) * s) - (177 / 100 : ℝ) ^ 2 * (2 * (1 - 2 * t)) := by
        have hB2 : B * (2 * (1 - 2 * t)) = w + 2 := by rw [hBdef]; field_simp [h1_2t.ne']
        rw [hB2]
        by_cases hs_le : s ≤ 3 / 10
        · have ht_le : t ≤ 9 / 100 := by rw [← hs2]; nlinarith
          have hw_lo52 : 1 + 5 / 2 * t ≤ w := by
            have hsq : (1 + 5 / 2 * t) ^ 2 ≤ w ^ 2 := by rw [hw2]; nlinarith
            nlinarith
          have hw_lo52' : 3 + 5 / 2 * s ^ 2 ≤ w + 2 := by rw [hs2]; linarith only [hw_lo52]
          have hP1 := ec6_P1 s hs0.le hs_le
          have hmul_c : ((177 / 100 : ℝ) ^ 2 - 2) * (3 + 5 / 2 * s ^ 2) * (2 - (177 / 100 : ℝ) * s) ≤
              ((177 / 100 : ℝ) ^ 2 - 2) * (w + 2) * (2 - (177 / 100 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw_lo52' hc0.le) h2_sub.le
          rw [← hs2]
          linarith only [hP1, hmul_c]
        · have hs_gt : 3 / 10 < s := lt_of_not_ge hs_le
          have hw_lo2s : 3 + 2 * s ^ 2 ≤ w + 2 := by rw [hs2]; linarith only [hw_lo2]
          have hP2 := ec6_P2 s hs_gt.le (by linarith only [hlt])
          have hmul_c : ((177 / 100 : ℝ) ^ 2 - 2) * (3 + 2 * s ^ 2) * (2 - (177 / 100 : ℝ) * s) ≤
              ((177 / 100 : ℝ) ^ 2 - 2) * (w + 2) * (2 - (177 / 100 : ℝ) * s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hw_lo2s hc0.le) h2_sub.le
          rw [← hs2]
          linarith only [hP2, hmul_c]
      have h2t_pos : 0 < 2 * (1 - 2 * t) := mul_pos zero_lt_two h1_2t
      have hscaled_eq : ((177 / 100 : ℝ) ^ 2 - 2) * (B * (2 * (1 - 2 * t))) *
            (2 - (177 / 100 : ℝ) * s) - (177 / 100 : ℝ) ^ 2 * (2 * (1 - 2 * t)) =
          (((177 / 100 : ℝ) ^ 2 - 2) * B * (2 - (177 / 100 : ℝ) * s) - (177 / 100 : ℝ) ^ 2) *
            (2 * (1 - 2 * t)) := by ring
      rw [hscaled_eq] at hscaled
      exact pos_of_mul_pos_left hscaled h2t_pos.le
  have hlo_le_hi : Real.sqrt (2 * t) ≤ u_hi := by
    have h1 : Real.sqrt (2 * t) ≤ 1 := Real.sqrt_le_one.mpr (by linarith only [ht1])
    have h2 : Real.sqrt (2 * t) ≤ (177 / 100 : ℝ) * s := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [mul_pow, hs2]
      linarith only [ht0]
    exact le_min h1 h2
  obtain ⟨r₁, hr₁_mem, hr₁_root⟩ :=
    intermediate_value_Icc' (by norm_num : (-2 : ℝ) ≤ 0) hg_cont.continuousOn
      ⟨le_of_lt hg_zero, le_of_lt hg_neg2⟩
  obtain ⟨u, hu_mem, hu_root⟩ :=
    intermediate_value_Icc hlo_le_hi hg_cont.continuousOn
      ⟨le_of_lt hg_lo, le_of_lt hg_hi⟩
  obtain ⟨r₃, hr₃_mem, hr₃_root⟩ :=
    intermediate_value_Icc' (by norm_num : (1 : ℝ) ≤ 2) hg_cont.continuousOn
      ⟨le_of_lt hg_two, le_of_lt hg_one⟩
  have hr₁_lt0 : r₁ < 0 := by
    rcases eq_or_lt_of_le hr₁_mem.2 with rfl | hlt
    · exact False.elim (hg_zero.ne hr₁_root)
    · exact hlt
  have hr₃_gt1 : 1 < r₃ := by
    rcases eq_or_lt_of_le hr₃_mem.1 with h1 | hlt
    · rw [← h1] at hr₃_root
      exact False.elim (hg_one.ne' hr₃_root)
    · exact hlt
  have hu_gt_lo : Real.sqrt (2 * t) < u := by
    rcases eq_or_lt_of_le hu_mem.1 with h1 | hlt
    · rw [← h1] at hu_root
      exact False.elim (hg_lo.ne hu_root)
    · exact hlt
  have hu_lt_hi : u < u_hi := by
    rcases eq_or_lt_of_le hu_mem.2 with h1 | hlt
    · rw [h1] at hu_root
      exact False.elim (hg_hi.ne' hu_root)
    · exact hlt
  have hu_lt1 : u < 1 := lt_of_lt_of_le hu_lt_hi (min_le_left _ _)
  have hu_lt_s : u < (177 / 100 : ℝ) * s := lt_of_lt_of_le hu_lt_hi (min_le_right _ _)
  have hg_factor : ∀ x : ℝ, g x = -B * (x - r₁) * (x - u) * (x - r₃) := by
    intro x
    let q₁ : ℝ → ℝ := fun z => -B * (z ^ 2 + r₁ * z + r₁ ^ 2) + (2 * B - 1) * (z + r₁) + 2 * t * B
    have hq₁ : ∀ z : ℝ, g z = (z - r₁) * q₁ z := by
      intro z
      calc g z = g z - g r₁ := by rw [hr₁_root, sub_zero]
        _ = (z - r₁) * q₁ z := by dsimp [g, q₁]; ring
    have hq₁_u : q₁ u = 0 := by
      have hu0 : (u - r₁) * q₁ u = 0 := by rw [← hq₁ u, hu_root]
      exact (mul_eq_zero.mp hu0).resolve_left (by linarith only [hr₁_lt0, hu_gt_lo, Real.sqrt_nonneg (2 * t)])
    have hq₁_r3 : q₁ r₃ = 0 := by
      have hr30 : (r₃ - r₁) * q₁ r₃ = 0 := by rw [← hq₁ r₃, hr₃_root]
      exact (mul_eq_zero.mp hr30).resolve_left (by linarith only [hr₁_lt0, hr₃_gt1])
    let q₂ : ℝ → ℝ := fun z => -B * (z + u + r₁) + (2 * B - 1)
    have hq₂ : ∀ z : ℝ, q₁ z = (z - u) * q₂ z := by
      intro z
      calc q₁ z = q₁ z - q₁ u := by rw [hq₁_u, sub_zero]
        _ = (z - u) * q₂ z := by dsimp [q₁, q₂]; ring
    have hq₂_r3 : q₂ r₃ = 0 := by
      have hr30 : (r₃ - u) * q₂ r₃ = 0 := by rw [← hq₂ r₃, hq₁_r3]
      exact (mul_eq_zero.mp hr30).resolve_left (by linarith only [hu_lt1, hr₃_gt1])
    have hq₂_eq : ∀ z : ℝ, q₂ z = -B * (z - r₃) := by
      intro z
      calc q₂ z = q₂ z - q₂ r₃ := by rw [hq₂_r3, sub_zero]
        _ = -B * (z - r₃) := by dsimp [q₂]; ring
    rw [hq₁ x, hq₂ x, hq₂_eq x]
    ring
  have hg_uniq : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → g r = 0 → r = u := by
    intro r hr0 hr1 hgr
    rw [hg_factor r] at hgr
    have h1 : r - r₁ ≠ 0 := by linarith only [hr0, hr₁_lt0]
    have h2 : r - r₃ ≠ 0 := by linarith only [hr1, hr₃_gt1]
    have hB0 : -B ≠ 0 := by linarith only [hB_gt]
    rcases mul_eq_zero.mp hgr with h123 | h3
    · rcases mul_eq_zero.mp h123 with h12 | hru
      · exact False.elim ((mul_ne_zero hB0 h1) h12)
      · exact sub_eq_zero.mp hru
    · exact False.elim (h2 h3)
  have hB_2u : 2 < B * (2 - u) :=
    ec6_b_lower t s w B u ht0 ht1 hs0 hs2 hw_lo2 hB_rel hB_gt hu_lt1 hu_lt_s
  exact ⟨u, hu_gt_lo, hu_lt1, hu_lt_s, hB_2u, hu_root, hg_uniq, hB_gt⟩

theorem solution (α k : ℝ) (hα : 0 < α) (hk : 0 < k) (hαk : α * k < 1 / 2) :
    ∃ a b : ℝ,
      (0 ≤ a ∧ a ≤ 1 / α ∧ 0 ≤ b ∧
        a = Real.sqrt (2 * k * b / (α * b - 1)) ∧
        b = (Real.sqrt (6 * α * k + 1) + 2) * (2 - α * a) / (2 * α * (1 - 2 * α * k))) ∧
      (∀ x y : ℝ, 0 ≤ x → x ≤ 1 / α → 0 ≤ y →
        x = Real.sqrt (2 * k * y / (α * y - 1)) →
        y = (Real.sqrt (6 * α * k + 1) + 2) * (2 - α * x) / (2 * α * (1 - 2 * α * k)) →
        x = a ∧ y = b) ∧
      Real.sqrt (2 * k / α) < a ∧ a < (177 / 100 : ℝ) * Real.sqrt (k / α) ∧ 2 / α < b := by
  let t : ℝ := α * k
  have ht0 : 0 < t := mul_pos hα hk
  let s : ℝ := Real.sqrt t
  have hs0 : 0 < s := Real.sqrt_pos.mpr ht0
  have hs2 : s ^ 2 = t := Real.sq_sqrt ht0.le
  let w : ℝ := Real.sqrt (6 * t + 1)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have hw2 : w ^ 2 = 6 * t + 1 := Real.sq_sqrt (by linarith only [ht0])
  let B : ℝ := (w + 2) / (2 * (1 - 2 * t))
  obtain ⟨u, hu_gt_lo, hu_lt1, hu_lt_s, hB_2u, hu_root, hg_uniq, hB_gt⟩ :=
    ec6_dimless t s w B ht0 hαk hs0 hs2 hw0 hw2 rfl
  have hu_gt0 : 0 < u := lt_of_le_of_lt (Real.sqrt_nonneg _) hu_gt_lo
  have h1_2t : 0 < 1 - 2 * t := by linarith only [hαk]
  let a : ℝ := u / α
  let b : ℝ := B * (2 - u) / α
  refine ⟨a, b, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg hu_gt0.le hα.le
  · exact div_le_div_of_nonneg_right hu_lt1.le hα.le
  · exact div_nonneg (by linarith only [hB_2u]) hα.le
  · have hden : α * b - 1 = B * (2 - u) - 1 := by dsimp [b]; rw [mul_div_cancel₀ _ hα.ne']
    have hnum_eq : 2 * k * b / (α * b - 1) = a ^ 2 := by
      have hu_eq : u ^ 2 * (B * (2 - u) - 1) = 2 * t * B * (2 - u) := sub_eq_zero.mp hu_root
      rw [hden, div_eq_iff (by linarith only [hB_2u] : B * (2 - u) - 1 ≠ 0)]
      have hα2 : α ^ 2 ≠ 0 := pow_ne_zero 2 hα.ne'
      apply mul_left_cancel₀ hα2
      have hαb : α * b = B * (2 - u) := by dsimp [b]; exact mul_div_cancel₀ _ hα.ne'
      have hαa : α * a = u := by dsimp [a]; exact mul_div_cancel₀ _ hα.ne'
      calc α ^ 2 * (2 * k * b)
          = 2 * (α * k) * (α * b) := by ring
        _ = 2 * t * (B * (2 - u)) := by rw [hαb]
        _ = u ^ 2 * (B * (2 - u) - 1) := by linarith only [hu_eq]
        _ = (α * a) ^ 2 * (B * (2 - u) - 1) := by rw [hαa]
        _ = α ^ 2 * (a ^ 2 * (B * (2 - u) - 1)) := by ring
    rw [hnum_eq, Real.sqrt_sq (div_nonneg hu_gt0.le hα.le)]
  · have hαa : α * a = u := by dsimp [a]; exact mul_div_cancel₀ _ hα.ne'
    rw [hαa]
    dsimp [b, B, w, t]
    rw [div_mul_eq_mul_div, div_div,
      show 6 * α * k = 6 * (α * k) by ring,
      show 2 * α * (1 - 2 * α * k) = 2 * (1 - 2 * (α * k)) * α by ring]
  · intro x y hx0 hx1 hy0 hxeq hyeq
    let u' : ℝ := α * x
    let v' : ℝ := α * y
    have hu'0 : 0 ≤ u' := mul_nonneg hα.le hx0
    have hu'1 : u' ≤ 1 := by
      dsimp [u']
      calc α * x ≤ α * (1 / α) := mul_le_mul_of_nonneg_left hx1 hα.le
        _ = 1 := mul_one_div_cancel hα.ne'
    have hv'eq : v' = B * (2 - u') := by
      dsimp [v', u', B, w, t]
      rw [hyeq, div_mul_eq_mul_div,
        show 6 * α * k = 6 * (α * k) by ring,
        show 2 * α * (1 - 2 * α * k) = α * (2 * (1 - 2 * (α * k))) by ring,
        ← mul_div_assoc, mul_div_mul_left _ _ hα.ne']
    have hv'1 : 1 < v' := by
      rw [hv'eq]
      have h2u' : 1 ≤ 2 - u' := by linarith only [hu'1]
      calc (1 : ℝ) < 3 / 2 := by norm_num
        _ < B := hB_gt
        _ = B * 1 := (mul_one B).symm
        _ ≤ B * (2 - u') := mul_le_mul_of_nonneg_left h2u' (by linarith only [hB_gt])
    have hden' : 0 < α * y - 1 := by
      have : α * y - 1 = v' - 1 := rfl
      linarith only [this, hv'1]
    have hx2_eq : x ^ 2 = 2 * k * y / (α * y - 1) := by
      have harg : 0 ≤ 2 * k * y / (α * y - 1) := div_nonneg (mul_nonneg (by positivity) hy0) hden'.le
      have := congr_arg (· ^ 2) hxeq
      rwa [Real.sq_sqrt harg] at this
    have hgu' : u' ^ 2 * (B * (2 - u') - 1) - 2 * t * B * (2 - u') = 0 := by
      rw [mul_assoc (2 * t) B (2 - u'), ← hv'eq]
      have hden_ne : v' - 1 ≠ 0 := by linarith only [hv'1]
      have hu'2 : u' ^ 2 = 2 * t * v' / (v' - 1) := by
        dsimp [u', v', t]
        rw [mul_pow, hx2_eq, mul_div_assoc']
        congr 1
        ring
      have hmul : u' ^ 2 * (v' - 1) = 2 * t * v' := (eq_div_iff hden_ne).mp hu'2
      exact sub_eq_zero.mpr hmul
    have hu'_eq : u' = u := hg_uniq u' hu'0 hu'1 hgu'
    have hxa : x = a := by
      calc x = (α * x) / α := (mul_div_cancel_left₀ x hα.ne').symm
        _ = u / α := by rw [show α * x = u' from rfl, hu'_eq]
    have hyb : y = b := by
      have hvy : v' = B * (2 - u) := by rwa [hu'_eq] at hv'eq
      calc y = (α * y) / α := (mul_div_cancel_left₀ y hα.ne').symm
        _ = B * (2 - u) / α := by rw [show α * y = v' from rfl, hvy]
    exact ⟨hxa, hyb⟩
  · have hsqrt_eq : Real.sqrt (2 * k / α) = Real.sqrt (2 * t) / α := by
      have h1 : 2 * k / α = (2 * t) / α ^ 2 := by
        dsimp [t]; rw [sq, show 2 * (α * k) = α * (2 * k) by ring, mul_div_mul_left _ _ hα.ne']
      rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hα.le]
    rw [hsqrt_eq]
    exact div_lt_div_of_pos_right hu_gt_lo hα
  · have hsqrt_eq : Real.sqrt (k / α) = s / α := by
      have h1 : k / α = t / α ^ 2 := by
        dsimp [t]; rw [sq, mul_div_mul_left _ _ hα.ne']
      rw [h1, Real.sqrt_div ht0.le, Real.sqrt_sq hα.le]
    rw [hsqrt_eq]
    calc a = u / α := rfl
      _ < ((177 / 100 : ℝ) * s) / α := div_lt_div_of_pos_right hu_lt_s hα
      _ = (177 / 100 : ℝ) * (s / α) := by ring
  · exact div_lt_div_of_pos_right hB_2u hα
