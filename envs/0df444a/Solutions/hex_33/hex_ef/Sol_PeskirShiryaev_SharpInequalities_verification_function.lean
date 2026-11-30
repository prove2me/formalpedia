-- Prove2me | solution 1 for PeskirShiryaev.SharpInequalities.verification_function
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:15:46.520107+00:00
-- url     : https://prove2.me/submissions/68c3ad97-5350-4ddd-a067-447537913db8

import Definitions.hex_1f.hex_4c.Def_PeskirShiryaev_SharpInequalities_submartingaleSetting
open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

namespace PeskirShiryaev.SharpInequalities.VF

lemma key (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y) : y * (Real.log a - Real.log y) ≤ a - y := by
  rcases hy.eq_or_lt with h | h
  · subst h; simp only [zero_mul, sub_zero]; exact ha.le
  · have h1 := Real.log_le_sub_one_of_pos (div_pos ha h)
    rw [Real.log_div ha.ne' h.ne'] at h1
    have h2 : y * (Real.log a - Real.log y) ≤ y * (a / y - 1) := mul_le_mul_of_nonneg_left h1 h.le
    have h3 : y * (a / y - 1) = a - y := by field_simp
    linarith

variable {c : ℝ}

lemma alpha_pos (hc : 1 < c) : 0 < alpha c := by unfold alpha; apply div_pos <;> linarith
lemma alpha_lt_one (hc : 1 < c) : alpha c < 1 := by
  unfold alpha; rw [div_lt_one (by linarith)]; linarith
lemma c_alpha (hc : 1 < c) : c * alpha c = c - 1 := by
  unfold alpha; field_simp
lemma vStar_pos (hc : 1 < c) : 0 < vStar c := by
  unfold vStar; apply div_pos (by linarith); exact mul_pos (Real.exp_pos 1) (by linarith)
lemma alpha_vStar (hc : 1 < c) : alpha c * vStar c = Real.exp (-1) := by
  have h1 : c - 1 ≠ 0 := by linarith
  have h2 : c ≠ 0 := by linarith
  have h3 := Real.exp_pos 1
  rw [Real.exp_neg]; unfold alpha vStar; field_simp
lemma log_alpha_vStar (hc : 1 < c) : Real.log (alpha c * vStar c) = -1 := by
  rw [alpha_vStar hc, Real.log_exp]
lemma log_alpha_mul (hc : 1 < c) {t : ℝ} (ht : 0 < t) :
    Real.log (alpha c * t) = Real.log (alpha c) + Real.log t :=
  Real.log_mul (alpha_pos hc).ne' ht.ne'

noncomputable def Ll (c y s : ℝ) : ℝ :=
  c * max s (vStar c) - c * y - c * y * Real.log (alpha c * max s (vStar c))
noncomputable def hl (c s : ℝ) : ℝ := -(c * (1 + Real.log (alpha c * max s (vStar c))))

lemma hl_meas : Measurable (hl c) := by unfold hl; fun_prop

lemma log_bar_ge (hc : 1 < c) (s : ℝ) : -1 ≤ Real.log (alpha c * max s (vStar c)) := by
  rw [← log_alpha_vStar hc]
  apply Real.log_le_log (mul_pos (alpha_pos hc) (vStar_pos hc))
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (alpha_pos hc).le

lemma hl_nonpos (hc : 1 < c) (s : ℝ) : hl c s ≤ 0 := by
  unfold hl; have := log_bar_ge hc s
  have : 0 ≤ c * (1 + Real.log (alpha c * max s (vStar c))) := mul_nonneg (by linarith) (by linarith)
  linarith

lemma hl_bound (hc : 1 < c) (s : ℝ) (hs : 0 ≤ s) :
    -hl c s ≤ c * (1 + |Real.log (vStar c)|) * (1 + max (Real.log s) 0) := by
  have hv := vStar_pos hc
  have hb : 0 < max s (vStar c) := lt_of_lt_of_le hv (le_max_right _ _)
  unfold hl
  rw [neg_neg, log_alpha_mul hc hb]
  have hla : Real.log (alpha c) < 0 := Real.log_neg (alpha_pos hc) (alpha_lt_one hc)
  have hM : 0 ≤ max (Real.log s) 0 := le_max_right _ _
  have hL : 0 ≤ |Real.log (vStar c)| := abs_nonneg _
  have hls : Real.log (max s (vStar c)) ≤ max (Real.log s) 0 + |Real.log (vStar c)| := by
    rcases le_total s (vStar c) with h | h
    · rw [max_eq_right h]; linarith [le_abs_self (Real.log (vStar c))]
    · rw [max_eq_left h]; linarith [le_max_left (Real.log s) 0]
  have hc0 : 0 ≤ c := by linarith
  nlinarith [mul_nonneg (mul_nonneg hc0 hL) hM]

lemma Ll_affine (y y' s : ℝ) : Ll c y' s = Ll c y s + hl c s * (y' - y) := by
  unfold Ll hl; ring

lemma high_major (hc : 1 < c) {y s σ : ℝ} (hy : 0 ≤ y) (hsσ : s ≤ σ) (hσ : 0 < σ) :
    s - c * (y * Real.log y) ≤ c * σ - c * y - c * y * Real.log (alpha c * σ) := by
  have ha : 0 < alpha c * σ := mul_pos (alpha_pos hc) hσ
  have hk := key (alpha c * σ) y ha hy
  have hca : c * (alpha c * σ) = (c - 1) * σ := by rw [← mul_assoc, c_alpha hc]
  have hc0 : 0 ≤ c := by linarith
  have := mul_le_mul_of_nonneg_left hk hc0
  nlinarith

lemma Ll_major (hc : 1 < c) (y s : ℝ) (hy : 0 ≤ y) (hys : y ≤ s) :
    s - c * logarithmicCost LogCost.plain y ≤ Ll c y s := by
  show s - c * (y * Real.log y) ≤ _
  unfold Ll
  exact high_major hc hy (le_max_left _ _) (lt_of_lt_of_le (vStar_pos hc) (le_max_right _ _))

lemma high_mono (hc : 1 < c) {y σ τ : ℝ} (hσ : 0 < σ) (hστ : σ ≤ τ) (hτy : τ ≤ y) :
    c * τ - c * y - c * y * Real.log (alpha c * τ) ≤
      c * σ - c * y - c * y * Real.log (alpha c * σ) := by
  have hτ : 0 < τ := lt_of_lt_of_le hσ hστ
  rw [log_alpha_mul hc hτ, log_alpha_mul hc hσ]
  have hk := key σ τ hσ hτ.le
  have hlog : Real.log σ ≤ Real.log τ := Real.log_le_log hσ hστ
  have h1 : τ * (Real.log τ - Real.log σ) ≤ y * (Real.log τ - Real.log σ) :=
    mul_le_mul_of_nonneg_right hτy (by linarith)
  have hc0 : 0 ≤ c := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hc0, mul_le_mul_of_nonneg_left hk hc0]

lemma Ll_jump (hc : 1 < c) (s y : ℝ) (hs : 0 ≤ s) (hsy : s ≤ y) : Ll c y y ≤ Ll c y s := by
  unfold Ll
  rcases le_total y (vStar c) with h | h
  · rw [max_eq_right h, max_eq_right (hsy.trans h)]
  · rw [max_eq_left h]
    exact high_mono hc (lt_of_lt_of_le (vStar_pos hc) (le_max_right _ _))
      (max_le hsy h) le_rfl

lemma Ll_diag (hc : 1 < c) (x : ℝ) (hx : 0 ≤ x) :
    Ll c x x = boundConstant LogCost.plain x c := by
  unfold Ll; dsimp only [boundConstant]
  split_ifs with h
  · rw [max_eq_right h, log_alpha_vStar hc]
    unfold vStar; ring
  · push Not at h
    rw [max_eq_left h.le]
    have hx0 : 0 < x := lt_of_lt_of_le (vStar_pos hc) h.le
    have : c / (x * (c - 1)) = (alpha c * x)⁻¹ := by
      unfold alpha; field_simp
    rw [this, Real.log_inv]; ring

noncomputable def m (c s : ℝ) : ℝ := c + Real.log ((s - 1) * (c - 1))

noncomputable def Lp (c y s : ℝ) : ℝ :=
  if s ≤ uStar c then uStar c
  else if s ≤ sStar c then s + (1 - y) * m c s
  else c * s - c * y - c * y * Real.log (alpha c * s)

noncomputable def hp (c s : ℝ) : ℝ :=
  if s ≤ uStar c then 0
  else if s ≤ sStar c then -m c s
  else -(c * (1 + Real.log (alpha c * s)))

lemma one_lt_uStar (hc : 1 < c) : 1 < uStar c := by
  unfold uStar
  have : 0 < 1 / (Real.exp c * (c - 1)) :=
    div_pos one_pos (mul_pos (Real.exp_pos c) (by linarith))
  linarith

lemma uStar_le_sStar (hc : 1 < c) : uStar c ≤ sStar c := by
  unfold uStar sStar
  have h1 : 1 ≤ Real.exp c := Real.one_le_exp (by linarith)
  have hc1 : 0 < c - 1 := by linarith
  have : 1 / (Real.exp c * (c - 1)) ≤ 1 / (c - 1) := by
    apply one_div_le_one_div_of_le hc1; nlinarith
  have h2 : c / (c - 1) = 1 + 1 / (c - 1) := by field_simp; ring
  linarith

lemma m_uStar (hc : 1 < c) : m c (uStar c) = 0 := by
  unfold m uStar
  have hc1 : c - 1 ≠ 0 := by linarith
  have : (1 + 1 / (Real.exp c * (c - 1)) - 1) * (c - 1) = Real.exp (-c) := by
    rw [Real.exp_neg]; field_simp; ring
  rw [this, Real.log_exp]; ring

lemma m_sStar (hc : 1 < c) : m c (sStar c) = c := by
  unfold m sStar
  have hc1 : c - 1 ≠ 0 := by linarith
  have : (c / (c - 1) - 1) * (c - 1) = 1 := by field_simp; ring
  rw [this, Real.log_one]; ring

lemma alpha_sStar (hc : 1 < c) : alpha c * sStar c = 1 := by
  unfold alpha sStar
  have hc1 : c - 1 ≠ 0 := by linarith
  have : c ≠ 0 := by linarith
  field_simp

lemma m_mono (hc : 1 < c) {σ τ : ℝ} (hσ : 1 < σ) (h : σ ≤ τ) : m c σ ≤ m c τ := by
  unfold m
  have := Real.log_le_log (mul_pos (by linarith : (0:ℝ) < σ - 1) (by linarith : (0:ℝ) < c - 1))
    (mul_le_mul_of_nonneg_right (by linarith : σ - 1 ≤ τ - 1) (by linarith : (0:ℝ) ≤ c - 1))
  linarith

lemma m_range (hc : 1 < c) {s : ℝ} (h1 : uStar c ≤ s) (h2 : s ≤ sStar c) :
    0 ≤ m c s ∧ m c s ≤ c := by
  have hu := one_lt_uStar hc
  constructor
  · have := m_mono hc hu h1; rw [m_uStar hc] at this; exact this
  · have := m_mono hc (lt_of_lt_of_le hu h1) h2; rw [m_sStar hc] at this; exact this

lemma hp_meas : Measurable (hp c) := by
  unfold hp
  refine Measurable.ite measurableSet_Iic measurable_const ?_
  refine Measurable.ite measurableSet_Iic ?_ ?_
  · unfold m; fun_prop
  · fun_prop

lemma hp_nonpos (hc : 1 < c) (s : ℝ) : hp c s ≤ 0 := by
  unfold hp
  split_ifs with h1 h2
  · exact le_rfl
  · push Not at h1; linarith [(m_range hc h1.le h2).1]
  · push Not at h1 h2
    have : 0 < Real.log (alpha c * s) := by
      apply Real.log_pos
      have := mul_lt_mul_of_pos_left h2 (alpha_pos hc)
      rw [alpha_sStar hc] at this; exact this
    have : 0 ≤ c * (1 + Real.log (alpha c * s)) := mul_nonneg (by linarith) (by linarith)
    linarith

lemma sStar_gt_one (hc : 1 < c) : 1 < sStar c := lt_of_lt_of_le (one_lt_uStar hc) (uStar_le_sStar hc)

lemma hp_bound (hc : 1 < c) (s : ℝ) (hs : 0 ≤ s) :
    -hp c s ≤ c * (1 + max (Real.log s) 0) := by
  have hM : 0 ≤ max (Real.log s) 0 := le_max_right _ _
  have hc0 : 0 ≤ c := by linarith
  have hcM : 0 ≤ c * max (Real.log s) 0 := mul_nonneg hc0 hM
  unfold hp
  split_ifs with h1 h2
  · nlinarith
  · push Not at h1; have := (m_range hc h1.le h2).2; nlinarith
  · push Not at h1 h2
    have hs1 : 1 < s := lt_trans (sStar_gt_one hc) h2
    rw [neg_neg, log_alpha_mul hc (by linarith)]
    have hla : Real.log (alpha c) < 0 := Real.log_neg (alpha_pos hc) (alpha_lt_one hc)
    have : Real.log s ≤ max (Real.log s) 0 := le_max_left _ _
    nlinarith

lemma Lp_affine (y y' s : ℝ) : Lp c y' s = Lp c y s + hp c s * (y' - y) := by
  unfold Lp hp; split_ifs <;> ring

lemma plusCost_eq (y : ℝ) : logarithmicCost LogCost.plus y = y * max (Real.log y) 0 := rfl

lemma Lp_major (hc : 1 < c) (y s : ℝ) (hy : 0 ≤ y) (hys : y ≤ s) :
    s - c * logarithmicCost LogCost.plus y ≤ Lp c y s := by
  rw [plusCost_eq]
  have hc0 : 0 ≤ c := by linarith
  have hcost : 0 ≤ y * max (Real.log y) 0 := mul_nonneg hy (le_max_right _ _)
  have hccost : 0 ≤ c * (y * max (Real.log y) 0) := mul_nonneg hc0 hcost
  unfold Lp
  split_ifs with h1 h2
  · linarith
  · push Not at h1
    obtain ⟨hm0, hmc⟩ := m_range hc h1.le h2
    rcases le_total y 1 with hy1 | hy1
    · have : 0 ≤ (1 - y) * m c s := mul_nonneg (by linarith) hm0
      linarith
    · have hl : y - 1 ≤ y * Real.log y := by
        have := key 1 y one_pos hy; rw [Real.log_one] at this; linarith
      have hlp : 0 ≤ Real.log y := Real.log_nonneg hy1
      rw [max_eq_left hlp]
      nlinarith [mul_le_mul_of_nonneg_left hmc (by linarith : (0:ℝ) ≤ y - 1)]
  · push Not at h1 h2
    have hs1 : 1 < s := lt_trans (sStar_gt_one hc) h2
    have has : 1 < alpha c * s := by
      have := mul_lt_mul_of_pos_left h2 (alpha_pos hc); rw [alpha_sStar hc] at this; exact this
    rcases le_total 1 y with hy1 | hy1
    · rw [max_eq_left (Real.log_nonneg hy1)]
      exact high_major hc hy le_rfl (by linarith)
    · have hly : Real.log y ≤ 0 := Real.log_nonpos hy hy1
      rw [max_eq_right hly, mul_zero, mul_zero, sub_zero]
      have hlog := Real.log_le_sub_one_of_pos (by linarith : (0:ℝ) < alpha c * s)
      have hlpos : 0 < Real.log (alpha c * s) := Real.log_pos has
      have hca : c * (alpha c * s) = (c - 1) * s := by rw [← mul_assoc, c_alpha hc]
      have h3 : y * (1 + Real.log (alpha c * s)) ≤ 1 + Real.log (alpha c * s) := by
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left h3 hc0]

lemma mid_mono (hc : 1 < c) {y σ τ : ℝ} (hσ : 1 < σ) (hστ : σ ≤ τ) (hτy : τ ≤ y) :
    τ + (1 - y) * m c τ ≤ σ + (1 - y) * m c σ := by
  unfold m
  have hτ : 1 < τ := lt_of_lt_of_le hσ hστ
  have hc1 : (0:ℝ) < c - 1 := by linarith
  rw [Real.log_mul (by linarith) hc1.ne', Real.log_mul (by linarith) hc1.ne']
  have hk := key (σ - 1) (τ - 1) (by linarith) (by linarith)
  have hlog : Real.log (σ - 1) ≤ Real.log (τ - 1) := Real.log_le_log (by linarith) (by linarith)
  have h1 : (τ - 1) * (Real.log (τ - 1) - Real.log (σ - 1)) ≤
      (y - 1) * (Real.log (τ - 1) - Real.log (σ - 1)) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  nlinarith

lemma mid_at_u (hc : 1 < c) (y : ℝ) : uStar c + (1 - y) * m c (uStar c) = uStar c := by
  rw [m_uStar hc]; ring

lemma mid_at_s (hc : 1 < c) (y : ℝ) :
    sStar c + (1 - y) * m c (sStar c) =
      c * sStar c - c * y - c * y * Real.log (alpha c * sStar c) := by
  rw [m_sStar hc, alpha_sStar hc, Real.log_one]
  unfold sStar
  have hc1 : c - 1 ≠ 0 := by linarith
  field_simp; ring

lemma Lp_jump (hc : 1 < c) (s y : ℝ) (hs : 0 ≤ s) (hsy : s ≤ y) : Lp c y y ≤ Lp c y s := by
  have hu := one_lt_uStar hc
  have hus := uStar_le_sStar hc
  unfold Lp
  by_cases hy1 : y ≤ uStar c
  · rw [if_pos hy1, if_pos (hsy.trans hy1)]
  rw [if_neg hy1]; push Not at hy1
  by_cases hy2 : y ≤ sStar c
  · rw [if_pos hy2]
    by_cases hs1 : s ≤ uStar c
    · rw [if_pos hs1]
      have := mid_mono (y := y) hc hu hy1.le le_rfl
      rw [mid_at_u hc] at this; exact this
    · rw [if_neg hs1, if_pos (hsy.trans hy2)]; push Not at hs1
      exact mid_mono hc (lt_trans hu hs1) hsy le_rfl
  · rw [if_neg hy2]; push Not at hy2
    have hhigh : c * y - c * y - c * y * Real.log (alpha c * y) ≤
        sStar c + (1 - y) * m c (sStar c) := by
      rw [mid_at_s hc]
      exact high_mono hc (lt_trans zero_lt_one (sStar_gt_one hc)) hy2.le le_rfl
    by_cases hs1 : s ≤ uStar c
    · rw [if_pos hs1]
      have := mid_mono (y := y) hc hu hus hy2.le
      rw [mid_at_u hc] at this; linarith
    · rw [if_neg hs1]; push Not at hs1
      by_cases hs2 : s ≤ sStar c
      · rw [if_pos hs2]
        have := mid_mono (y := y) hc (lt_trans hu hs1) hs2 hy2.le
        linarith
      · rw [if_neg hs2]; push Not at hs2
        exact high_mono hc (lt_trans (lt_trans zero_lt_one (sStar_gt_one hc)) hs2) hsy le_rfl

lemma Lp_diag (hc : 1 < c) (x : ℝ) (hx : 0 ≤ x) :
    Lp c x x = boundConstant LogCost.plus x c := by
  unfold Lp; dsimp only [boundConstant]
  split_ifs with h1 h2
  · rfl
  · push Not at h1
    have hx1 : 1 < x := lt_trans (one_lt_uStar hc) h1
    unfold m
    rw [Real.log_mul (by linarith) (by linarith)]; ring
  · push Not at h1 h2
    have hx0 : 0 < x := lt_trans (lt_trans zero_lt_one (sStar_gt_one hc)) h2
    have : c / (x * (c - 1)) = (alpha c * x)⁻¹ := by
      unfold alpha; field_simp
    rw [this, Real.log_inv]; ring

end PeskirShiryaev.SharpInequalities.VF

open PeskirShiryaev.SharpInequalities PeskirShiryaev.SharpInequalities.VF in
theorem solution (k : LogCost) (c : ℝ) (hc : 1 < c) :
    ∃ (L : ℝ → ℝ → ℝ) (h : ℝ → ℝ) (A : ℝ),
      Measurable h ∧ (∀ s, h s ≤ 0) ∧
      (∀ s, 0 ≤ s → -h s ≤ A * (1 + max (Real.log s) 0)) ∧
      (∀ y y' s, L y' s = L y s + h s * (y' - y)) ∧
      (∀ y s, 0 ≤ y → y ≤ s → s - c * logarithmicCost k y ≤ L y s) ∧
      (∀ s y, 0 ≤ s → s ≤ y → L y y ≤ L y s) ∧
      (∀ x, 0 ≤ x → L x x = boundConstant k x c) := by
  cases k
  · exact ⟨Ll c, hl c, c * (1 + |Real.log (vStar c)|), hl_meas, hl_nonpos hc, hl_bound hc,
      Ll_affine, Ll_major hc, Ll_jump hc, Ll_diag hc⟩
  · exact ⟨Lp c, hp c, c, hp_meas, hp_nonpos hc, hp_bound hc, Lp_affine, Lp_major hc,
      Lp_jump hc, Lp_diag hc⟩
