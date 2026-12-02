-- Prove2me | solution 1 for KMeansTaper.Supplement.theorem_4_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:00:24.318726+00:00
-- url     : https://prove2.me/submissions/6eb1b8da-0bfd-469c-80c8-866c14ebbd3f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_05.hex_2d.Def_KMeansTaper_coefP
import Definitions.hex_8c.hex_e1.Def_KMeansTaper_SFI
import Definitions.hex_bd.hex_71.Def_KMeansTaper_c085
import Theorems.hex_75.hex_88.Thm_KMeansTaper_theorem_3_2

section
namespace KMeansTaper.Dev.Coef

open intervalIntegral MeasureTheory

noncomputable def Q (n : ℕ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ n * Real.exp (-(t * x))

lemma Q_cont_int (n : ℕ) (x : ℝ) :
    IntervalIntegrable (fun t : ℝ => t ^ n * Real.exp (-(t * x))) volume 0 1 := by
  apply Continuous.intervalIntegrable
  fun_prop

lemma Q_nonneg (n : ℕ) {x : ℝ} : 0 ≤ Q n x := by
  unfold Q
  apply intervalIntegral.integral_nonneg zero_le_one
  intro t ht
  have := ht.1
  positivity

/-- integration by parts -/
lemma ibp (x : ℝ) (g g' : ℝ → ℝ) (hg : ∀ t, HasDerivAt g (g' t) t) (hg' : Continuous g') (hgc : Continuous g) :
    ∫ t in (0 : ℝ)..1, (g' t - x * g t) * Real.exp (-(t * x)) = g 1 * Real.exp (-x) - g 0 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t => g t * Real.exp (-(t * x))) ((g' t - x * g t) * Real.exp (-(t * x))) t := by
    intro t _
    have h : HasDerivAt (fun y : ℝ => -(y * x)) (-x) t := by
      exact (((hasDerivAt_id t).mul_const x).neg).congr_deriv (by simp)
    have h2 := (hg t).mul h.exp
    exact h2.congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable
    have := hgc; have := hg'
    fun_prop)]
  simp

lemma R0 (x : ℝ) : x * Q 0 x = 1 - Real.exp (-x) := by
  have h := ibp x (fun _ => 1) (fun _ => 0) (fun t => hasDerivAt_const t 1) continuous_const continuous_const
  have e : ∫ t in (0 : ℝ)..1, ((fun _ : ℝ => (0:ℝ)) t - x * (fun _ : ℝ => (1:ℝ)) t) * Real.exp (-(t * x))
      = -(x * Q 0 x) := by
    have : ∀ t : ℝ, ((fun _ : ℝ => (0:ℝ)) t - x * (fun _ : ℝ => (1:ℝ)) t) * Real.exp (-(t * x))
        = -x * (t ^ 0 * Real.exp (-(t * x))) := by intro t; simp
    simp only [this]
    rw [intervalIntegral.integral_const_mul]
    simp [Q]
  rw [e] at h
  simp at h
  linarith

lemma R1 (x : ℝ) : Real.exp (-x) = Q 0 x - x * Q 1 x := by
  have h := ibp x (fun t => t) (fun _ => 1) (fun t => hasDerivAt_id' t) continuous_const continuous_id
  have e : ∫ t in (0 : ℝ)..1, ((fun _ : ℝ => (1:ℝ)) t - x * (fun t : ℝ => t) t) * Real.exp (-(t * x))
      = Q 0 x - x * Q 1 x := by
    have : ∀ t : ℝ, ((fun _ : ℝ => (1:ℝ)) t - x * (fun t : ℝ => t) t) * Real.exp (-(t * x))
        = t ^ 0 * Real.exp (-(t * x)) - x * (t ^ 1 * Real.exp (-(t * x))) := by intro t; simp; ring
    simp only [this]
    rw [intervalIntegral.integral_sub (Q_cont_int 0 x) ((Q_cont_int 1 x).const_mul x),
      intervalIntegral.integral_const_mul]
    rfl
  rw [e] at h
  simpa using h.symm

lemma m_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - Q 0 x - x * Q 1 x := by
  have h1 : 1 - Q 0 x = ∫ t in (0 : ℝ)..1, (1 - t ^ 0 * Real.exp (-(t * x))) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const (Q_cont_int 0 x)]
    simp [Q]
  have h2 : x * Q 1 x = ∫ t in (0 : ℝ)..1, x * (t ^ 1 * Real.exp (-(t * x))) := by
    rw [intervalIntegral.integral_const_mul]; rfl
  have : x * Q 1 x ≤ 1 - Q 0 x := by
    rw [h1, h2]
    apply intervalIntegral.integral_mono_on zero_le_one ((Q_cont_int 1 x).const_mul x)
      (by apply Continuous.intervalIntegrable; fun_prop)
    intro t ht
    have h0 := ht.1
    have hu : 0 ≤ t * x := mul_nonneg h0 hx
    have := Real.add_one_le_exp (t * x)
    have e : Real.exp (-(t * x)) * Real.exp (t * x) = 1 := by rw [← Real.exp_add]; simp
    have hp := Real.exp_pos (-(t * x))
    simp only [pow_zero, pow_one, one_mul]
    nlinarith
  linarith

lemma coefP_eq (x : ℝ) : coefP x = Q 1 x := by
  simp [coefP, Q]

lemma coefA_eq (κ x : ℝ) : coefA κ x = 1 + κ * (1 - Q 0 x) := by
  unfold coefA
  congr 2
  rw [intervalIntegral.integral_sub intervalIntegrable_const (by simpa using Q_cont_int 0 x)]
  simp [Q]

end KMeansTaper.Dev.Coef

namespace KMeansTaper

end KMeansTaper
end

section
namespace KMeansTaper.Dev.Four

open KMeansTaper.Dev.Coef

/-- One-index SFI configuration. -/
lemma sfi_one {κ c : ℝ} (h : SFI κ c) (q s ρ x y : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 < y) (hy1 : y ≤ 1) (hρ : 0 ≤ ρ)
    (hcon : q < 1 → ρ * (1 - c * coefP x * q) ≤ 2) :
    (1 - q) * (1 + 2 * ρ * (1 - c * coefP x * s) + ρ ^ 2 * (1 - (2 * (c * coefP x) - (c * coefP x) ^ 2) * s))
      + (1 + coefM κ x + κ * coefP x * y) * q + κ * coefP x * y * q
      + κ / 2 * coefP x * s * (1 - y * q) * (1 + 1)
      - (1 - q) * max (1 - (1 + coefM κ x + κ * coefP x * y) * 1) 0
      ≤ (1 + κ) + κ * (coefP x * (y - x) ^ 2 / y) := by
  have := h 1 (fun _ => 1) (fun _ => 1) (fun _ _ => q) (fun _ => s) (fun _ => ρ) x y
    (by intro i; norm_num) (by simp) (by intro i; norm_num) (by simp)
    (by intro t i; exact ⟨hq0, hq1⟩) (by intro i; exact ⟨hs0, hs1⟩) hx0 hx1 hy0 hy1
    (by intro i; exact hρ) (by intro t i hlt; have := hcon hlt; simp only [Real.sqrt_one]; linarith)
  simpa [sfiPhi, Fin.sum_univ_one] using this


lemma Q0_zero : Q 0 0 = 1 := by simp [Q]
lemma Q1_zero : Q 1 0 = 1 / 2 := by simp [Q]
lemma P_zero : coefP 0 = 1 / 2 := by rw [coefP_eq, Q1_zero]
lemma M_zero (κ : ℝ) : coefM κ 0 = 0 := by
  unfold coefM; rw [coefA_eq]; simp [coefB, P_zero, Q0_zero]

lemma lower_fail {c : ℝ} (hc : c < 3 - Real.sqrt 5) : ¬ SFI 8 c := by
  intro hS
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5n := Real.sqrt_nonneg 5
  have hδ : 0 < c ^ 2 - 6 * c + 4 := by nlinarith
  set δ := c ^ 2 - 6 * c + 4 with hδdef
  set y := min 1 (δ / 8) with hy
  have hy0 : 0 < y := lt_min one_pos (by positivity)
  have hy1 : y ≤ 1 := min_le_left _ _
  have hy2 : y ≤ δ / 8 := min_le_right _ _
  have h := sfi_one hS 0 1 2 0 y le_rfl zero_le_one zero_le_one le_rfl le_rfl zero_le_one hy0 hy1
    (by norm_num) (by intro _; simp [P_zero])
  rw [P_zero, M_zero] at h
  have hmax : max (1 - (1 + 0 + 8 * (1 / 2) * y) * 1) 0 = 0 := max_eq_right (by nlinarith)
  rw [hmax] at h
  have e : 1 / 2 * (y - 0) ^ 2 / y = y / 2 := by field_simp; ring
  rw [e] at h
  nlinarith

lemma P_one : coefP 1 = 1 - 2 / Real.exp 1 := by
  have h0 := R0 1
  have h1 := R1 1
  rw [coefP_eq]
  have : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; simp
  rw [this] at h0 h1
  have h2 : (2:ℝ) / Real.exp 1 = 2 * (1 / Real.exp 1) := by ring
  rw [h2]
  linarith

lemma Q0_one : Q 0 1 = 1 - 1 / Real.exp 1 := by
  have h0 := R0 1
  have : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; simp
  rw [this] at h0
  linarith

lemma M_one : coefM 8 1 = 24 / Real.exp 1 - 8 := by
  unfold coefM; rw [coefA_eq]
  simp only [coefB, P_one, Q0_one]
  field_simp
  ring

lemma poly_pos (lam K : ℝ) (hg : 0 < K - 9 + 12 * lam) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ lam * q < 1 ∧
      0 < (1 - q) * (1 + 2 / (1 - lam * q)) ^ 2 + K * q - 9 := by
  set g := K - 9 + 12 * lam with hgdef
  set hh := -8 * lam ^ 2 + 6 * lam - 2 * lam * K with hhdef
  set j := lam ^ 2 * (K - 1) with hjdef
  set T := |hh| + |j| + 1 with hT
  have hT0 : 0 < T := by positivity
  set q := min (1 / (2 * (|lam| + 1))) (g / (2 * T)) with hq
  have hq0 : 0 < q := lt_min (by positivity) (by positivity)
  have hq1 : q ≤ 1 / (2 * (|lam| + 1)) := min_le_left _ _
  have hq2 : q ≤ g / (2 * T) := min_le_right _ _
  have hlam1 : |lam| * q ≤ 1 / 2 := by
    have : |lam| * q ≤ |lam| * (1 / (2 * (|lam| + 1))) :=
      mul_le_mul_of_nonneg_left hq1 (abs_nonneg _)
    refine this.trans ?_
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [abs_nonneg lam]
  have hql : lam * q ≤ |lam| * q := mul_le_mul_of_nonneg_right (le_abs_self _) hq0.le
  have hu : 0 < 1 - lam * q := by linarith
  have hqle : q < 1 := by
    have : 1 / (2 * (|lam| + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [abs_nonneg lam]
    linarith
  refine ⟨q, hq0, hqle, by linarith, ?_⟩
  have key : ((1 - q) * (1 + 2 / (1 - lam * q)) ^ 2 + K * q - 9) * (1 - lam * q) ^ 2
      = g * q + hh * q ^ 2 + j * q ^ 3 := by
    have hu' : 1 - lam * q ≠ 0 := hu.ne'
    have hw : 2 / (1 - lam * q) * (1 - lam * q) = 2 := div_mul_cancel₀ _ hu'
    generalize 2 / (1 - lam * q) = w at hw ⊢
    have e : (1 + w) * (1 - lam * q) = 3 - lam * q := by linear_combination hw
    have e2 : ((1 - q) * (1 + w) ^ 2 + K * q - 9) * (1 - lam * q) ^ 2
        = (1 - q) * ((1 + w) * (1 - lam * q)) ^ 2 + (K * q - 9) * (1 - lam * q) ^ 2 := by ring
    rw [e2, e]
    simp only [hgdef, hhdef, hjdef]
    ring
  have hpos : 0 < g * q + hh * q ^ 2 + j * q ^ 3 := by
    have h1 : hh * q ^ 2 ≥ -(|hh| * q) * q := by
      nlinarith [neg_abs_le hh, sq_nonneg q]
    have h2 : j * q ^ 3 ≥ -(|j| * q) * q * q := by
      have : -|j| ≤ j := neg_abs_le j
      nlinarith [pow_pos hq0 3, mul_pos hq0 hq0]
    have h3 : q * q ≤ q := by nlinarith
    have hgq : T * q ≤ g / 2 := by
      have := mul_le_mul_of_nonneg_left hq2 hT0.le
      calc T * q ≤ T * (g / (2 * T)) := this
        _ = g / 2 := by field_simp
    have hgpos : 0 < g := hg
    have hj' : |j| * q * q * q ≤ |j| * q * q := by
      have : 0 ≤ |j| * q * q := by positivity
      nlinarith
    -- g q - |hh| q² - |j| q² ≥ g q - T q² ≥ g q/2
    have hA : |hh| * q * q + |j| * q * q ≤ T * q * q := by nlinarith [abs_nonneg hh, abs_nonneg j, mul_pos hq0 hq0]
    nlinarith [mul_pos hq0 hq0, mul_pos hq0 hgpos]
  have hu2 : 0 < (1 - lam * q) ^ 2 := by positivity
  by_contra hneg
  rw [not_lt] at hneg
  have := mul_nonpos_of_nonpos_of_nonneg hneg hu2.le
  linarith

lemma upper_fail {c : ℝ} (hc : 2 / (3 * (Real.exp 1 - 2)) < c) : ¬ SFI 8 c := by
  intro hS
  have he := Real.exp_one_gt_d9
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  set lam := c * coefP 1 with hlam
  set K := 1 + coefM 8 1 + 16 * coefP 1 with hK
  have hc' : 2 < 3 * (Real.exp 1 - 2) * c := by
    have h3 : 0 < 3 * (Real.exp 1 - 2) := by linarith
    rwa [div_lt_iff₀ h3, mul_comm] at hc
  have hg : 0 < K - 9 + 12 * lam := by
    have : K - 9 + 12 * lam = (12 * c * (Real.exp 1 - 2) - 8) / Real.exp 1 := by
      rw [hK, hlam, M_one, P_one]; field_simp; ring
    rw [this]
    apply div_pos _ hepos
    nlinarith
  obtain ⟨q, hq0, hq1, hlq, hpos⟩ := poly_pos lam K hg
  have hu : 0 < 1 - lam * q := by linarith
  have h := sfi_one hS q 0 (2 / (1 - lam * q)) 1 1 hq0.le hq1.le le_rfl zero_le_one zero_le_one
    le_rfl one_pos le_rfl (by positivity) (by
      intro _
      rw [← hlam]
      field_simp
      rfl)
  have hmax : max (1 - (1 + coefM 8 1 + 8 * coefP 1 * 1) * 1) 0 = 0 := by
    apply max_eq_right
    have h1 : 0 ≤ coefM 8 1 := by
      have := m_nonneg (x := 1) zero_le_one
      unfold coefM; rw [coefA_eq]; simp only [coefB, coefP_eq]; nlinarith
    have h2 : 0 ≤ coefP 1 := by rw [coefP_eq]; exact Q_nonneg 1
    nlinarith
  rw [hmax] at h
  rw [← hlam] at h
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_mul,
    mul_one, div_one] at h
  have e1 : (1 - q) * (1 + 2 * (2 / (1 - lam * q)) * (1 - 0) + (2 / (1 - lam * q)) ^ 2 * (1 - 0))
      = (1 - q) * (1 + 2 / (1 - lam * q)) ^ 2 := by ring
  rw [e1] at h
  have e2 : K * q = (1 + coefM 8 1 + 8 * coefP 1) * q + 8 * coefP 1 * q := by rw [hK]; ring
  linarith

end KMeansTaper.Dev.Four
end

section
namespace KMeansTaper
namespace Supplement

open KMeansTaper.Dev.Four

theorem chk_theorem_4_2 :
    let cstar : ℝ := 2 / (3 * (Real.exp 1 - 2))
    (∀ c : ℝ, cstar < c → ¬ SFI 8 c) ∧
    (∀ c : ℝ, (4641 : ℝ) / 5000 ≤ c → ¬ SFI 8 c) ∧
    ¬ SFI 8 1 ∧
    (∀ c : ℝ, c < 3 - Real.sqrt 5 → ¬ SFI 8 c) ∧
    SFI 8 (c085 : ℝ) := by
  intro cstar
  have he := Real.exp_one_gt_d9
  have hlt : cstar < 4641 / 5000 := by
    show 2 / (3 * (Real.exp 1 - 2)) < 4641 / 5000
    rw [div_lt_div_iff₀ (by nlinarith) (by norm_num)]
    nlinarith
  refine ⟨fun c hc => upper_fail hc, fun c hc => upper_fail (hlt.trans_le hc),
    upper_fail (hlt.trans (by norm_num)), fun c hc => lower_fail hc, theorem_3_2⟩

end Supplement
end KMeansTaper
end

theorem solution : type_of% @KMeansTaper.Supplement.chk_theorem_4_2 := @KMeansTaper.Supplement.chk_theorem_4_2
