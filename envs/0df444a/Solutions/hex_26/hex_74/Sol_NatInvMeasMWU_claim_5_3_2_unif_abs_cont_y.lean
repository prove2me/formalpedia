-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_unif_abs_cont_y
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:02:16.63454+00:00
-- url     : https://prove2.me/submissions/b6c9bf8d-81a5-4a37-a9db-344f1156c188

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts
import Theorems.hex_0d.hex_94.Thm_NatInvMeasMWU_claim_5_3_2_density_bound
import Theorems.hex_93.hex_73.Thm_NatInvMeasMWU_claim_5_3_2_local_inverse

set_option autoImplicit false

open MeasureTheory Set Metric
open scoped ENNReal

namespace RecAux

/-- `S` is `δ`-far from the five postcritical points. -/
def Far (q0 ql q5 q1 qf δ : ℝ) (S : Set ℝ) : Prop :=
  ∀ y ∈ S, δ ≤ |y - q0| ∧ δ ≤ |y - ql| ∧ δ ≤ |y - q5| ∧ δ ≤ |y - q1| ∧ δ ≤ |y - qf|

theorem succ_le2 (g : ℝ → ℝ) (K : Set ℝ) (hK : MapsTo g K K) (n : ℕ) (T T1 T2 : Set ℝ)
    (h : K ∩ g ⁻¹' T ⊆ T1 ∪ T2) :
    volume (K ∩ g^[n + 1] ⁻¹' T) ≤ volume (K ∩ g^[n] ⁻¹' T1) + volume (K ∩ g^[n] ⁻¹' T2) := by
  refine (measure_mono ?_).trans (measure_union_le _ _)
  intro x ⟨hxK, hxT⟩
  have h1 : g^[n] x ∈ K := hK.iterate n hxK
  have h2 : g (g^[n] x) ∈ T := by
    have : g^[n + 1] x = g (g^[n] x) := Function.iterate_succ_apply' g n x
    rw [← this]; exact hxT
  rcases h ⟨h1, h2⟩ with h3 | h3
  · exact Or.inl ⟨hxK, h3⟩
  · exact Or.inr ⟨hxK, h3⟩

theorem succ_le1 (g : ℝ → ℝ) (K : Set ℝ) (hK : MapsTo g K K) (n : ℕ) (T T1 : Set ℝ)
    (h : K ∩ g ⁻¹' T ⊆ T1) :
    volume (K ∩ g^[n + 1] ⁻¹' T) ≤ volume (K ∩ g^[n] ⁻¹' T1) := by
  have := succ_le2 g K hK n T T1 ∅ (by simpa using h)
  simpa using this

theorem zero_le (g : ℝ → ℝ) (K : Set ℝ) (p s : ℝ) :
    volume (K ∩ g^[0] ⁻¹' ball p s) ≤ ENNReal.ofReal (2 * s) := by
  refine (measure_mono inter_subset_right).trans ?_
  simp [Real.volume_ball]

theorem far_ball (g : ℝ → ℝ) (K : Set ℝ) (q0 ql q5 q1 qf L : ℝ) (hL : 0 ≤ L)
    (hD : ∀ (n : ℕ) (S : Set ℝ) (δ : ℝ), MeasurableSet S → 0 < δ → Far q0 ql q5 q1 qf δ S →
      volume (K ∩ g^[n] ⁻¹' S) ≤ ENNReal.ofReal (L / δ) * volume S)
    (d0 z r : ℝ) (hd0 : 0 < d0) (hz : Far q0 ql q5 q1 qf d0 {z}) (hr0 : 0 < r) (hr : r ≤ d0 / 2)
    (n : ℕ) : volume (K ∩ g^[n] ⁻¹' ball z r) ≤ ENNReal.ofReal (4 * L / d0 * r) := by
  have hfar : Far q0 ql q5 q1 qf (d0 / 2) (ball z r) := by
    intro y hy
    obtain ⟨e0, e1, e2, e3, e4⟩ := hz z rfl
    have hyz : |y - z| < r := by rw [← Real.dist_eq]; exact hy
    have key : ∀ q, d0 ≤ |z - q| → d0 / 2 ≤ |y - q| := by
      intro q hq
      have := abs_sub_abs_le_abs_sub (z - q) (y - q)
      have e : z - q - (y - q) = -(y - z) := by ring
      rw [e, abs_neg] at this
      linarith
    exact ⟨key _ e0, key _ e1, key _ e2, key _ e3, key _ e4⟩
  refine (hD n _ _ measurableSet_ball (by linarith) hfar).trans (le_of_eq ?_)
  rw [Real.volume_ball, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp
  ring

theorem le_sqrt_self {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : s ≤ √s := by
  have h := Real.sq_sqrt h0
  have h2 : √s ≤ 1 := Real.sqrt_le_one.mpr h1
  nlinarith [Real.sqrt_nonneg s]

theorem sqrt_sqrt_mul {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : √(√(x * y)) = √√x * √√y := by
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg _)]

theorem far_arith (L s e : ℝ) (hL : 0 ≤ L) (hs : 0 < s) (he : 0 < e) :
    ENNReal.ofReal (L / s) * ENNReal.ofReal (s * e / (2 * (L + 1))) ≤ ENNReal.ofReal (e / 2) := by
  rw [← ENNReal.ofReal_mul (div_nonneg hL hs.le)]
  apply ENNReal.ofReal_le_ofReal
  have hsne : s ≠ 0 := hs.ne'
  have : L / s * (s * e / (2 * (L + 1))) = L * e / (2 * (L + 1)) := by
    field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith

theorem main (g : ℝ → ℝ) (K : Set ℝ) (hK : MapsTo g K K)
    (q0 ql q5 q1 qf zr z1 z2 L C s0 d0 : ℝ) (hL : 0 ≤ L) (hC : 0 < C) (hs0 : 0 < s0)
    (hd0 : 0 < d0)
    (hD : ∀ (n : ℕ) (S : Set ℝ) (δ : ℝ), MeasurableSet S → 0 < δ → Far q0 ql q5 q1 qf δ S →
      volume (K ∩ g^[n] ⁻¹' S) ≤ ENNReal.ofReal (L / δ) * volume S)
    (hzr : Far q0 ql q5 q1 qf d0 {zr}) (hz1 : Far q0 ql q5 q1 qf d0 {z1})
    (hz2 : Far q0 ql q5 q1 qf d0 {z2})
    (hI : ∀ s, 0 < s → s ≤ s0 →
      K ∩ g ⁻¹' ball q0 s ⊆ ball zr (C * √s) ∧
      K ∩ g ⁻¹' ball ql s ⊆ ball q0 (C * s) ∪ ball z1 (C * s) ∧
      K ∩ g ⁻¹' ball q5 s ⊆ ball ql (C * √s) ∧
      K ∩ g ⁻¹' ball q1 s ⊆ ball q5 (C * s) ∪ ball z2 (C * s) ∧
      K ∩ g ⁻¹' ball qf s ⊆ ball qf (s / 2) ∪ ball q1 (C * s)) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set ℝ, MeasurableSet S → volume S < η →
      ∀ n : ℕ, volume (K ∩ g^[n] ⁻¹' S) ≤ ε := by
  set c := 4 * L / d0 with hc
  have hc0 : 0 ≤ c := by positivity
  have FB := far_ball g K q0 ql q5 q1 qf L hL hD d0
  have hsC : 0 ≤ √C := Real.sqrt_nonneg C
  have hssC : 0 ≤ √√C := Real.sqrt_nonneg _
  -- level q0
  have lev0 : ∃ ρ > 0, ∃ A ≥ 0, ∀ s, 0 < s → s ≤ ρ → ∀ n,
      volume (K ∩ g^[n] ⁻¹' ball q0 s) ≤ ENNReal.ofReal (A * √s) := by
    refine ⟨min (min s0 1) ((d0 / (2 * C)) ^ 2), by positivity, 2 + c * C, by positivity, ?_⟩
    intro s hs hsρ n
    have h1 : s ≤ s0 := hsρ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : s ≤ 1 := hsρ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : s ≤ (d0 / (2 * C)) ^ 2 := hsρ.trans (min_le_right _ _)
    have hsq : √s ≤ d0 / (2 * C) := Real.sqrt_le_iff.2 ⟨by positivity, h3⟩
    have hr : C * √s ≤ d0 / 2 := by
      rw [le_div_iff₀ (by positivity)] at hsq; nlinarith
    have hss := le_sqrt_self hs.le h2
    cases n with
    | zero =>
      exact (zero_le g K q0 s).trans (ENNReal.ofReal_le_ofReal (by
        nlinarith [Real.sqrt_nonneg s, mul_nonneg (mul_nonneg hc0 hC.le) (Real.sqrt_nonneg s)]))
    | succ n =>
      refine (succ_le1 g K hK n _ _ (hI s hs h1).1).trans ?_
      refine (FB zr (C * √s) hd0 hzr (by positivity) hr n).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [Real.sqrt_nonneg s]
  obtain ⟨ρ0, hρ0, A0, hA0, H0⟩ := lev0
  -- level ql
  have lev1 : ∃ ρ > 0, ∃ A ≥ 0, ∀ s, 0 < s → s ≤ ρ → ∀ n,
      volume (K ∩ g^[n] ⁻¹' ball ql s) ≤ ENNReal.ofReal (A * √s) := by
    refine ⟨min (min s0 1) (min (ρ0 / C) (d0 / (2 * C))), by positivity,
      2 + A0 * √C + c * C, by positivity, ?_⟩
    intro s hs hsρ n
    have h1 : s ≤ s0 := hsρ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : s ≤ 1 := hsρ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : s ≤ ρ0 / C := hsρ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : s ≤ d0 / (2 * C) := hsρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCs : C * s ≤ ρ0 := by rw [le_div_iff₀ hC] at h3; linarith
    have hCs' : C * s ≤ d0 / 2 := by rw [le_div_iff₀ (by positivity)] at h4; linarith
    have hss := le_sqrt_self hs.le h2
    cases n with
    | zero =>
      refine (zero_le g K ql s).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [Real.sqrt_nonneg s, mul_nonneg hA0 hsC, mul_nonneg hc0 hC.le]
    | succ n =>
      refine (succ_le2 g K hK n _ _ _ (hI s hs h1).2.1).trans ?_
      have e1 := H0 (C * s) (by positivity) hCs n
      have e2 := FB z1 (C * s) hd0 hz1 (by positivity) hCs' n
      refine (add_le_add e1 e2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.sqrt_mul hC.le]
      nlinarith [Real.sqrt_nonneg s, mul_nonneg hA0 hsC, mul_nonneg hc0 hC.le,
        mul_le_mul_of_nonneg_left hss (mul_nonneg hc0 hC.le)]
  obtain ⟨ρ1, hρ1, A1, hA1, H1⟩ := lev1
  -- level q5
  have lev2 : ∃ ρ > 0, ∃ A ≥ 0, ∀ s, 0 < s → s ≤ ρ → ∀ n,
      volume (K ∩ g^[n] ⁻¹' ball q5 s) ≤ ENNReal.ofReal (A * √√s) := by
    refine ⟨min (min s0 1) ((ρ1 / C) ^ 2), by positivity, 2 + A1 * √C, by positivity, ?_⟩
    intro s hs hsρ n
    have h1 : s ≤ s0 := hsρ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : s ≤ 1 := hsρ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : s ≤ (ρ1 / C) ^ 2 := hsρ.trans (min_le_right _ _)
    have hsq : √s ≤ ρ1 / C := Real.sqrt_le_iff.2 ⟨by positivity, h3⟩
    have hr : C * √s ≤ ρ1 := by rw [le_div_iff₀ hC] at hsq; linarith
    have hss := le_sqrt_self hs.le h2
    have hss2 := le_sqrt_self (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr h2)
    have hspos : 0 < √s := Real.sqrt_pos.2 hs
    cases n with
    | zero =>
      refine (zero_le g K q5 s).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [Real.sqrt_nonneg (√s), mul_nonneg hA1 hsC]
    | succ n =>
      refine (succ_le1 g K hK n _ _ (hI s hs h1).2.2.1).trans ?_
      refine (H1 (C * √s) (by positivity) hr n).trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sqrt_mul hC.le]
      nlinarith [Real.sqrt_nonneg (√s), mul_nonneg hA1 hsC]
  obtain ⟨ρ2, hρ2, A2, hA2, H2⟩ := lev2
  -- level q1
  have lev3 : ∃ ρ > 0, ∃ A ≥ 0, ∀ s, 0 < s → s ≤ ρ → ∀ n,
      volume (K ∩ g^[n] ⁻¹' ball q1 s) ≤ ENNReal.ofReal (A * √√s) := by
    refine ⟨min (min s0 1) (min (ρ2 / C) (d0 / (2 * C))), by positivity,
      2 + A2 * √√C + c * C, by positivity, ?_⟩
    intro s hs hsρ n
    have h1 : s ≤ s0 := hsρ.trans ((min_le_left _ _).trans (min_le_left _ _))
    have h2 : s ≤ 1 := hsρ.trans ((min_le_left _ _).trans (min_le_right _ _))
    have h3 : s ≤ ρ2 / C := hsρ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h4 : s ≤ d0 / (2 * C) := hsρ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hCs : C * s ≤ ρ2 := by rw [le_div_iff₀ hC] at h3; linarith
    have hCs' : C * s ≤ d0 / 2 := by rw [le_div_iff₀ (by positivity)] at h4; linarith
    have hss := le_sqrt_self hs.le h2
    have hss2 := le_sqrt_self (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr h2)
    cases n with
    | zero =>
      refine (zero_le g K q1 s).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [Real.sqrt_nonneg (√s), mul_nonneg hA2 hssC, mul_nonneg hc0 hC.le]
    | succ n =>
      refine (succ_le2 g K hK n _ _ _ (hI s hs h1).2.2.2.1).trans ?_
      have e1 := H2 (C * s) (by positivity) hCs n
      have e2 := FB z2 (C * s) hd0 hz2 (by positivity) hCs' n
      refine (add_le_add e1 e2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [sqrt_sqrt_mul hC.le hs.le]
      nlinarith [Real.sqrt_nonneg (√s), mul_nonneg hA2 hssC, mul_nonneg hc0 hC.le,
        mul_le_mul_of_nonneg_left (hss.trans hss2) (mul_nonneg hc0 hC.le)]
  obtain ⟨ρ3, hρ3, A3, hA3, H3⟩ := lev3
  -- level qf (repelling fixed point)
  set κ : ℝ := √√(1 / 2) with hκ
  have hκ0 : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ1 : κ < 1 := by
    rw [hκ, Real.sqrt_lt' one_pos, one_pow, Real.sqrt_lt' one_pos]; norm_num
  have lev4 : ∃ ρ > 0, ∃ A ≥ 0, ∀ n, ∀ s, 0 < s → s ≤ ρ →
      volume (K ∩ g^[n] ⁻¹' ball qf s) ≤ ENNReal.ofReal (A * √√s) := by
    set A4 := (2 + A3 * √√C) / (1 - κ) with hA4
    have hA4' : A4 * (1 - κ) = 2 + A3 * √√C := by
      rw [hA4]; field_simp [show (1 - κ) ≠ 0 by linarith]
    have hA4pos : 2 ≤ A4 := by
      have : 0 < 1 - κ := by linarith
      nlinarith [mul_nonneg hA3 hssC]
    refine ⟨min (min s0 1) (ρ3 / C), by positivity, A4, by linarith, ?_⟩
    intro n
    induction n with
    | zero =>
      intro s hs hsρ
      have h2 : s ≤ 1 := hsρ.trans ((min_le_left _ _).trans (min_le_right _ _))
      have hss := le_sqrt_self hs.le h2
      have hss2 := le_sqrt_self (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr h2)
      refine (zero_le g K qf s).trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [Real.sqrt_nonneg (√s)]
    | succ n ih =>
      intro s hs hsρ
      have h1 : s ≤ s0 := hsρ.trans ((min_le_left _ _).trans (min_le_left _ _))
      have h3 : s ≤ ρ3 / C := hsρ.trans (min_le_right _ _)
      have hCs : C * s ≤ ρ3 := by rw [le_div_iff₀ hC] at h3; linarith
      refine (succ_le2 g K hK n _ _ _ (hI s hs h1).2.2.2.2).trans ?_
      have e1 := ih (s / 2) (by positivity) (by linarith)
      have e2 := H3 (C * s) (by positivity) hCs n
      refine (add_le_add e1 e2).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [sqrt_sqrt_mul hC.le hs.le, div_eq_mul_one_div s 2, sqrt_sqrt_mul hs.le (by norm_num)]
      have : 0 ≤ √√s := Real.sqrt_nonneg _
      rw [← hκ]
      nlinarith [mul_nonneg hA3 hssC]
  obtain ⟨ρ4, hρ4, A4, hA4, H4⟩ := lev4
  -- combine
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact ⟨1, one_pos, fun S _ _ n => hεt ▸ le_top⟩
  set e := ε.toReal with he
  have he0 : 0 < e := ENNReal.toReal_pos hε.ne' hεt
  clear_value e
  set A := A0 + A1 + A2 + A3 + A4 with hA
  have hA0' : 0 ≤ A := by positivity
  set t := e / (2 * (A + 1)) with ht
  have ht0 : 0 < t := by positivity
  set s := min (min (min ρ0 ρ1) (min ρ2 ρ3)) (min ρ4 (min 1 (t ^ 4))) with hs
  have hs0' : 0 < s := by positivity
  have hsr0 : s ≤ ρ0 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hsr1 : s ≤ ρ1 := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsr2 : s ≤ ρ2 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hsr3 : s ≤ ρ3 := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hsr4 : s ≤ ρ4 := (min_le_right _ _).trans (min_le_left _ _)
  have hs1 : s ≤ 1 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hst : s ≤ t ^ 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  clear_value s
  have hss := le_sqrt_self hs0'.le hs1
  have hss2 := le_sqrt_self (Real.sqrt_nonneg s) (Real.sqrt_le_one.mpr hs1)
  have hsst : √√s ≤ t := by
    have : √√(t ^ 4) = t := by
      rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity), Real.sqrt_sq ht0.le]
    rw [← this]
    exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt hst)
  have hU : A0 * √s + A1 * √s + A2 * √√s + A3 * √√s + A4 * √√s ≤ e / 2 := by
    have h1 : A0 * √s + A1 * √s + A2 * √√s + A3 * √√s + A4 * √√s ≤ A * t := by
      have q1 : √s ≤ t := hss2.trans hsst
      have f0 := mul_le_mul_of_nonneg_left q1 hA0
      have f1 := mul_le_mul_of_nonneg_left q1 hA1
      have f2 := mul_le_mul_of_nonneg_left hsst hA2
      have f3 := mul_le_mul_of_nonneg_left hsst hA3
      have f4 := mul_le_mul_of_nonneg_left hsst hA4
      have : A * t = A0 * t + A1 * t + A2 * t + A3 * t + A4 * t := by rw [hA]; ring
      linarith
    have h2 : A * t ≤ e / 2 := by
      rw [ht, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  refine ⟨ENNReal.ofReal (s * e / (2 * (L + 1))), by
    rw [ENNReal.ofReal_pos]; positivity, fun S hS hSv n => ?_⟩
  set B : Set ℝ := ball q0 s ∪ ball ql s ∪ ball q5 s ∪ ball q1 s ∪ ball qf s with hB
  have hBm : MeasurableSet B :=
    (((measurableSet_ball.union measurableSet_ball).union measurableSet_ball).union
      measurableSet_ball).union measurableSet_ball
  have hfar : Far q0 ql q5 q1 qf s (S \ B) := by
    intro y ⟨_, hyB⟩
    simp only [hB, mem_union, not_or, mem_ball, Real.dist_eq, not_lt] at hyB
    exact ⟨hyB.1.1.1.1, hyB.1.1.1.2, hyB.1.1.2, hyB.1.2, hyB.2⟩
  have hfarb := hD n (S \ B) s (hS.diff hBm) hs0' hfar
  have hsub : K ∩ g^[n] ⁻¹' S ⊆ (K ∩ g^[n] ⁻¹' (S \ B)) ∪ (K ∩ g^[n] ⁻¹' ball q0 s) ∪
      (K ∩ g^[n] ⁻¹' ball ql s) ∪ (K ∩ g^[n] ⁻¹' ball q5 s) ∪ (K ∩ g^[n] ⁻¹' ball q1 s) ∪
      (K ∩ g^[n] ⁻¹' ball qf s) := by
    intro x ⟨hxK, hxS⟩
    by_cases hxB : g^[n] x ∈ B
    · simp only [hB, mem_union] at hxB
      rcases hxB with (((h | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hxK, h⟩))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hxK, h⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨hxK, h⟩))
      · exact Or.inl (Or.inr ⟨hxK, h⟩)
      · exact Or.inr ⟨hxK, h⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hxK, hxS, hxB⟩))))
  have e0 := H0 s hs0' hsr0 n
  have e1 := H1 s hs0' hsr1 n
  have e2 := H2 s hs0' hsr2 n
  have e3 := H3 s hs0' hsr3 n
  have e4 := H4 n s hs0' hsr4
  have efar : volume (K ∩ g^[n] ⁻¹' (S \ B)) ≤ ENNReal.ofReal (e / 2) := by
    refine hfarb.trans ?_
    calc ENNReal.ofReal (L / s) * volume (S \ B)
        ≤ ENNReal.ofReal (L / s) * ENNReal.ofReal (s * e / (2 * (L + 1))) := by
          gcongr
          exact (measure_mono sdiff_subset).trans hSv.le
      _ ≤ ENNReal.ofReal (e / 2) := far_arith L s e hL hs0' he0
  calc volume (K ∩ g^[n] ⁻¹' S)
      ≤ volume (K ∩ g^[n] ⁻¹' (S \ B)) + volume (K ∩ g^[n] ⁻¹' ball q0 s) +
        volume (K ∩ g^[n] ⁻¹' ball ql s) + volume (K ∩ g^[n] ⁻¹' ball q5 s) +
        volume (K ∩ g^[n] ⁻¹' ball q1 s) + volume (K ∩ g^[n] ⁻¹' ball qf s) := by
        refine (measure_mono hsub).trans ?_
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
        exact measure_union_le _ _
    _ ≤ ENNReal.ofReal (e / 2) + ENNReal.ofReal (A0 * √s) + ENNReal.ofReal (A1 * √s) +
        ENNReal.ofReal (A2 * √√s) + ENNReal.ofReal (A3 * √√s) + ENNReal.ofReal (A4 * √√s) := by
        gcongr
    _ = ENNReal.ofReal (e / 2 + A0 * √s + A1 * √s + A2 * √√s + A3 * √√s + A4 * √√s) := by
        rw [ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add, ENNReal.ofReal_add,
          ENNReal.ofReal_add] <;> positivity
    _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal (by linarith)
    _ = ε := by rw [he]; exact ENNReal.ofReal_toReal hεt

end RecAux

open RecAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ η : ℝ≥0∞, 0 < η ∧ ∀ S : Set ℝ, MeasurableSet S → volume S < η →
      ∀ n : ℕ, volume (Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ (Fconj a b)^[n] ⁻¹' S) ≤ ε := by
  obtain ⟨hyl, hyr, h01, h1l, hlf, hf0, hr5, hFf, hm1, hm2, hm3, hK⟩ :=
    claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  obtain ⟨s₀, C, z₁, z₂, hs₀, hC, hz1a, hz1b, hz1f, hz2a, hz2b, hz2f, hI⟩ :=
    claim_5_3_2_local_inverse a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  have hD := claim_5_3_2_density_bound a b ha₁ ha₂ hb₁ hb₂ h₂ h₃
  set p0 := Fconj a b (yr a)
  set p5 := Fconj a b (yl a)
  set p1 := Fconj a b p5
  set f := yf a b
  set l := yl a
  set r := yr a
  have ne : ∀ x y : ℝ, x ≠ y → 0 < |x - y| := fun x y h => abs_pos.2 (sub_ne_zero.2 h)
  -- distances of the three auxiliary points to the postcritical set
  set d0 : ℝ := min (min (min (|r - p0|) (|r - l|)) (min (|r - p5|) (|r - p1|)))
    (min (min (|r - f|) (min (|z₁ - p0|) (|z₁ - l|)))
      (min (min (|z₁ - p5|) (|z₁ - p1|)) (min (|z₁ - f|)
        (min (min (|z₂ - p0|) (|z₂ - l|)) (min (|z₂ - p5|) (min (|z₂ - p1|) (|z₂ - f|))))))) with hd0
  have hd0pos : 0 < d0 := by
    have h1 := ne r p0 (by linarith)
    have h2 := ne r l (by linarith)
    have h3 := ne r p5 (by linarith)
    have h4 := ne r p1 (by linarith)
    have h5 := ne r f (by linarith)
    have h6 := ne z₁ p0 (by linarith)
    have h7 := ne z₁ l (by linarith)
    have h8 := ne z₁ p5 (by linarith)
    have h9 := ne z₁ p1 (by linarith)
    have h10 := ne z₁ f hz1f
    have h11 := ne z₂ p0 (by linarith)
    have h12 := ne z₂ l (by linarith)
    have h13 := ne z₂ p5 (by linarith)
    have h14 := ne z₂ p1 (by linarith)
    have h15 := ne z₂ f hz2f
    simp only [hd0, lt_min_iff, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
      and_self]
  have hzr : Far p0 l p5 p1 f d0 {r} := by
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    simp only [hd0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [min_le_iff, le_refl, true_or, or_true]
  have hz1 : Far p0 l p5 p1 f d0 {z₁} := by
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    simp only [hd0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [min_le_iff, le_refl, true_or, or_true]
  have hz2 : Far p0 l p5 p1 f d0 {z₂} := by
    intro y hy
    rw [mem_singleton_iff] at hy
    subst hy
    simp only [hd0]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [min_le_iff, le_refl, true_or, or_true]
  exact main (Fconj a b) (Icc p0 p5) hK p0 l p5 p1 f r z₁ z₂ (p5 - p0) C s₀ d0
    (by linarith) hC hs₀ hd0pos (fun n S δ hS hδ hF => hD n S δ hS hδ hF) hzr hz1 hz2 hI
