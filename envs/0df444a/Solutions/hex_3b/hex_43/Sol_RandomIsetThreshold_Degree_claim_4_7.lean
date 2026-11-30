-- Prove2me | solution 1 for RandomIsetThreshold.Degree.claim_4_7
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:55:44.70051+00:00
-- url     : https://prove2.me/submissions/8bec5df6-ace3-4550-87b6-d0f8069e736f

import Mathlib
import Definitions.hex_cc.hex_d7.Def_RandomIsetThreshold_Degree_Hypergraph
open MeasureTheory
open scoped ENNReal BigOperators
namespace RandomIsetThreshold.Degree.C47
noncomputable def Aval (n r : ℕ) (p : ℝ) : ℝ :=
  (Nat.factorial (r - 2) : ℝ) * Real.log ((n : ℝ) ^ (r - 1) * p) / (-Real.log (1 - p))
lemma exp_cast (r : ℕ) (hr : 2 ≤ r) : (1 / ((r : ℝ) - 1)) = (((r - 1 : ℕ) : ℝ))⁻¹ := by
  rw [Nat.cast_sub (by omega)]; simp
lemma scale_eq (n r : ℕ) (p : unitInterval) :
    scale n r p = (Aval n r p) ^ (1 / ((r : ℝ) - 1)) := rfl
lemma scale_pow (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (hA : 0 ≤ Aval n r p) :
    scale n r p ^ (r - 1) = Aval n r p := by
  rw [scale_eq, exp_cast r hr]
  exact Real.rpow_inv_natCast_pow hA (by omega)
lemma scale_nonneg (n r : ℕ) (p : unitInterval) (hA : 0 ≤ Aval n r p) :
    0 ≤ scale n r p := by
  rw [scale_eq]; exact Real.rpow_nonneg hA _
lemma le_scale (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (M : ℝ) (hM : 0 ≤ M)
    (h : M ^ (r - 1) ≤ Aval n r p) : M ≤ scale n r p := by
  have hA : 0 ≤ Aval n r p := le_trans (pow_nonneg hM _) h
  rw [scale_eq, exp_cast r hr]
  calc M = (M ^ (r - 1)) ^ (((r - 1 : ℕ) : ℝ))⁻¹ :=
        (Real.pow_rpow_inv_natCast hM (by omega)).symm
    _ ≤ _ := Real.rpow_le_rpow (pow_nonneg hM _) h (by positivity)
lemma fact_ge_one (r : ℕ) : (1 : ℝ) ≤ (Nat.factorial (r - 2) : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
lemma dense_bound (n r : ℕ) (hr : 2 ≤ r) (hn : 4 ≤ n) (p ξ : ℝ) (hξ : 0 < ξ)
    (hp1 : 1 / 2 ≤ p) (hp2 : p ≤ 1 - Real.rpow (n : ℝ) (-ξ)) :
    1 / (2 * ξ) ≤ Aval n r p := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlogn : 0 < Real.log n := Real.log_pos (by linarith)
  have hpos : 0 < Real.rpow (n : ℝ) (-ξ) := Real.rpow_pos_of_pos hn0 _
  have h1p : 0 < 1 - p := by linarith
  have h1p' : 1 - p < 1 := by linarith
  have hy : -Real.log (1 - p) ≤ ξ * Real.log n := by
    have : Real.log (Real.rpow (n : ℝ) (-ξ)) ≤ Real.log (1 - p) :=
      Real.log_le_log hpos (by linarith)
    rw [Real.rpow_eq_pow, Real.log_rpow hn0] at this
    linarith
  have hy0 : 0 < -Real.log (1 - p) := by
    have := Real.log_neg h1p h1p'; linarith
  have hns : (n : ℝ) ≤ (n : ℝ) ^ (r - 1) := le_self_pow₀ (by linarith) (by omega)
  have hx : Real.log n / 2 ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := by
    have h2 : (n : ℝ) / 2 ≤ (n : ℝ) ^ (r - 1) * p := by nlinarith
    have h3 : Real.log ((n : ℝ) / 2) ≤ Real.log ((n : ℝ) ^ (r - 1) * p) :=
      Real.log_le_log (by linarith) h2
    have h4 : Real.log ((n : ℝ) / 2) = Real.log n - Real.log 2 :=
      Real.log_div (by linarith) (by norm_num)
    have h5 : Real.log 4 ≤ Real.log n := Real.log_le_log (by norm_num) hn'
    have h6 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith
  have hF := fact_ge_one r
  unfold Aval
  rw [le_div_iff₀ hy0]
  have hxx : 0 ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := le_trans (by positivity) hx
  calc 1 / (2 * ξ) * -Real.log (1 - p) ≤ 1 / (2 * ξ) * (ξ * Real.log n) := by
        apply mul_le_mul_of_nonneg_left hy; positivity
    _ = Real.log n / 2 := by field_simp
    _ ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := hx
    _ ≤ _ := le_mul_of_one_le_left hxx hF
lemma sparse_bound1 (n r : ℕ) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hx : 0 ≤ Real.log ((n : ℝ) ^ (r - 1) * p)) :
    Real.log ((n : ℝ) ^ (r - 1) * p) / (2 * p) ≤ Aval n r p := by
  have h1p : 0 < 1 - p := by linarith
  have hy : -Real.log (1 - p) ≤ 2 * p := by
    have := Real.one_sub_inv_le_log_of_pos h1p
    have h2 : p / (1 - p) ≤ 2 * p := by
      rw [div_le_iff₀ h1p]; nlinarith
    have h3 : 1 - (1 - p)⁻¹ = -(p / (1 - p)) := by field_simp; ring
    linarith
  have hy0 : 0 < -Real.log (1 - p) := by
    have := Real.log_neg h1p (by linarith); linarith
  have hF := fact_ge_one (r)
  unfold Aval
  calc Real.log ((n : ℝ) ^ (r - 1) * p) / (2 * p)
      ≤ Real.log ((n : ℝ) ^ (r - 1) * p) / (-Real.log (1 - p)) :=
        div_le_div_of_nonneg_left hx hy0 hy
    _ ≤ _ := by
        apply div_le_div_of_nonneg_right _ hy0.le
        exact le_mul_of_one_le_left hx hF
lemma sparse_bound2 (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1 / 2)
    (hx : 1 ≤ Real.log ((n : ℝ) ^ (r - 1) * p)) :
    Real.log n / 2 ≤ Aval n r p := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set x := Real.log ((n : ℝ) ^ (r - 1) * p) with hxdef
  have hA := sparse_bound1 n r p hp0 hp1 (by linarith)
  refine le_trans ?_ hA
  have key : Real.log n ≤ x / p := by
    have hlp : Real.log (1 / p) ≤ 1 / p - 1 := Real.log_le_sub_one_of_pos (by positivity)
    have hsum : x + Real.log (1 / p) = (r - 1 : ℕ) * Real.log n := by
      rw [hxdef, ← Real.log_mul (by positivity) (by positivity)]
      rw [show (n : ℝ) ^ (r - 1) * p * (1 / p) = (n : ℝ) ^ (r - 1) by field_simp]
      rw [Real.log_pow]
    have hr1 : (1 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ r - 1)
    have hlogn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
    have h1 : x / p = x + x * (1 / p - 1) := by field_simp; ring
    have h2 : 1 / p - 1 ≤ x * (1 / p - 1) := by
      have : 0 ≤ 1 / p - 1 := by
        rw [sub_nonneg, le_div_iff₀ hp0]; linarith
      nlinarith
    nlinarith
  rw [le_div_iff₀ (by positivity)]
  have : x / p * p = x := by field_simp
  nlinarith
end RandomIsetThreshold.Degree.C47
namespace RandomIsetThreshold.Degree.C47
lemma pos_of_regime (n r : ℕ) (hn : 1 ≤ n) (p : unitInterval) (d ξ : ℝ) (hd : 0 < d)
    (h : Regime n r p d ξ) : 0 < (p : ℝ) ∧ d ≤ (n : ℝ) ^ (r - 1) * p := by
  have hn0 : (0 : ℝ) < (n : ℝ) ^ (r - 1) := by
    have : (0 : ℝ) < n := by exact_mod_cast hn
    positivity
  have h1 := h.1
  rw [div_le_iff₀ hn0] at h1
  refine ⟨?_, by linarith⟩
  by_contra hc
  push Not at hc
  nlinarith
lemma scale_ge_of (n r : ℕ) (hr : 2 ≤ r) (p : unitInterval) (hp : 0 < (p : ℝ)) (c : ℝ) (hc : 0 ≤ c)
    (h : c ^ (r - 1) ≤ (p : ℝ) * Aval n r p) :
    c / (p : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ scale n r p := by
  apply le_scale n r hr p _ (by positivity)
  rw [div_pow, exp_cast r hr, Real.rpow_inv_natCast_pow hp.le (by omega), div_le_iff₀ hp]
  linarith
lemma pA_ge (r : ℕ) (hr : 2 ≤ r) (M : ℝ) (hM : 1 ≤ M) (d ξ : ℝ)
    (hd : Real.exp (2 * M) ≤ d) (hd1 : Real.exp 1 ≤ d) (hξ : 0 < ξ) (hξ0 : ξ ≤ 1 / (4 * M))
    (n : ℕ) (hn : 4 ≤ n) (p : unitInterval) (h : Regime n r p d ξ) :
    0 < (p : ℝ) ∧ M ≤ (p : ℝ) * Aval n r p := by
  have hd0 : 0 < d := lt_of_lt_of_le (Real.exp_pos 1) hd1
  obtain ⟨hp0, hpx⟩ := pos_of_regime n r (by omega) p d ξ hd0 h
  refine ⟨hp0, ?_⟩
  rcases le_or_gt (p : ℝ) (1 / 2) with hp | hp
  · have hlogd : 2 * M ≤ Real.log ((n : ℝ) ^ (r - 1) * p) := by
      have := Real.log_le_log (Real.exp_pos _) (le_trans hd hpx)
      rwa [Real.log_exp] at this
    have := sparse_bound1 n r p hp0 hp (by linarith)
    have e1 : (p : ℝ) * (Real.log ((n : ℝ) ^ (r - 1) * p) / (2 * p)) =
        Real.log ((n : ℝ) ^ (r - 1) * p) / 2 := by field_simp
    nlinarith
  · have := dense_bound n r hr hn p ξ hξ hp.le h.2
    have hM0 : 0 < M := by linarith
    have h4 : M ≤ 1 / (4 * ξ) := by
      rw [le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at hξ0
      linarith
    have : 1 / (4 * ξ) = 1 / 2 * (1 / (2 * ξ)) := by field_simp; ring
    nlinarith
end RandomIsetThreshold.Degree.C47
open RandomIsetThreshold.Degree RandomIsetThreshold.Degree.C47 in
theorem solution
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧ ∃ ξ₀ : ℝ, 0 < ξ₀ ∧
      ∃ n₀ : ℕ, 0 < n₀ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₀ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
        4 * Real.exp 1 * (r : ℝ) / Real.rpow (p : ℝ) (1 / ((r : ℝ) - 1)) ≤
          min (scale n r p) (ε * scale n r p) := by
  set c : ℝ := 4 * Real.exp 1 * r * max 1 (1 / ε) with hcdef
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have he : 1 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp 1; linarith
  have hmax : 1 ≤ max 1 (1 / ε) := le_max_left _ _
  have hc1 : 1 ≤ c := by
    have : (1 : ℝ) ≤ 4 * Real.exp 1 * r := by nlinarith
    nlinarith
  set M : ℝ := c ^ (r - 1) with hMdef
  have hM : 1 ≤ M := one_le_pow₀ hc1
  refine ⟨max (Real.exp 1) (Real.exp (2 * M)), le_max_left _ _, 1 / (4 * M), by positivity,
    4, by norm_num, ?_⟩
  intro d ξ hd hξ hξ0 n hn p hreg
  obtain ⟨hp0, hpA⟩ := pA_ge r hr M hM d ξ (le_trans (le_max_right _ _) hd)
    (le_trans (le_max_left _ _) hd) hξ hξ0 n hn p hreg
  have hL := scale_ge_of n r hr p hp0 c (by linarith) hpA
  have hq : 0 < (p : ℝ) ^ (1 / ((r : ℝ) - 1)) := Real.rpow_pos_of_pos hp0 _
  show 4 * Real.exp 1 * (r : ℝ) / (p : ℝ) ^ (1 / ((r : ℝ) - 1)) ≤ _
  have h4 : 0 ≤ 4 * Real.exp 1 * (r : ℝ) := by positivity
  apply le_min
  · refine le_trans ?_ hL
    apply div_le_div_of_nonneg_right _ hq.le
    rw [hcdef]; exact le_mul_of_one_le_right h4 hmax
  · have hεc : 4 * Real.exp 1 * (r : ℝ) ≤ ε * c := by
      have : 1 ≤ ε * max 1 (1 / ε) := by
        calc (1 : ℝ) = ε * (1 / ε) := by field_simp
          _ ≤ ε * max 1 (1 / ε) := mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le
      rw [hcdef]
      calc 4 * Real.exp 1 * (r : ℝ) ≤ 4 * Real.exp 1 * r * (ε * max 1 (1 / ε)) :=
            le_mul_of_one_le_right h4 this
        _ = _ := by ring
    calc 4 * Real.exp 1 * (r : ℝ) / (p : ℝ) ^ (1 / ((r : ℝ) - 1))
        ≤ ε * c / (p : ℝ) ^ (1 / ((r : ℝ) - 1)) := div_le_div_of_nonneg_right hεc hq.le
      _ = ε * (c / (p : ℝ) ^ (1 / ((r : ℝ) - 1))) := by ring
      _ ≤ ε * scale n r p := mul_le_mul_of_nonneg_left hL hε.le
