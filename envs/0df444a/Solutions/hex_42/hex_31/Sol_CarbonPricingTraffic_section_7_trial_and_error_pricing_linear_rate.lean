-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_trial_and_error_pricing_linear_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:38:24.544822+00:00
-- url     : https://prove2.me/submissions/84009042-1208-4f4d-9f3e-c43ae13af75b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_cd.hex_dd.Thm_CarbonPricingTraffic_section_7_robust_price_implementation_error
import Theorems.hex_8a.hex_1f.Thm_CarbonPricingTraffic_section_7_trial_and_error_pricing

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : N.Path → ℝ) (B α : ℝ) (hα : 0 < α) (hαK : α * ∑ ip, g ip ^ 2 ≤ μ)
    (xs : ℝ → N.Flow) (hxs : ∀ t, 0 ≤ t → xs t ∈ N.WE1 τ g t)
    (m : ℝ) (hm : IsLeast {t : ℝ | 0 ≤ t ∧ ∀ y ∈ N.WE1 τ g t, N.G1 g y ≤ B} m)
    (κ : ℝ)
    (hdec : ∀ s t, 0 ≤ s → s ≤ t → t ≤ m →
      κ * (t - s) ≤ N.G1 g (xs s) - N.G1 g (xs t))
    (lam : ℕ → ℝ) (h0 : lam 0 = 0)
    (hstep : ∀ k, lam (k + 1) = max 0 (lam k + α * (N.G1 g (xs (lam k)) - B))) :
    (0 < m → 0 ≤ 1 - α * κ) ∧ ∀ k : ℕ, m - lam k ≤ (1 - α * κ) ^ k * m := by
  obtain ⟨hmono, hle, -⟩ := section_7_trial_and_error_pricing N τ μ hμ hsm g B α hα hαK xs hxs
    m hm lam h0 hstep
  set K := ∑ ip, g ip ^ 2 with hKdef
  have hK : 0 ≤ K := Finset.sum_nonneg fun ip _ => sq_nonneg _
  set Gf : ℝ → ℝ := fun t => N.G1 g (xs t) with hGf
  have lip : ∀ s t, 0 ≤ s → 0 ≤ t → μ * |Gf t - Gf s| ≤ |t - s| * K := fun s t hs ht =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t ht)).1
  have anti : ∀ s t, 0 ≤ s → s ≤ t → Gf t ≤ Gf s := fun s t hs hst =>
    (section_7_robust_price_implementation_error N τ μ hμ hsm g s t (xs s) (xs t)
      (hxs s hs) (hxs t (hs.trans hst))).2.1 hst
  have uniq : ∀ t, 0 ≤ t → ∀ y ∈ N.WE1 τ g t, N.G1 g y = Gf t := by
    intro t ht y hy
    have h := (section_7_robust_price_implementation_error N τ μ hμ hsm g t t (xs t) y
      (hxs t ht) hy).1
    rw [sub_self, abs_zero, zero_mul] at h
    have : |N.G1 g y - Gf t| ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith
    exact sub_eq_zero.mp (abs_nonpos_iff.mp this)
  obtain ⟨⟨hm0, hmB⟩, hmleast⟩ := hm
  have hGm : Gf m ≤ B := hmB _ (hxs m hm0)
  have below : ∀ t, 0 ≤ t → t < m → B < Gf t := by
    intro t ht htm
    by_contra hc; push Not at hc
    have : m ≤ t := hmleast ⟨ht, fun y hy => (uniq t ht y hy).trans_le hc⟩
    linarith
  have atm : 0 < m → Gf m = B := by
    intro hmpos
    by_contra hne
    have hlt : Gf m < B := lt_of_le_of_ne hGm hne
    set r := μ * (B - Gf m) / (K + 1)
    have hr : 0 < r := by
      apply div_pos (mul_pos hμ (by linarith)) (by linarith)
    set t := max 0 (m - r)
    have ht0 : 0 ≤ t := le_max_left _ _
    have htm : t < m := max_lt hmpos (by linarith)
    have hmt : m - t ≤ r := by
      have : m - r ≤ t := le_max_right _ _
      linarith
    have h1 := below t ht0 htm
    have h2 := lip t m ht0 hm0
    rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ m - t)] at h2
    have h3 : μ * (Gf t - Gf m) ≤ (m - t) * K := by
      have := neg_abs_le (Gf m - Gf t)
      nlinarith [abs_nonneg (Gf m - Gf t)]
    have h4 : (m - t) * K ≤ r * K := mul_le_mul_of_nonneg_right hmt hK
    have h5 : r * K < μ * (B - Gf m) := by
      have hpos : 0 < μ * (B - Gf m) := mul_pos hμ (by linarith)
      have : r * (K + 1) = μ * (B - Gf m) := by
        simp only [r]; field_simp
      nlinarith
    have : μ * (Gf t - Gf m) < μ * (B - Gf m) := by linarith
    have : Gf t < B := by
      have := lt_of_mul_lt_mul_left this hμ.le
      linarith
    linarith
  have hnn : ∀ k, 0 ≤ lam k := by
    intro k; cases k with
    | zero => rw [h0]
    | succ k => rw [hstep k]; exact le_max_left _ _
  rcases lt_or_eq_of_le hm0 with hmpos | hmz
  · have hGm' := atm hmpos
    -- the decrease rate is at most the Lipschitz constant
    have hcontr : 0 ≤ 1 - α * κ := by
      have h1 := hdec 0 m le_rfl hm0 le_rfl
      have h2 := lip 0 m le_rfl hm0
      rw [sub_zero, abs_of_nonneg hm0] at h2
      have h3 : μ * (Gf 0 - Gf m) ≤ m * K := by
        have := le_abs_self (Gf 0 - Gf m)
        rw [abs_sub_comm] at this
        nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
      have h4 : μ * (κ * m) ≤ m * K := by
        have : κ * (m - 0) ≤ Gf 0 - Gf m := h1
        rw [sub_zero] at this
        nlinarith [mul_le_mul_of_nonneg_left this hμ.le]
      have h5 : μ * κ ≤ K := by
        have : m * (μ * κ) ≤ m * K := by linarith
        exact le_of_mul_le_mul_left this hmpos
      have h6 : α * (μ * κ) ≤ α * K := mul_le_mul_of_nonneg_left h5 hα.le
      have h7 : μ * (α * κ) ≤ μ * 1 := by nlinarith
      have := le_of_mul_le_mul_left h7 hμ
      linarith
    refine ⟨fun _ => hcontr, fun k => ?_⟩
    induction k with
    | zero => rw [h0]; simp
    | succ k ih =>
      have hk := hdec (lam k) m (hnn k) (hle k) le_rfl
      have hs : lam k + α * (Gf (lam k) - B) ≤ lam (k + 1) := by
        rw [hstep k]; exact le_max_right _ _
      have hrec : m - lam (k + 1) ≤ (1 - α * κ) * (m - lam k) := by
        have : α * (κ * (m - lam k)) ≤ α * (Gf (lam k) - B) := by
          apply mul_le_mul_of_nonneg_left _ hα.le
          rw [← hGm']; exact hk
        nlinarith
      calc m - lam (k + 1) ≤ (1 - α * κ) * (m - lam k) := hrec
        _ ≤ (1 - α * κ) * ((1 - α * κ) ^ k * m) := mul_le_mul_of_nonneg_left ih hcontr
        _ = (1 - α * κ) ^ (k + 1) * m := by ring
  · -- m = 0: the iteration stays at 0
    refine ⟨fun h => absurd hmz h.ne, fun k => ?_⟩
    have := hnn k
    rw [← hmz, mul_zero]
    linarith
