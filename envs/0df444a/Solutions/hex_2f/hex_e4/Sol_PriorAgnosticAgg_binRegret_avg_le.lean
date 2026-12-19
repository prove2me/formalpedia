-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_avg_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:44:17.270486+00:00
-- url     : https://prove2.me/submissions/5cf49561-8343-4558-98ea-7e188362c53f

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_8f.hex_a4.Def_PriorAgnosticAgg_avgCert
import Theorems.hex_29.hex_02.Thm_PriorAgnosticAgg_binRegret_flip
import Theorems.hex_32.hex_a0.Thm_PriorAgnosticAgg_avg_core_of_cert
import Theorems.hex_4d.hex_aa.Thm_PriorAgnosticAgg_avgCert_small
import Theorems.hex_72.hex_f0.Thm_PriorAgnosticAgg_avgCert_large

namespace PriorAgnosticAgg

namespace AvgMain


/-! ### From the normalized inequality to one signal profile -/

lemma wavg_eq' (w₁ w₂ θ₁ θ₂ : ℝ) (h : w₁ + w₂ ≠ 0) :
    wavg w₁ w₂ θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * (w₂ / (w₁ + w₂)) := by
  unfold wavg; field_simp; ring

lemma prof (θ₁ θ₂ l α γ a b c d : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1/2) (hC : avgCert l α γ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((1 - l) * a * b + l * c * d) *
      ((wavg ((1 - l) * a) (l * c) θ₁ θ₂ + wavg ((1 - l) * b) (l * d) θ₁ θ₂) / 2
        - wavg ((1 - l) * a * b) (l * c * d) θ₁ θ₂) ^ (2:ℕ)
      ≤ (θ₂ - θ₁) ^ (2:ℕ) * (((1 - l) * a + l * c) * ((1 - l) * b + l * d) / 16
          + α * (l * (1 - l)) * ((c - a) * ((1 - l) * b + l * d) + (d - b) * ((1 - l) * a + l * c))
          + γ * (l * (1 - l)) ^ (2:ℕ) * ((c - a) * (d - b))) := by
  have hl1' : 0 < 1 - l := by linarith
  -- the bracket `R(1-l,-l)` is nonnegative
  have hbr : 0 ≤ 1/16 + α * ((1 - l) + (0 - l)) + γ * ((1 - l) * (0 - l)) := by
    have h := hC.1 0 le_rfl zero_le_one
    have h' : 0 ≤ 4 * l * (1/16 + α * ((1 - l) + (0 - l)) + γ * ((1 - l) * (0 - l))) := by
      simpa using h
    by_contra hneg; push Not at hneg
    have := mul_neg_of_pos_of_neg (by linarith : (0:ℝ) < 4 * l) hneg
    linarith
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hl1'.le ha) (mul_nonneg hl0.le hc)) with hP1 | hP1
  · have ha0 : a = 0 := by nlinarith
    have hc0 : c = 0 := by nlinarith
    subst ha0 hc0; simp
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hl1'.le hb) (mul_nonneg hl0.le hd)) with hP2 | hP2
  · have hb0 : b = 0 := by nlinarith
    have hd0 : d = 0 := by nlinarith
    subst hb0 hd0; simp
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg (mul_nonneg hl1'.le ha) hb) (mul_nonneg (mul_nonneg hl0.le hc) hd)) with hP | hP
  · -- zero-probability profile: the left side vanishes
    have hab : a * b = 0 := by nlinarith [mul_nonneg ha hb, mul_nonneg hc hd]
    have hcd : c * d = 0 := by nlinarith [mul_nonneg ha hb, mul_nonneg hc hd]
    have hL : (1 - l) * a * b + l * c * d = 0 := by linarith
    rw [hL, zero_mul]
    rcases mul_eq_zero.1 hab with ha0 | hb0
    · subst ha0
      have hc0 : 0 < c := by nlinarith
      have hd0 : d = 0 := by
        rcases mul_eq_zero.1 hcd with h | h
        · linarith
        · exact h
      subst hd0
      have e : (θ₂ - θ₁) ^ (2:ℕ) * (((1 - l) * 0 + l * c) * ((1 - l) * b + l * 0) / 16
          + α * (l * (1 - l)) * ((c - 0) * ((1 - l) * b + l * 0) + (0 - b) * ((1 - l) * 0 + l * c))
          + γ * (l * (1 - l)) ^ (2:ℕ) * ((c - 0) * (0 - b)))
          = (θ₂ - θ₁) ^ (2:ℕ) * (c * b * (l * (1 - l)) * (1/16 + α * ((1 - l) + (0 - l)) + γ * ((1 - l) * (0 - l)))) := by
        ring
      rw [e]; positivity
    · subst hb0
      have hd0 : 0 < d := by nlinarith
      have hc0 : c = 0 := by
        rcases mul_eq_zero.1 hcd with h | h
        · exact h
        · linarith
      subst hc0
      have e : (θ₂ - θ₁) ^ (2:ℕ) * (((1 - l) * a + l * 0) * ((1 - l) * 0 + l * d) / 16
          + α * (l * (1 - l)) * ((0 - a) * ((1 - l) * 0 + l * d) + (d - 0) * ((1 - l) * a + l * 0))
          + γ * (l * (1 - l)) ^ (2:ℕ) * ((0 - a) * (d - 0)))
          = (θ₂ - θ₁) ^ (2:ℕ) * (a * d * (l * (1 - l)) * (1/16 + α * ((1 - l) + (0 - l)) + γ * ((1 - l) * (0 - l)))) := by
        ring
      rw [e]; positivity
  -- generic profile
  have hP1' : (1 - l) * a + l * c ≠ 0 := ne_of_gt hP1
  have hP2' : (1 - l) * b + l * d ≠ 0 := ne_of_gt hP2
  have hP' : (1 - l) * a * b + l * c * d ≠ 0 := ne_of_gt hP
  rw [wavg_eq' _ _ _ _ hP1', wavg_eq' _ _ _ _ hP2', wavg_eq' _ _ _ _ hP']
  have hx0 : -l ≤ l * c / ((1 - l) * a + l * c) - l := by
    have : 0 ≤ l * c / ((1 - l) * a + l * c) := by positivity
    linarith
  have hx1 : l * c / ((1 - l) * a + l * c) - l ≤ 1 - l := by
    have : l * c / ((1 - l) * a + l * c) ≤ 1 := by
      rw [div_le_one hP1]; nlinarith
    linarith
  have hy0 : -l ≤ l * d / ((1 - l) * b + l * d) - l := by
    have : 0 ≤ l * d / ((1 - l) * b + l * d) := by positivity
    linarith
  have hy1 : l * d / ((1 - l) * b + l * d) - l ≤ 1 - l := by
    have : l * d / ((1 - l) * b + l * d) ≤ 1 := by
      rw [div_le_one hP2]; nlinarith
    linarith
  have core := avg_core_of_cert l α γ _ _ hl0 hl1 hC hx0 hx1 hy0 hy1
  generalize hX : l * c / ((1 - l) * a + l * c) - l = x at core
  generalize hY : l * d / ((1 - l) * b + l * d) - l = y at core
  have hN : l * (1 - l) + x * y
      = l * (1 - l) * ((1 - l) * a * b + l * c * d) / (((1 - l) * a + l * c) * ((1 - l) * b + l * d)) := by
    rw [← hX, ← hY]; field_simp; ring
  have hNpos : 0 < l * (1 - l) + x * y := by rw [hN]; positivity
  have hs : 0 < l * (1 - l) := by positivity
  have hid : ((1 - l) * a * b + l * c * d) *
      ((θ₁ + (θ₂ - θ₁) * (l * c / ((1 - l) * a + l * c)) + (θ₁ + (θ₂ - θ₁) * (l * d / ((1 - l) * b + l * d)))) / 2
        - (θ₁ + (θ₂ - θ₁) * (l * c * d / ((1 - l) * a * b + l * c * d)))) ^ (2:ℕ)
      = (θ₂ - θ₁) ^ (2:ℕ) * (((1 - l) * a + l * c) * ((1 - l) * b + l * d)) *
        (((x + y) * (x * y - l*(1-l)) / 2 - (1 - 2*l) * (x * y))^(2:ℕ) / (l * (1 - l) * (l * (1 - l) + x * y))) := by
    rw [hN, ← hX, ← hY]; field_simp; ring
  have hRHS : (((1 - l) * a + l * c) * ((1 - l) * b + l * d) / 16
          + α * (l * (1 - l)) * ((c - a) * ((1 - l) * b + l * d) + (d - b) * ((1 - l) * a + l * c))
          + γ * (l * (1 - l)) ^ (2:ℕ) * ((c - a) * (d - b)))
      = (((1 - l) * a + l * c) * ((1 - l) * b + l * d)) * (1/16 + α * (x + y) + γ * (x * y)) := by
    rw [← hX, ← hY]; field_simp; ring
  rw [hid, hRHS, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  linarith

/-! ### Summing over the four signal profiles -/

lemma lik_nonneg' (w : ℝ) (s : Bool) (h0 : 0 ≤ w) (h1 : w ≤ 1) : 0 ≤ lik w s := by
  cases s <;> simp [lik] <;> linarith

theorem binRegret_avg_le_of_pos (θ₁ θ₂ l u₁ v₁ u₂ v₂ : ℝ) (hl0 : 0 < l) (hl1 : l ≤ 1/2)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ l u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 := by
  obtain ⟨α, γ, hC⟩ : ∃ α γ : ℝ, avgCert l α γ := by
    rcases le_total l (1/5) with h | h
    · exact ⟨_, _, avgCert_small l hl0 h⟩
    · exact ⟨_, _, avgCert_large l h hl1⟩
  obtain ⟨hu₁0, hu₁1⟩ := hu₁; obtain ⟨hv₁0, hv₁1⟩ := hv₁
  obtain ⟨hu₂0, hu₂1⟩ := hu₂; obtain ⟨hv₂0, hv₂1⟩ := hv₂
  unfold binRegret
  simp only [Fintype.sum_bool]
  have t := fun s₁ s₂ => prof θ₁ θ₂ l α γ (lik u₁ s₁) (lik u₂ s₂) (lik v₁ s₁) (lik v₂ s₂) hl0 hl1 hC
    (lik_nonneg' _ _ hu₁0 hu₁1) (lik_nonneg' _ _ hu₂0 hu₂1) (lik_nonneg' _ _ hv₁0 hv₁1)
    (lik_nonneg' _ _ hv₂0 hv₂1)
  refine le_trans (add_le_add (add_le_add (t true true) (t true false))
    (add_le_add (t false true) (t false false))) (le_of_eq ?_)
  simp only [lik, if_true, Bool.false_eq_true, if_false]; ring

lemma binRegret_avg_zero (θ₁ θ₂ u₁ v₁ u₂ v₂ : ℝ) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ 0 u₁ v₁ u₂ v₂ = 0 := by
  unfold binRegret
  apply Finset.sum_eq_zero; intro s₁ _
  apply Finset.sum_eq_zero; intro s₂ _
  simp only [sub_zero, one_mul, zero_mul, add_zero]
  rcases eq_or_ne (lik u₁ s₁) 0 with h1 | h1
  · simp [h1]
  rcases eq_or_ne (lik u₂ s₂) 0 with h2 | h2
  · simp [h2]
  have h3 : lik u₁ s₁ * lik u₂ s₂ ≠ 0 := mul_ne_zero h1 h2
  unfold wavg
  simp only [zero_mul, add_zero]
  field_simp
  ring




/-- **Simple averaging has regret at most `(θ₂ − θ₁)²/16` on every binary-signal conditionally
independent structure, for every prior.** -/
theorem binRegret_avg_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 := by
  have half : ∀ (θ₁ θ₂ l u₁ v₁ u₂ v₂ : ℝ), 0 ≤ l → l ≤ 1/2 →
      u₁ ∈ Set.Icc (0:ℝ) 1 → v₁ ∈ Set.Icc (0:ℝ) 1 → u₂ ∈ Set.Icc (0:ℝ) 1 → v₂ ∈ Set.Icc (0:ℝ) 1 →
      binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ l u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 := by
    intro θ₁ θ₂ l u₁ v₁ u₂ v₂ h0 h1 hu₁ hv₁ hu₂ hv₂
    rcases eq_or_lt_of_le h0 with h | h
    · rw [← h, binRegret_avg_zero]; positivity
    · exact binRegret_avg_le_of_pos θ₁ θ₂ l u₁ v₁ u₂ v₂ h h1 hu₁ hv₁ hu₂ hv₂
  rcases le_total lam (1/2) with h | h
  · exact half θ₁ θ₂ lam u₁ v₁ u₂ v₂ hlam.1 h hu₁ hv₁ hu₂ hv₂
  · rw [← binRegret_flip _ θ₁ θ₂ lam u₁ v₁ u₂ v₂ hlam hu₁ hv₁ hu₂ hv₂]
    have hf : (fun x₁ x₂ : ℝ => 1 - ((1 - x₁) + (1 - x₂)) / 2) = (fun x₁ x₂ => (x₁ + x₂) / 2) := by
      funext x₁ x₂; ring
    rw [hf]
    have := half (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂ (by linarith [hlam.2]) (by linarith)
      hv₁ hu₁ hv₂ hu₂
    have e : (1 - θ₁ - (1 - θ₂)) ^ 2 = (θ₂ - θ₁) ^ 2 := by ring
    rw [e] at this; exact this


end AvgMain

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 :=
  PriorAgnosticAgg.AvgMain.binRegret_avg_le θ₁ θ₂ lam u₁ v₁ u₂ v₂ hlam hu₁ hv₁ hu₂ hv₂
