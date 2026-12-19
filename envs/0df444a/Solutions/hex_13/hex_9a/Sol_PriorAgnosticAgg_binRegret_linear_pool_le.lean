-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_linear_pool_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:37.001555+00:00
-- url     : https://prove2.me/submissions/d342671b-5862-49c5-b202-d739a35fdd30

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Theorems.hex_2f.hex_e4.Thm_PriorAgnosticAgg_binRegret_avg_le
import Theorems.hex_a2.hex_07.Thm_PriorAgnosticAgg_binRegret_follow_le
import Theorems.hex_a3.hex_b3.Thm_PriorAgnosticAgg_binRegret_swap

namespace PriorAgnosticAgg

namespace LinPool

lemma mink4 (p₁ p₂ p₃ p₄ e₁ e₂ e₃ e₄ a₁ a₂ a₃ a₄ t A B : ℝ)
    (h1 : 0 ≤ p₁) (h2 : 0 ≤ p₂) (h3 : 0 ≤ p₃) (h4 : 0 ≤ p₄) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hX : p₁ * e₁ ^ 2 + p₂ * e₂ ^ 2 + (p₃ * e₃ ^ 2 + p₄ * e₄ ^ 2) ≤ A ^ 2)
    (hZ : p₁ * a₁ ^ 2 + p₂ * a₂ ^ 2 + (p₃ * a₃ ^ 2 + p₄ * a₄ ^ 2) ≤ B ^ 2) :
    p₁ * (t * e₁ + (1 - t) * a₁) ^ 2 + p₂ * (t * e₂ + (1 - t) * a₂) ^ 2
      + (p₃ * (t * e₃ + (1 - t) * a₃) ^ 2 + p₄ * (t * e₄ + (1 - t) * a₄) ^ 2)
      ≤ (t * A + (1 - t) * B) ^ 2 := by
  have hexp : p₁ * (t * e₁ + (1 - t) * a₁) ^ 2 + p₂ * (t * e₂ + (1 - t) * a₂) ^ 2
      + (p₃ * (t * e₃ + (1 - t) * a₃) ^ 2 + p₄ * (t * e₄ + (1 - t) * a₄) ^ 2)
      = t ^ 2 * (p₁ * e₁ ^ 2 + p₂ * e₂ ^ 2 + (p₃ * e₃ ^ 2 + p₄ * e₄ ^ 2))
        + 2 * t * (1 - t) * (p₁ * e₁ * a₁ + p₂ * e₂ * a₂ + p₃ * e₃ * a₃ + p₄ * e₄ * a₄)
        + (1 - t) ^ 2 * (p₁ * a₁ ^ 2 + p₂ * a₂ ^ 2 + (p₃ * a₃ ^ 2 + p₄ * a₄ ^ 2)) := by ring
  rw [hexp]
  generalize hXd : p₁ * e₁ ^ 2 + p₂ * e₂ ^ 2 + (p₃ * e₃ ^ 2 + p₄ * e₄ ^ 2) = X at hX
  generalize hZd : p₁ * a₁ ^ 2 + p₂ * a₂ ^ 2 + (p₃ * a₃ ^ 2 + p₄ * a₄ ^ 2) = Z at hZ
  have hX0 : 0 ≤ X := by rw [← hXd]; positivity
  have hZ0 : 0 ≤ Z := by rw [← hZd]; positivity
  have hCS : (p₁ * e₁ * a₁ + p₂ * e₂ * a₂ + p₃ * e₃ * a₃ + p₄ * e₄ * a₄) ^ 2 ≤ X * Z := by
    have lag : X * Z - (p₁ * e₁ * a₁ + p₂ * e₂ * a₂ + p₃ * e₃ * a₃ + p₄ * e₄ * a₄) ^ 2 =
        p₁ * p₂ * (e₁ * a₂ - e₂ * a₁) ^ 2 + p₁ * p₃ * (e₁ * a₃ - e₃ * a₁) ^ 2 +
        p₁ * p₄ * (e₁ * a₄ - e₄ * a₁) ^ 2 + p₂ * p₃ * (e₂ * a₃ - e₃ * a₂) ^ 2 +
        p₂ * p₄ * (e₂ * a₄ - e₄ * a₂) ^ 2 + p₃ * p₄ * (e₃ * a₄ - e₄ * a₃) ^ 2 := by
      rw [← hXd, ← hZd]; ring
    have : 0 ≤ X * Z - (p₁ * e₁ * a₁ + p₂ * e₂ * a₂ + p₃ * e₃ * a₃ + p₄ * e₄ * a₄) ^ 2 := by
      rw [lag]; positivity
    linarith
  generalize hYd : p₁ * e₁ * a₁ + p₂ * e₂ * a₂ + p₃ * e₃ * a₃ + p₄ * e₄ * a₄ = Y at hCS
  have hY : Y ≤ A * B := by
    have h1 : X * Z ≤ A ^ 2 * B ^ 2 := mul_le_mul hX hZ hZ0 (sq_nonneg _)
    have h2 : Y ^ 2 ≤ (A * B) ^ 2 := by rw [mul_pow]; linarith
    exact (abs_le_of_sq_le_sq' h2 (mul_nonneg hA hB)).2
  have e1 : t ^ 2 * X ≤ t ^ 2 * A ^ 2 := mul_le_mul_of_nonneg_left hX (sq_nonneg _)
  have e2 : (1 - t) ^ 2 * Z ≤ (1 - t) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hZ (sq_nonneg _)
  have e3 : 2 * t * (1 - t) * Y ≤ 2 * t * (1 - t) * (A * B) :=
    mul_le_mul_of_nonneg_left hY (by nlinarith)
  have : (t * A + (1 - t) * B) ^ 2 = t ^ 2 * A ^ 2 + 2 * t * (1 - t) * (A * B) + (1 - t) ^ 2 * B ^ 2 := by
    ring
  linarith

lemma pool_half (θ₁ θ₂ lam u₁ v₁ u₂ v₂ w : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) (hw0 : 1/2 ≤ w) (hw1 : w ≤ 1) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) θ₁ θ₂ lam u₁ v₁ u₂ v₂
      ≤ w ^ 2 * (θ₂ - θ₁) ^ 2 / 4 := by
  have hl := hlam
  obtain ⟨hl0, hl1⟩ := hl
  have hlk : ∀ (z : ℝ) (s : Bool), z ∈ Set.Icc (0:ℝ) 1 → 0 ≤ lik z s := by
    intro z s hz; cases s <;> simp [lik] <;> linarith [hz.1, hz.2]
  have hX := binRegret_follow_le θ₁ θ₂ lam u₁ v₁ u₂ v₂ hlam hu₁ hv₁ hu₂ hv₂
  have hZ := binRegret_avg_le θ₁ θ₂ lam u₁ v₁ u₂ v₂ hlam hu₁ hv₁ hu₂ hv₂
  have hD : |θ₂ - θ₁| ^ 2 = (θ₂ - θ₁) ^ 2 := sq_abs _
  have hX' : binRegret (fun x₁ _ => x₁) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ (|θ₂ - θ₁| / 2) ^ 2 := by
    have : lam * (1 - lam) ≤ 1/4 := by nlinarith [sq_nonneg (lam - 1/2)]
    rw [div_pow, hD]; nlinarith [sq_nonneg (θ₂ - θ₁)]
  have hZ' : binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ (|θ₂ - θ₁| / 4) ^ 2 := by
    rw [div_pow, hD]; linarith
  unfold binRegret at hX' hZ' ⊢
  simp only [Fintype.sum_bool] at hX' hZ' ⊢
  have hl1' : 0 ≤ 1 - lam := by linarith
  have hP : ∀ i j : Bool, 0 ≤ (1 - lam) * lik u₁ i * lik u₂ j + lam * lik v₁ i * lik v₂ j := by
    intro i j
    have := hlk u₁ i hu₁; have := hlk u₂ j hu₂; have := hlk v₁ i hv₁; have := hlk v₂ j hv₂
    positivity
  have key := mink4 _ _ _ _ _ _ _ _ _ _ _ _ (2 * w - 1) (|θ₂ - θ₁| / 2) (|θ₂ - θ₁| / 4)
    (hP true true) (hP true false) (hP false true) (hP false false) (by linarith) (by linarith)
    (by positivity) (by positivity) hX' hZ'
  have hfin : ((2 * w - 1) * (|θ₂ - θ₁| / 2) + (1 - (2 * w - 1)) * (|θ₂ - θ₁| / 4)) ^ 2
      = w ^ 2 * (θ₂ - θ₁) ^ 2 / 4 := by
    have : ((2 * w - 1) * (|θ₂ - θ₁| / 2) + (1 - (2 * w - 1)) * (|θ₂ - θ₁| / 4)) ^ 2
        = w ^ 2 * |θ₂ - θ₁| ^ 2 / 4 := by ring
    rw [this, hD]
  rw [← hfin]
  refine le_trans (le_of_eq ?_) key
  ring

end LinPool

/-- **Linear opinion pools.** -/
theorem binRegret_linear_pool_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ w : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) θ₁ θ₂ lam u₁ v₁ u₂ v₂
      ≤ max w (1 - w) ^ 2 * (θ₂ - θ₁) ^ 2 / 4 := by
  rcases le_total (1/2) w with h | h
  · rw [max_eq_left (by linarith)]
    exact LinPool.pool_half θ₁ θ₂ lam u₁ v₁ u₂ v₂ w hlam hu₁ hv₁ hu₂ hv₂ h hw.2
  · rw [max_eq_right (by linarith)]
    have e := binRegret_swap (fun x₁ x₂ => (1 - w) * x₁ + (1 - (1 - w)) * x₂) θ₁ θ₂ lam u₂ v₂ u₁ v₁
    have hf : (fun x₁ x₂ : ℝ => (fun x₁ x₂ => (1 - w) * x₁ + (1 - (1 - w)) * x₂) x₂ x₁)
        = (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) := by funext x₁ x₂; ring
    rw [hf] at e
    rw [e]
    exact LinPool.pool_half θ₁ θ₂ lam u₂ v₂ u₁ v₁ (1 - w) hlam hu₂ hv₂ hu₁ hv₁ (by linarith)
      (by linarith [hw.1])

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (θ₁ θ₂ lam u₁ v₁ u₂ v₂ w : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) (hw : w ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => w * x₁ + (1 - w) * x₂) θ₁ θ₂ lam u₁ v₁ u₂ v₂
      ≤ max w (1 - w) ^ 2 * (θ₂ - θ₁) ^ 2 / 4 :=
  PriorAgnosticAgg.binRegret_linear_pool_le θ₁ θ₂ lam u₁ v₁ u₂ v₂ w hlam hu₁ hv₁ hu₂ hv₂ hw
