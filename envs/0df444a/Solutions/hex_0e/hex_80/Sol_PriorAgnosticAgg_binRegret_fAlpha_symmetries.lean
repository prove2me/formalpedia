-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_symmetries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T15:45:37.256464+00:00
-- url     : https://prove2.me/submissions/fa9bc92f-0f0b-496a-9211-8fc5fcc42751

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Theorems.hex_31.hex_a8.Thm_PriorAgnosticAgg_fAlpha_compl

namespace PriorAgnosticAgg

lemma wavg_flip (w₁ w₂ θ₁ θ₂ : ℝ) (h : w₁ + w₂ ≠ 0) :
    wavg w₂ w₁ (1 - θ₂) (1 - θ₁) = 1 - wavg w₁ w₂ θ₁ θ₂ := by
  unfold wavg
  have h' : w₂ + w₁ ≠ 0 := by rwa [add_comm]
  field_simp
  ring

lemma lik_nonneg (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (s : Bool) : 0 ≤ lik u s := by
  cases s <;> simp [lik] <;> linarith [hu.1, hu.2]

lemma flip_term (f : ℝ → ℝ → ℝ) (θ₁ θ₂ A B a₁ b₁ a₂ b₂ : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    (B * b₁ * b₂ + A * a₁ * a₂) *
      ((fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) (wavg (B * b₁) (A * a₁) (1 - θ₂) (1 - θ₁))
          (wavg (B * b₂) (A * a₂) (1 - θ₂) (1 - θ₁))
        - wavg (B * b₁ * b₂) (A * a₁ * a₂) (1 - θ₂) (1 - θ₁)) ^ 2
    = (A * a₁ * a₂ + B * b₁ * b₂) *
      (f (wavg (A * a₁) (B * b₁) θ₁ θ₂) (wavg (A * a₂) (B * b₂) θ₁ θ₂)
        - wavg (A * a₁ * a₂) (B * b₁ * b₂) θ₁ θ₂) ^ 2 := by
  by_cases h0 : A * a₁ * a₂ + B * b₁ * b₂ = 0
  · rw [add_comm (B * b₁ * b₂), h0]; simp
  have n1 : A * a₁ + B * b₁ ≠ 0 := by
    intro h
    have e1 : A * a₁ = 0 := by nlinarith [mul_nonneg hA ha₁, mul_nonneg hB hb₁]
    have e2 : B * b₁ = 0 := by nlinarith [mul_nonneg hA ha₁, mul_nonneg hB hb₁]
    apply h0; rw [e1, e2]; ring
  have n2 : A * a₂ + B * b₂ ≠ 0 := by
    intro h
    have e1 : A * a₂ = 0 := by nlinarith [mul_nonneg hA ha₂, mul_nonneg hB hb₂]
    have e2 : B * b₂ = 0 := by nlinarith [mul_nonneg hA ha₂, mul_nonneg hB hb₂]
    apply h0
    calc A * a₁ * a₂ + B * b₁ * b₂ = a₁ * (A * a₂) + b₁ * (B * b₂) := by ring
      _ = 0 := by rw [e1, e2]; ring
  simp only
  rw [wavg_flip _ _ _ _ n1, wavg_flip _ _ _ _ n2, wavg_flip _ _ _ _ h0, sub_sub_cancel, sub_sub_cancel,
    add_comm (B * b₁ * b₂)]
  ring

theorem binRegret_flip (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => 1 - f (1 - x₁) (1 - x₂)) (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by
  unfold binRegret
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  rw [sub_sub_cancel]
  have h := flip_term f θ₁ θ₂ (1 - lam) lam (lik u₁ s₁) (lik v₁ s₁) (lik u₂ s₂) (lik v₂ s₂)
    (by linarith [hlam.2]) hlam.1 (lik_nonneg _ hu₁ _) (lik_nonneg _ hv₁ _) (lik_nonneg _ hu₂ _)
    (lik_nonneg _ hv₂ _)
  simp only [mul_assoc] at h ⊢
  exact h

theorem binRegret_swap (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) :
    binRegret (fun x₁ x₂ => f x₂ x₁) θ₁ θ₂ lam u₂ v₂ u₁ v₁ = binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by
  unfold binRegret
  simp only [Fintype.sum_bool]
  ring_nf

lemma wavg_mem_Icc (w₁ w₂ θ₁ θ₂ : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) : wavg w₁ w₂ θ₁ θ₂ ∈ Set.Icc (0:ℝ) 1 := by
  unfold wavg
  rcases eq_or_lt_of_le (add_nonneg h₁ h₂) with h | h
  · rw [← h, div_zero]; exact ⟨le_refl _, zero_le_one⟩
  constructor
  · apply div_nonneg _ h.le
    nlinarith [hθ₁.1, hθ₂.1]
  · rw [div_le_one h]; nlinarith [hθ₁.2, hθ₂.2]

theorem binRegret_congr (f g : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f x₁ x₂ = g x₁ x₂)
    (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = binRegret g θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by
  unfold binRegret
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  have hA : 0 ≤ 1 - lam := by linarith [hlam.2]
  rw [hfg _ (wavg_mem_Icc _ _ _ _ (mul_nonneg hA (lik_nonneg _ hu₁ _))
      (mul_nonneg hlam.1 (lik_nonneg _ hv₁ _)) hθ₁ hθ₂) _
    (wavg_mem_Icc _ _ _ _ (mul_nonneg hA (lik_nonneg _ hu₂ _))
      (mul_nonneg hlam.1 (lik_nonneg _ hv₂ _)) hθ₁ hθ₂)]

lemma fAlpha_comm (α x₁ x₂ : ℝ) : fAlpha α x₁ x₂ = fAlpha α x₂ x₁ := by
  unfold fAlpha
  have e1 : ((x₁ ≤ 0 ∧ 1 ≤ x₂) ∨ (1 ≤ x₁ ∧ x₂ ≤ 0)) ↔ ((x₂ ≤ 0 ∧ 1 ≤ x₁) ∨ (1 ≤ x₂ ∧ x₁ ≤ 0)) := by
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> exact ⟨h.2, h.1⟩
  simp only [e1, or_comm (a := x₁ ≤ 0), or_comm (a := 1 ≤ x₁), mul_comm (((1 - x₁) / x₁) ^ α)]

theorem binRegret_fAlpha_symmetries (α θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlpha α) θ₁ θ₂ lam u₂ v₂ u₁ v₁ = binRegret (fAlpha α) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ∧
    binRegret (fAlpha α) (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret (fAlpha α) θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by
  constructor
  · rw [← binRegret_swap (fAlpha α)]
    congr 1
    funext x₁ x₂
    exact (fAlpha_comm α x₁ x₂).symm
  · rw [← binRegret_flip (fAlpha α) θ₁ θ₂ lam u₁ v₁ u₂ v₂ hlam hu₁ hv₁ hu₂ hv₂]
    have m : ∀ θ ∈ Set.Icc (0:ℝ) 1, 1 - θ ∈ Set.Icc (0:ℝ) 1 := fun θ h => ⟨by linarith [h.2], by linarith [h.1]⟩
    have mlam := m lam hlam
    apply binRegret_congr _ _ _ _ _ _ _ _ _ _ (m θ₂ hθ₂) (m θ₁ hθ₁) mlam hv₁ hu₁ hv₂ hu₂
    intro x₁ hx₁ x₂ hx₂
    rw [fAlpha_compl α hx₁ hx₂, sub_sub_cancel]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlpha α) θ₁ θ₂ lam u₂ v₂ u₁ v₁ = binRegret (fAlpha α) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ∧
    binRegret (fAlpha α) (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret (fAlpha α) θ₁ θ₂ lam u₁ v₁ u₂ v₂ :=
  binRegret_fAlpha_symmetries α θ₁ θ₂ lam u₁ v₁ u₂ v₂ hθ₁ hθ₂ hlam hu₁ hv₁ hu₂ hv₂
