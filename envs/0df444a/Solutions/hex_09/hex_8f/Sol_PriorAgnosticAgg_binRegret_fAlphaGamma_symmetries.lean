-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlphaGamma_symmetries
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:04:16.8821+00:00
-- url     : https://prove2.me/submissions/5dd777a0-d7ff-42e1-b5e9-b92134b2cac6

import Mathlib
import Definitions.hex_d9.hex_e1.Def_PriorAgnosticAgg_fAlphaGamma
import Theorems.hex_31.hex_a8.Thm_PriorAgnosticAgg_fAlpha_compl
import Theorems.hex_29.hex_02.Thm_PriorAgnosticAgg_binRegret_flip
import Theorems.hex_a3.hex_b3.Thm_PriorAgnosticAgg_binRegret_swap

namespace PriorAgnosticAgg

lemma fAG_bdry (α γ μ x₁ x₂ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (h : ¬ (0 < x₁ ∧ x₁ < 1 ∧ 0 < x₂ ∧ x₂ < 1)) :
    fAlphaGamma α γ μ x₁ x₂ = fAlpha α x₁ x₂ := by
  unfold fAlphaGamma fAlpha
  rw [if_neg (by linarith), if_neg (by linarith)]
  split_ifs with c1 c2 c3 <;> try rfl
  exfalso; apply h
  push Not at c1 c2 c3
  exact ⟨c2.1, c3.1, c2.2, c3.2⟩

lemma fAG_inner (α γ μ x₁ x₂ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (a0 : 0 < x₁) (a1 : x₁ < 1)
    (b0 : 0 < x₂) (b1 : x₂ < 1) :
    fAlphaGamma α γ μ x₁ x₂ = 1 / (1 + (μ / (1 - μ)) ^ γ * ((1 - x₁) / x₁) ^ α * ((1 - x₂) / x₂) ^ α) := by
  unfold fAlphaGamma
  rw [if_neg (by linarith), if_neg (by linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith),
    if_neg (by intro h; rcases h with h | h <;> linarith)]

theorem fAlphaGamma_compl (α γ μ : ℝ) {x₁ x₂ : ℝ} (h₁ : x₁ ∈ Set.Icc (0:ℝ) 1)
    (h₂ : x₂ ∈ Set.Icc (0:ℝ) 1) :
    fAlphaGamma α γ (1 - μ) (1 - x₁) (1 - x₂) = 1 - fAlphaGamma α γ μ x₁ x₂ := by
  by_cases hμ0 : μ ≤ 0
  · unfold fAlphaGamma
    rw [if_neg (by linarith), if_pos (by linarith), if_pos hμ0]; ring
  by_cases hμ1 : 1 ≤ μ
  · unfold fAlphaGamma
    rw [if_pos (by linarith), if_neg hμ0, if_pos hμ1]; ring
  push Not at hμ0 hμ1
  obtain ⟨a0, a1⟩ := h₁; obtain ⟨b0, b1⟩ := h₂
  by_cases hin : 0 < x₁ ∧ x₁ < 1 ∧ 0 < x₂ ∧ x₂ < 1
  · obtain ⟨ha, ha', hb, hb'⟩ := hin
    rw [fAG_inner α γ _ _ _ (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith), fAG_inner α γ μ x₁ x₂ hμ0 hμ1 ha ha' hb hb']
    have e0 : (1 - μ) / (1 - (1 - μ)) = (μ / (1 - μ))⁻¹ := by rw [inv_div]; ring_nf
    have e1 : (1 - (1 - x₁)) / (1 - x₁) = ((1 - x₁) / x₁)⁻¹ := by rw [inv_div]; ring_nf
    have e2 : (1 - (1 - x₂)) / (1 - x₂) = ((1 - x₂) / x₂)⁻¹ := by rw [inv_div]; ring_nf
    rw [e0, e1, e2, Real.inv_rpow (div_nonneg hμ0.le (by linarith)),
      Real.inv_rpow (div_nonneg (by linarith) (by linarith)),
      Real.inv_rpow (div_nonneg (by linarith) (by linarith))]
    have p0 : 0 < (μ / (1 - μ)) ^ γ := Real.rpow_pos_of_pos (div_pos hμ0 (by linarith)) _
    have p1 : 0 < ((1 - x₁) / x₁) ^ α := Real.rpow_pos_of_pos (div_pos (by linarith) ha) _
    have p2 : 0 < ((1 - x₂) / x₂) ^ α := Real.rpow_pos_of_pos (div_pos (by linarith) hb) _
    field_simp
    ring
  · have hin' : ¬ (0 < 1 - x₁ ∧ 1 - x₁ < 1 ∧ 0 < 1 - x₂ ∧ 1 - x₂ < 1) := by
      intro h; apply hin; exact ⟨by linarith [h.2.1], by linarith [h.1], by linarith [h.2.2.2],
        by linarith [h.2.2.1]⟩
    rw [fAG_bdry α γ _ _ _ (by linarith) (by linarith) hin', fAG_bdry α γ μ _ _ hμ0 hμ1 hin,
      fAlpha_compl α ⟨a0, a1⟩ ⟨b0, b1⟩]

lemma lik_nonneg' (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (s : Bool) : 0 ≤ lik u s := by
  cases s <;> simp [lik] <;> linarith [hu.1, hu.2]

lemma wavg_mem_Icc' (w₁ w₂ θ₁ θ₂ : ℝ) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) : wavg w₁ w₂ θ₁ θ₂ ∈ Set.Icc (0:ℝ) 1 := by
  unfold wavg
  rcases eq_or_lt_of_le (add_nonneg h₁ h₂) with h | h
  · rw [← h, div_zero]; exact ⟨le_refl _, zero_le_one⟩
  constructor
  · apply div_nonneg _ h.le
    nlinarith [hθ₁.1, hθ₂.1]
  · rw [div_le_one h]; nlinarith [hθ₁.2, hθ₂.2]

lemma binRegret_congr' (f g : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ)
    (hfg : ∀ x₁ ∈ Set.Icc (0:ℝ) 1, ∀ x₂ ∈ Set.Icc (0:ℝ) 1, f x₁ x₂ = g x₁ x₂)
    (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = binRegret g θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by
  unfold binRegret
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  have hA : 0 ≤ 1 - lam := by linarith [hlam.2]
  rw [hfg _ (wavg_mem_Icc' _ _ _ _ (mul_nonneg hA (lik_nonneg' _ hu₁ _))
      (mul_nonneg hlam.1 (lik_nonneg' _ hv₁ _)) hθ₁ hθ₂) _
    (wavg_mem_Icc' _ _ _ _ (mul_nonneg hA (lik_nonneg' _ hu₂ _))
      (mul_nonneg hlam.1 (lik_nonneg' _ hv₂ _)) hθ₁ hθ₂)]

lemma fAlphaGamma_comm (α γ μ x₁ x₂ : ℝ) : fAlphaGamma α γ μ x₁ x₂ = fAlphaGamma α γ μ x₂ x₁ := by
  unfold fAlphaGamma
  have e1 : ((x₁ ≤ 0 ∧ 1 ≤ x₂) ∨ (1 ≤ x₁ ∧ x₂ ≤ 0)) ↔ ((x₂ ≤ 0 ∧ 1 ≤ x₁) ∨ (1 ≤ x₂ ∧ x₁ ≤ 0)) := by
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> exact ⟨h.2, h.1⟩
  simp only [e1, or_comm (a := x₁ ≤ 0), or_comm (a := 1 ≤ x₁), mul_assoc,
    mul_comm (((1 - x₁) / x₁) ^ α)]

theorem binRegret_fAlphaGamma_symmetries (α γ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ)
    (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₂ v₂ u₁ v₁
      = binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ∧
    binRegret (fAlphaGamma α γ ((1 - (1 - lam)) * (1 - θ₂) + (1 - lam) * (1 - θ₁)))
        (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ := by
  constructor
  · rw [← binRegret_swap (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂))]
    congr 1
    funext x₁ x₂
    exact (fAlphaGamma_comm α γ _ x₁ x₂).symm
  · rw [← binRegret_flip (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂
      hlam hu₁ hv₁ hu₂ hv₂]
    have m : ∀ θ ∈ Set.Icc (0:ℝ) 1, 1 - θ ∈ Set.Icc (0:ℝ) 1 :=
      fun θ h => ⟨by linarith [h.2], by linarith [h.1]⟩
    apply binRegret_congr' _ _ _ _ _ _ _ _ _ _ (m θ₂ hθ₂) (m θ₁ hθ₁) (m lam hlam) hv₁ hu₁ hv₂ hu₂
    intro x₁ hx₁ x₂ hx₂
    have hμ : (1 - (1 - lam)) * (1 - θ₂) + (1 - lam) * (1 - θ₁)
        = 1 - ((1 - lam) * θ₁ + lam * θ₂) := by ring
    rw [hμ]
    have h := fAlphaGamma_compl α γ ((1 - lam) * θ₁ + lam * θ₂) (m x₁ hx₁) (m x₂ hx₂)
    simp only [sub_sub_cancel] at h
    exact h

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α γ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ)
    (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₂ v₂ u₁ v₁
      = binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ∧
    binRegret (fAlphaGamma α γ ((1 - (1 - lam)) * (1 - θ₂) + (1 - lam) * (1 - θ₁)))
        (1 - θ₂) (1 - θ₁) (1 - lam) v₁ u₁ v₂ u₂
      = binRegret (fAlphaGamma α γ ((1 - lam) * θ₁ + lam * θ₂)) θ₁ θ₂ lam u₁ v₁ u₂ v₂ :=
  binRegret_fAlphaGamma_symmetries α γ θ₁ θ₂ lam u₁ v₁ u₂ v₂ hθ₁ hθ₂ hlam hu₁ hv₁ hu₂ hv₂
