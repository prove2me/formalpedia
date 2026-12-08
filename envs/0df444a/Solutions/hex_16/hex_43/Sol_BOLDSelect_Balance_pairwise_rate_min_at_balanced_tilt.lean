-- Prove2me | solution 1 for BOLDSelect.Balance.pairwise_rate_min_at_balanced_tilt
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T14:51:35.254458+00:00
-- url     : https://prove2.me/submissions/76017c79-42c8-4b10-bc0a-d99cc2d73a73

import Theorems.hex_41.hex_79.Thm_BOLDSelect_Balance_legendre_logMGF_at_tilted_mean

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma mb_logMGF (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : l ∈ integrableExpSet id F) :
    BellWilliams2001.ThresholdPolicy.logMGF F id l = ((cgf id F l : ℝ) : EReal) := by
  have hint : Integrable (fun w => Real.exp (l * w)) F := hl
  have hc0 : 0 < ∫ w, Real.exp (l * w) ∂F := integral_exp_pos hint
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[F] fun t => Real.exp (l * id t) :=
    Filter.Eventually.of_forall fun t => (Real.exp_pos _).le
  unfold BellWilliams2001.ThresholdPolicy.logMGF
  show ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (l * ω)) ∂F) = _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ENNReal.log_ofReal_of_pos hc0]
  simp [cgf, mgf]

lemma mb_lower (F : Measure ℝ) [IsProbabilityMeasure F] (l v : ℝ)
    (hl : l ∈ integrableExpSet id F) :
    ENNReal.ofReal (l * v - cgf id F l) ≤
      (BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF F id) v).toENNReal := by
  have h : (((l * v - cgf id F l : ℝ)) : EReal) ≤
      BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF F id) v := by
    unfold BellWilliams2001.ThresholdPolicy.legendre
    refine le_trans ?_ (le_iSup _ l)
    rw [mb_logMGF F l hl, ← EReal.coe_sub]
  calc ENNReal.ofReal (l * v - cgf id F l)
      = (((l * v - cgf id F l : ℝ)) : EReal).toENNReal := (EReal.real_coe_toENNReal _).symm
    _ ≤ _ := EReal.toENNReal_le_toENNReal h

lemma mb_at (F : Measure ℝ) [IsProbabilityMeasure F] (l u : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (hu : deriv (cgf id F) l = u) :
    (BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF F id) u).toENNReal =
      ENNReal.ofReal (l * u - cgf id F l) := by
  rw [← hu, legendre_logMGF_at_tilted_mean F l hl]
  exact EReal.real_coe_toENNReal _

lemma mb_nonneg (F : Measure ℝ) [IsProbabilityMeasure F] (l u : ℝ)
    (hl : l ∈ interior (integrableExpSet id F)) (hu : deriv (cgf id F) l = u) :
    0 ≤ l * u - cgf id F l := by
  have h0 : (0 : ℝ) ∈ integrableExpSet id F := by
    show Integrable (fun w => Real.exp (0 * id w)) F
    simp
  have h : (((0 * u - cgf id F 0 : ℝ)) : EReal) ≤
      BellWilliams2001.ThresholdPolicy.legendre
        (BellWilliams2001.ThresholdPolicy.logMGF F id) u := by
    unfold BellWilliams2001.ThresholdPolicy.legendre
    refine le_trans ?_ (le_iSup _ (0 : ℝ))
    rw [mb_logMGF F 0 h0, ← EReal.coe_sub]
  rw [← hu, legendre_logMGF_at_tilted_mean F l hl, hu] at h
  have hc : cgf id F 0 = 0 := by simp [cgf, mgf]
  rw [hc] at h
  simp only [zero_mul, sub_zero] at h
  exact_mod_cast h

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F₁ F₂ : Measure ℝ) [IsProbabilityMeasure F₁]
    [IsProbabilityMeasure F₂] (l₁ l₂ u : ℝ)
    (hl₁ : l₁ ∈ interior (integrableExpSet id F₁)) (hl₂ : l₂ ∈ interior (integrableExpSet id F₂))
    (hu₁ : deriv (cgf id F₁) l₁ = u) (hu₂ : deriv (cgf id F₂) l₂ = u)
    (α₁ α₂ : ℝ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (hbal : α₁ * l₁ + α₂ * l₂ = 0) :
    (∀ v : ℝ,
      ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) u).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) u).toENNReal ≤
      ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) v).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) v).toENNReal) ∧
    ∀ S : Set ℝ, u ∈ S →
      (⨅ v ∈ S, ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) v).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) v).toENNReal) =
      ENNReal.ofReal (α₁ * (l₁ * u - cgf id F₁ l₁) + α₂ * (l₂ * u - cgf id F₂ l₂)) := by
  have c₁ := mb_nonneg F₁ l₁ u hl₁ hu₁
  have c₂ := mb_nonneg F₂ l₂ u hl₂ hu₂
  have hval : ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) u).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) u).toENNReal =
      ENNReal.ofReal (α₁ * (l₁ * u - cgf id F₁ l₁) + α₂ * (l₂ * u - cgf id F₂ l₂)) := by
    rw [mb_at F₁ l₁ u hl₁ hu₁, mb_at F₂ l₂ u hl₂ hu₂, ← ENNReal.ofReal_mul hα₁,
      ← ENNReal.ofReal_mul hα₂, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hmin : ∀ v : ℝ,
      ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) u).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) u).toENNReal ≤
      ENNReal.ofReal α₁ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₁ id) v).toENNReal +
        ENNReal.ofReal α₂ * (BellWilliams2001.ThresholdPolicy.legendre
          (BellWilliams2001.ThresholdPolicy.logMGF F₂ id) v).toENNReal := by
    intro v
    rw [hval]
    have e : α₁ * (l₁ * u - cgf id F₁ l₁) + α₂ * (l₂ * u - cgf id F₂ l₂) =
        α₁ * (l₁ * v - cgf id F₁ l₁) + α₂ * (l₂ * v - cgf id F₂ l₂) := by
      linear_combination (u - v) * hbal
    rw [e]
    refine le_trans ENNReal.ofReal_add_le ?_
    rw [ENNReal.ofReal_mul hα₁, ENNReal.ofReal_mul hα₂]
    gcongr
    · exact mb_lower F₁ l₁ v (interior_subset hl₁)
    · exact mb_lower F₂ l₂ v (interior_subset hl₂)
  refine ⟨hmin, fun S hS => ?_⟩
  rw [← hval]
  apply le_antisymm
  · exact iInf₂_le u hS
  · exact le_iInf₂ fun v _ => hmin v


