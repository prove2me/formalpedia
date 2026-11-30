-- Prove2me | solution 1 for FoundationsML.ModelSelection.square_losses_zhang_condition_equality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:46:07.204864+00:00
-- url     : https://prove2.me/submissions/66fe7ec3-db08-4d11-bce4-b99e94cf53eb

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Theorems.hex_26.hex_90.Thm_FoundationsML_ModelSelection_square_and_squared_hinge_phi_loss_pointwise_min

open FoundationsML.ModelSelection

theorem solution :
    (∀ {X : Type} (η : X → ℝ) (x : X), η x ∈ Set.Icc (0 : ℝ) 1 → ∀ u : ℝ,
      (∀ v, PhiLossPointwise η (fun t => (1 + t) ^ 2) x u ≤
        PhiLossPointwise η (fun t => (1 + t) ^ 2) x v) →
      |BayesScore η x| ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) *
        (PhiLossPointwise η (fun t => (1 + t) ^ 2) x 0 -
          PhiLossPointwise η (fun t => (1 + t) ^ 2) x u)) ∧
    (∀ {X : Type} (η : X → ℝ) (x : X), η x ∈ Set.Icc (0 : ℝ) 1 → ∀ u : ℝ,
      (∀ v, PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u ≤
        PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x v) →
      |BayesScore η x| ^ (2 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℝ) *
        (PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x 0 -
          PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u)) ∧
    (∀ c : ℝ, 0 ≤ c → c < 1 / 2 → ∀ η₀ : ℝ, η₀ ∈ Set.Icc (0 : ℝ) 1 → η₀ ≠ 1 / 2 →
      c ^ (2 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) (fun t => (1 + t) ^ 2) () 0 -
          PhiLossPointwise (fun _ : Unit => η₀) (fun t => (1 + t) ^ 2) () (2 * η₀ - 1)) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ) ∧
      c ^ (2 : ℝ) * (PhiLossPointwise (fun _ : Unit => η₀) (fun t => (max 0 (1 + t)) ^ 2) () 0 -
          PhiLossPointwise (fun _ : Unit => η₀) (fun t => (max 0 (1 + t)) ^ 2) ()
            (2 * η₀ - 1)) <
        |BayesScore (fun _ : Unit => η₀) ()| ^ (2 : ℝ)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X η x hη u hmin
    obtain ⟨hlow, hval, -, -⟩ := square_and_squared_hinge_phi_loss_pointwise_min (η x) hη.1 hη.2
    have hu : PhiLossPointwise η (fun t => (1 + t) ^ 2) x u = 4 * η x * (1 - η x) := by
      have h1 := hmin (2 * η x - 1)
      have h2 := hlow u
      simp only [PhiLossPointwise] at h1 ⊢
      rw [hval] at h1
      linarith
    rw [hu]
    simp only [PhiLossPointwise, BayesScore, Real.rpow_two, sq_abs]
    ring
  · intro X η x hη u hmin
    obtain ⟨-, -, hlow, hval⟩ := square_and_squared_hinge_phi_loss_pointwise_min (η x) hη.1 hη.2
    have hu : PhiLossPointwise η (fun t => (max 0 (1 + t)) ^ 2) x u = 4 * η x * (1 - η x) := by
      have h1 := hmin (2 * η x - 1)
      have h2 := hlow u
      simp only [PhiLossPointwise] at h1 ⊢
      rw [hval] at h1
      linarith
    rw [hu]
    simp only [PhiLossPointwise, BayesScore, Real.rpow_two, sq_abs]
    norm_num
    ring
  · intro c hc0 hc η₀ hη hne
    obtain ⟨-, hval, -, hval2⟩ := square_and_squared_hinge_phi_loss_pointwise_min η₀ hη.1 hη.2
    have ht : 0 < (η₀ - 1 / 2) ^ 2 := by
      have : η₀ - 1 / 2 ≠ 0 := sub_ne_zero.mpr hne
      positivity
    have hc2 : c ^ 2 < 1 / 4 := by nlinarith
    refine ⟨?_, ?_⟩
    · simp only [PhiLossPointwise, BayesScore, Real.rpow_two, sq_abs]
      rw [hval]
      nlinarith
    · simp only [PhiLossPointwise, BayesScore, Real.rpow_two, sq_abs]
      rw [hval2]
      norm_num
      nlinarith
