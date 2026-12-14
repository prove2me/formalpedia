-- Prove2me | solution 1 for FTOneShotEnt.lemma_5_2_2
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:32:57.512935+00:00
-- url     : https://prove2.me/submissions/378d85fa-5104-44b7-8854-ff2a9ab0bd3d

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves

open MeasureTheory FTOneShotEnt

private lemma restrict_refl {V : Type*} [Fintype V] [DecidableEq V] (Φ : Op V → Op V) :
    restrictChannel (Function.Embedding.refl V) Φ = Φ := by
  funext ρ
  have he : embedState (Function.Embedding.refl V) ρ = ρ := by
    ext i j
    simp [embedState]
  unfold restrictChannel
  rw [he]
  ext a b
  simp [ptraceTo, ite_and, Finset.sum_ite_irrel]

theorem solution {V : Type*} [Fintype V] [DecidableEq V] (C₁ C₂ C₃ : Circuit V)
    (Λ₁ lam₁ Λ₂ lam₂ : ℝ) (h₂₁ : Gtrsim Λ₁ lam₁ C₂ C₁) (h₃₂ : Gtrsim Λ₂ lam₂ C₃ C₂) :
    ∃ Λ lam : ℝ, Gtrsim Λ lam C₃ C₁ := by
  obtain ⟨hΛ₁, hl₁, sim₂₁⟩ := h₂₁
  obtain ⟨hΛ₂, hl₂, sim₃₂⟩ := h₃₂
  refine ⟨Λ₁ * Λ₂ ^ lam₁, lam₂ * lam₁, mul_pos hΛ₁ (Real.rpow_pos_of_pos hΛ₂ _),
    mul_pos hl₂ hl₁, ?_⟩
  intro Ω _ μ _ p hp hp₁ F₃ hF₃
  obtain ⟨F₂, hF₂, eq₂⟩ := sim₃₂ Ω μ p hp hp₁ F₃ hF₃
  let q := Λ₂ * p ^ lam₂
  have hq : 0 ≤ q := mul_nonneg hΛ₂.le (Real.rpow_nonneg hp _)
  have hmin : 0 ≤ min q 1 := le_min hq zero_le_one
  have hcap : IsLocalStochastic μ F₂ (min q 1) := by
    rcases le_total q 1 with h | h
    · rw [min_eq_left h]
      exact hF₂
    · rw [min_eq_right h]
      refine ⟨hF₂.1, fun W => ?_⟩
      rw [one_pow, ENNReal.ofReal_one]
      exact prob_le_one
  obtain ⟨F₁, hF₁, eq₁⟩ := sim₂₁ Ω μ (min q 1) hmin (min_le_right _ _) F₂ hcap
  refine ⟨F₁, ⟨hF₁.1, ?_⟩, ?_⟩
  · have hbound : Λ₁ * (min q 1) ^ lam₁ ≤ Λ₁ * Λ₂ ^ lam₁ * p ^ (lam₂ * lam₁) := by
      calc
        _ ≤ Λ₁ * q ^ lam₁ :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hmin (min_le_left _ _) hl₁.le) hΛ₁.le
        _ = _ := by
          rw [Real.rpow_mul hp, mul_assoc, ← Real.mul_rpow hΛ₂.le (Real.rpow_nonneg hp lam₂)]
    intro W
    exact (hF₁.2 W).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (mul_nonneg hΛ₁.le (Real.rpow_nonneg hmin _)) hbound W.card))
  · intro ω
    rw [eq₁ ω, restrict_refl, eq₂ ω]
