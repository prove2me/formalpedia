-- Prove2me | solution 1 for GPhNGIDiffusion.EMError.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:50:30.681664+00:00
-- url     : https://prove2.me/submissions/61f59e53-816f-4bd7-967c-2b8467130c9b

import Theorems.hex_db.hex_c9.Thm_GPhNGIDiffusion_EMError_lemma_A_2_lipschitz
import Theorems.hex_9f.hex_33.Thm_GPhNGIDiffusion_EMError_lemma_A_2_irreducible

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

open GPhNGIDiffusion.EMError in
theorem solution {d : ℕ} (M : Model d) (η : ℝ) (hη : 0 < η) :
    (∀ (f : EthierKurtz.SDEState d → ℝ) (K : ℝ), Measurable f → (∃ K' : ℝ, ∀ x, |f x| ≤ K') →
        (∀ᵐ x ∂volume, |f x| ≤ K) → ∀ x y,
          |emOp M.drift M.σ η f x - emOp M.drift M.σ η f y| ≤
            K * (1 + M.Cop * η) * opNorm M.σ⁻¹ ^ 2 * opNorm M.σ * η ^ (-(1 / 2 : ℝ))
              * Real.sqrt d * ‖x - y‖) ∧
    (∀ f : EthierKurtz.SDEState d → ℝ, Measurable f → (∃ K' : ℝ, ∀ x, |f x| ≤ K') →
        Continuous (emOp M.drift M.σ η f)) ∧
    (∀ k : ℕ, 1 ≤ k → ∀ (x y : EthierKurtz.SDEState d) (r : ℝ), 0 < r →
        0 < emLaw M.drift M.σ η (Measure.dirac x) k (Metric.closedBall y r)) := by
  refine ⟨lemma_A_2_lipschitz M η hη, ?_, lemma_A_2_irreducible M η hη⟩
  intro f hf hb
  obtain ⟨K', hK'⟩ := hb
  set C := K' * (1 + M.Cop * η) * opNorm M.σ⁻¹ ^ 2 * opNorm M.σ * η ^ (-(1 / 2 : ℝ))
    * Real.sqrt d
  have hL : ∀ x y, |emOp M.drift M.σ η f x - emOp M.drift M.σ η f y| ≤ C * ‖x - y‖ :=
    lemma_A_2_lipschitz M η hη f K' hf ⟨K', hK'⟩ (Filter.Eventually.of_forall hK')
  rw [Metric.continuous_iff]
  intro b ε hε
  refine ⟨ε / (|C| + 1), by positivity, fun a ha => ?_⟩
  rw [Real.dist_eq]
  rw [dist_eq_norm] at ha
  have h1 := hL a b
  have hC : C * ‖a - b‖ ≤ |C| * ‖a - b‖ :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)
  have h2 : (|C| + 1) * ‖a - b‖ < ε := by
    rw [lt_div_iff₀ (by positivity)] at ha; linarith
  nlinarith [norm_nonneg (a - b), abs_nonneg C]
