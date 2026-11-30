-- Prove2me | solution 1 for OnlineRealSampling.Exact.theorem_1_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:22:44.529235+00:00
-- url     : https://prove2.me/submissions/912cb653-9de9-44bb-9b18-a724cd16fbf3

import Mathlib
import Definitions.hex_8c.hex_74.Def_OnlineRealSampling_Exact_Online
import Theorems.hex_fc.hex_14.Thm_OnlineRealSampling_Exact_Aux_online_exact
import Theorems.hex_fc.hex_5e.Thm_OnlineRealSampling_Exact_Aux_entropy_nonneg
import Theorems.hex_f3.hex_5a.Thm_OnlineRealSampling_Exact_theorem_4_2
import Theorems.hex_fc.hex_83.Thm_OnlineRealSampling_Exact_Aux_part3_resources
import Theorems.hex_31.hex_91.Thm_OnlineRealSampling_Exact_Aux_part4_time

open MeasureTheory
open scoped ENNReal

open OnlineRealSampling.Exact

theorem solution :
    (∀ (w : ℕ) (Ξ : Type) (env : Ξ → List ℕ → CDFOracle), (∀ ξ h, (env ξ h).Valid) →
      ∀ (ξ : Ξ) (n : ℕ),
        coinMeasure {ω | outputs w 0 env ξ ω n = none} = 0 ∧
        ∀ xs : List ℕ, xs.length = n →
          coinMeasure {ω | outputs w 0 env ξ ω n = some xs} =
            ∏ i ∈ Finset.range n, ENNReal.ofReal (pmf (env ξ (xs.take i)).F (xs.getD i 0))) ∧
    (∀ (w : ℕ) (Ξ : Type) [MeasurableSpace Ξ] (μ : Measure Ξ) [IsProbabilityMeasure μ]
        (env : Ξ → List ℕ → CDFOracle), AdmissibleEnv env → ∀ n : ℕ, 1 ≤ n →
      Integrable (lossVar w 0 env n) (onlineMeasure μ) ∧
        0 ≤ entropyLoss w μ 0 env n ∧ entropyLoss w μ 0 env n ≤ 11 * lg (n + 2)) ∧
    (∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (Ξ : Type) [MeasurableSpace Ξ] (μ : Measure Ξ)
        [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle), AdmissibleEnv env →
      ∀ i : ℕ, 1 ≤ i →
        (∀ (p : Ξ × (ℕ → Bool)) (r : IterRecord), record w 0 env i p = some r →
          (r.after.bits : ℝ) ≤ K * slog i) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.space) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (slog i) +
            ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ)) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.calls) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.ops) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ) ∧
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.maxBits) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * (ENNReal.ofReal (slog i) +
            ∫⁻ p, logOutput w 0 env i p ∂(onlineMeasure μ))) ∧
    (∀ g : Polynomial ℝ, ∃ K : ℝ, ∀ w : ℕ, 1 ≤ w → ∀ (Ξ : Type) [MeasurableSpace Ξ]
        (μ : Measure Ξ) [IsProbabilityMeasure μ] (env : Ξ → List ℕ → CDFOracle)
        (Cb : Ξ → List ℕ → ℝ → ℝ → ℝ), AdmissibleEnv env →
        (∀ h x ν, Measurable (fun ξ => Cb ξ h x ν)) → ∀ i : ℕ, 1 ≤ i →
        (∀ ξ h, h.length = i - 1 →
          CostBound w (env ξ h).toOracleAccess (Cb ξ h) ∧ Efficient g (Cb ξ h)) →
        ∫⁻ p, iterResource w 0 env (fun r => r.usage.time) i p ∂(onlineMeasure μ) ≤
          ENNReal.ofReal K * ∫⁻ p, iterCostTerm w 0 env Cb i p ∂(onlineMeasure μ)) := by
  refine ⟨?_, ?_, Aux.part3_resources, Aux.part4_time⟩
  · intro w Ξ env hv ξ n
    exact Aux.online_exact w 0 Ξ env hv ξ n
  · intro w Ξ _ μ _ env henv n hn
    obtain ⟨hI, hL⟩ := theorem_4_2 w μ env henv 0 le_rfl zero_le_one n hn
    refine ⟨hI, Aux.entropy_nonneg w 0 μ env henv.valid n, ?_⟩
    simpa using hL
