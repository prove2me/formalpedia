-- Prove2me | solution 1 for PeriodicMAB.Upper.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:47:30.548501+00:00
-- url     : https://prove2.me/submissions/5f7be47d-460e-4d4f-a655-626ea2a7b61b

import Mathlib
import Definitions.hex_16.hex_be.Def_PeriodicMAB_Upper_Model
import Definitions.hex_81.hex_a6.Def_PeriodicMAB_Upper_Spectral
import Theorems.hex_43.hex_37.Thm_PeriodicMAB_Upper_epsTilde_sup_tail_grid

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
open PeriodicMAB.Upper

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ε : ℕ → Ω → ℝ) (σ : ℝ≥0) (hσ : 0 < σ) (hε : IsSubGaussianNoise P ε σ)
    (n k : ℕ) (hn : 1 ≤ n) (δ : ℝ) (hδ : 0 < δ) :
    P {ω | ∃ v ∈ Set.Icc (0 : ℝ) (1 / 2), δ ≤ ‖epsTilde ε n k v ω‖} ≤
      ENNReal.ofReal (48 * n * Real.exp (-(n * δ ^ 2 / (4 * (σ : ℝ) ^ 2)) * (1 - Real.pi / 24) ^ 2)) := by
  have h := epsTilde_sup_tail_grid P ε σ hσ hε n k (12 * n) hn (by omega) δ hδ
  have hsub : {ω | ∃ v ∈ Set.Icc (0 : ℝ) (1 / 2), δ ≤ ‖epsTilde ε n k v ω‖} ⊆
      {ω | ∃ v : ℝ, δ ≤ ‖epsTilde ε n k v ω‖} := by
    intro ω ⟨v, _, hv⟩; exact ⟨v, hv⟩
  refine (measure_mono hsub).trans (h.trans (ENNReal.ofReal_le_ofReal ?_))
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hcast : ((12 * n - n + 1 : ℕ) : ℝ) = 11 * n + 1 := by
    rw [show 12 * n - n + 1 = 11 * n + 1 by omega]; push_cast; ring
  rw [hcast]
  push_cast
  rw [show (4 : ℝ) * (12 * n) = 48 * n by ring]
  gcongr
  have hσ2 : (0 : ℝ) < (σ : ℝ) ^ 2 := by have : (0 : ℝ) < σ := hσ; positivity
  have hpi2 : 3 / 24 ≤ Real.pi / 24 := by linarith [Real.pi_gt_three]
  have hpi1 : Real.pi / 24 ≤ 1 := by linarith [Real.pi_le_four]
  have hsq : (1 - Real.pi / 24) ^ 2 ≤ 11 / 12 := by nlinarith
  have hfrac : 11 / 12 ≤ (11 * (n : ℝ) + 1) / (12 * n) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  have hA : 0 ≤ n * δ ^ 2 / (4 * (σ : ℝ) ^ 2) := by positivity
  have key : n * δ ^ 2 / (4 * (σ : ℝ) ^ 2) * (1 - Real.pi / 24) ^ 2 ≤
      n * δ ^ 2 * (11 * n + 1) / (4 * (σ : ℝ) ^ 2 * (12 * n)) := by
    have e : n * δ ^ 2 * (11 * n + 1) / (4 * (σ : ℝ) ^ 2 * (12 * n)) =
        n * δ ^ 2 / (4 * (σ : ℝ) ^ 2) * ((11 * n + 1) / (12 * n)) := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (hsq.trans hfrac) hA
  linarith
