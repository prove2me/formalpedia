-- Prove2me | solution 1 for BOLDSelect.Balance.normal_pairwise_chernoff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:27:06.510946+00:00
-- url     : https://prove2.me/submissions/2c3b3f26-5fe2-4bda-b929-21bc7cfa5410

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Theorems.hex_a4.hex_e9.Thm_BOLDSelect_Balance_pairwise_chernoff_bound

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

lemma ge6_mgf (θ : ℝ) (v : ℝ≥0) (l : ℝ) :
    ∫⁻ w, ENNReal.ofReal (Real.exp (l * w)) ∂(gaussianReal θ v) =
      ENNReal.ofReal (Real.exp (θ * l + (v : ℝ) * l ^ 2 / 2)) := by
  have hint : Integrable (fun ω : ℝ => Real.exp (l * ω)) (gaussianReal θ v) := by
    simpa using integrable_exp_mul_gaussianReal (μ := θ) (v := v) l
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall (fun ω => (Real.exp_pos _).le))]
  have := congrFun (mgf_id_gaussianReal (μ := θ) (v := v)) l
  simp only [mgf, id] at this
  rw [this]

lemma ge6_pow (a : ℝ) (m : ℕ) :
    (ENNReal.ofReal (Real.exp a)) ^ m = ENNReal.ofReal (Real.exp (m * a)) := by
  rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution {M : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x)) (μ : Fin M → ℝ)
    (W : Fin M → ℕ → Ω → ℝ) (hW : ObsArray P (fun x => Fam x (μ x)) W)
    (x y : Fin M) (hxy : x ≠ y) (hμ : μ y ≤ μ x) (m₁ m₂ : ℕ) (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    P {ω | (∑ k ∈ Finset.range m₁, W x k ω) / m₁ ≤ (∑ k ∈ Finset.range m₂, W y k ω) / m₂} ≤
      ENNReal.ofReal (Real.exp (-((μ x - μ y) ^ 2 /
        (2 * ((s x : ℝ) / m₁ + (s y : ℝ) / m₂))))) := by
  have hm₁ : (0 : ℝ) < m₁ := by exact_mod_cast h₁
  have hm₂ : (0 : ℝ) < m₂ := by exact_mod_cast h₂
  have hsx : 0 < (s x : ℝ) := by have := hs x; positivity
  have hsy : 0 < (s y : ℝ) := by have := hs y; positivity
  set V := (s x : ℝ) / m₁ + (s y : ℝ) / m₂ with hV
  have hVpos : 0 < V := by positivity
  set δ := μ x - μ y with hδ
  have hδ0 : 0 ≤ δ := by simp only [hδ]; linarith
  set γ := δ / V with hγ
  have hγ0 : 0 ≤ γ := div_nonneg hδ0 hVpos.le
  have h := (pairwise_chernoff_bound P (fun x => Fam x (μ x)) W hW x y hxy m₁ m₂ γ hγ0).1
  refine h.trans (le_of_eq ?_)
  simp only [hFam, ge6_mgf, ge6_pow]
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  congr 2
  simp only [hγ, hV, hδ]
  field_simp
  ring


