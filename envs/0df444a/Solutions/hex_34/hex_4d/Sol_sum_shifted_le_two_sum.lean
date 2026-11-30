-- Prove2me | solution 1 for sum_shifted_le_two_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:10:54.348951+00:00
-- url     : https://prove2.me/submissions/ede45c12-8f71-4e52-839e-84599a01c346

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {f : ℕ → ℝ} (hf : ∀ k, 0 ≤ f k) (K : ℕ) :
    ∑ k ∈ Finset.range K, (f (k + 1) + f (k + 2)) ≤
    2 * ∑ k ∈ Finset.range (K + 2), f k := by
  -- Split the sum: Σ (f(k+1) + f(k+2)) = Σ f(k+1) + Σ f(k+2)
  have hsplit : ∑ k ∈ Finset.range K, (f (k + 1) + f (k + 2)) =
      ∑ k ∈ Finset.range K, f (k + 1) + ∑ k ∈ Finset.range K, f (k + 2) :=
    Finset.sum_add_distrib
  rw [hsplit]
  -- Each shifted sum is a subset of the full range [0, K+2)
  have h1 : ∑ k ∈ Finset.range K, f (k + 1) ≤ ∑ k ∈ Finset.range (K + 2), f k := by
    -- Σ_{k<K} f(k+1) sums over f(1), f(2), ..., f(K)
    -- which is a subset of f(0), f(1), ..., f(K+1) = range (K+2)
    -- Reindex: the shifted range maps to {1, ..., K} ⊆ {0, ..., K+1}
    set s : Finset ℕ := Finset.map ⟨(· + 1), add_left_injective 1⟩ (Finset.range K) with hs_def
    have hbij : ∑ k ∈ Finset.range K, f (k + 1) = ∑ j ∈ s, f j := by
      rw [hs_def, Finset.sum_map]; rfl
    rw [hbij]
    have hsub : s ⊆ Finset.range (K + 2) := by
      intro x hx
      rw [hs_def] at hx
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Finset.mem_range]; omega
    -- sum over subset ≤ sum over superset when extra terms are nonnegative
    have hdiff : ∑ j ∈ s, f j = ∑ j ∈ Finset.range (K + 2), f j -
        ∑ j ∈ (Finset.range (K + 2) \ s), f j := by
      rw [← Finset.sum_sdiff hsub]; ring
    rw [hdiff]
    have hnn : 0 ≤ ∑ j ∈ (Finset.range (K + 2) \ s), f j := Finset.sum_nonneg (fun i _ => hf i)
    linarith
  have h2 : ∑ k ∈ Finset.range K, f (k + 2) ≤ ∑ k ∈ Finset.range (K + 2), f k := by
    -- Σ_{k<K} f(k+2) sums over f(2), f(3), ..., f(K+1)
    -- which is a subset of f(0), f(1), ..., f(K+1) = range (K+2)
    set s : Finset ℕ := Finset.map ⟨(· + 2), add_left_injective 2⟩ (Finset.range K) with hs_def
    have hbij : ∑ k ∈ Finset.range K, f (k + 2) = ∑ j ∈ s, f j := by
      rw [hs_def, Finset.sum_map]; rfl
    rw [hbij]
    have hsub : s ⊆ Finset.range (K + 2) := by
      intro x hx
      rw [hs_def] at hx
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Finset.mem_range]; omega
    have hdiff : ∑ j ∈ s, f j = ∑ j ∈ Finset.range (K + 2), f j -
        ∑ j ∈ (Finset.range (K + 2) \ s), f j := by
      rw [← Finset.sum_sdiff hsub]; ring
    rw [hdiff]
    have hnn : 0 ≤ ∑ j ∈ (Finset.range (K + 2) \ s), f j := Finset.sum_nonneg (fun i _ => hf i)
    linarith
  calc ∑ k ∈ Finset.range K, f (k + 1) + ∑ k ∈ Finset.range K, f (k + 2)
    _ ≤ ∑ k ∈ Finset.range (K + 2), f k + ∑ k ∈ Finset.range (K + 2), f k := add_le_add h1 h2
    _ = 2 * ∑ k ∈ Finset.range (K + 2), f k := by ring
