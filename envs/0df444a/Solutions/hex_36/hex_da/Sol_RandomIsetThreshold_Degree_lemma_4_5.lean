-- Prove2me | solution 1 for RandomIsetThreshold.Degree.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:58:43.835376+00:00
-- url     : https://prove2.me/submissions/d5534a8b-af0d-4f45-94bb-0d02ef8f74fa

import Mathlib
import Theorems.hex_98.hex_ea.Thm_RandomIsetThreshold_Degree_lemma_4_5_M
import Theorems.hex_d9.hex_20.Thm_RandomIsetThreshold_Degree_lemma_4_5_O
import Theorems.hex_42.hex_b6.Thm_RandomIsetThreshold_Degree_lemma_4_5_C

open MeasureTheory
open scoped ENNReal BigOperators
open RandomIsetThreshold.Degree

universe u_lemma_4_5

theorem solution
(r : ℕ) (hr : 2 ≤ r) (ε : ℝ) (hε : 0 < ε ∧ ε ≤ 1) :
    ∃ d₀ : ℝ, Real.exp 1 ≤ d₀ ∧
      ∃ ξ₀ : ℝ, 0 < ξ₀ ∧ ξ₀ ≤ 1 / 2 ∧ ∃ n₁ : ℕ, 4 ≤ n₁ ∧
      ∀ (d ξ : ℝ), d₀ ≤ d → 0 < ξ → ξ ≤ ξ₀ →
      ∀ n : ℕ, n₁ ≤ n → ∀ p : unitInterval, Regime n r p d ξ →
      ∀ κ : ℝ, 0 < κ ∧ κ < 1 / Real.exp 1 → noiseRate n r p κ ≤ 1 / 2 →
      ∀ (Ω : Type u_lemma_4_5) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (f : Cube n r → Ω → Vector n), SeedMeasurable f →
      let T := horizon n r p ε κ
      let K := blockCount ε
      let L := scale n r p
      let ell := Real.log ((n : ℝ) ^ (r - 1) * (p : ℝ))
      sectionProbability (n := n) (r := r) p κ μ (eventM p ε κ)ᶜ ≤ (T : ℝ) ^ 2 * Real.exp (-ell * L) ∧
      sectionProbability (n := n) (r := r) p κ μ ((eventO p ε κ)ᶜ ∩ eventM p ε κ) ≤
        (T : ℝ) ^ (4 * K) * Real.exp (-ell * L) ∧
      sectionProbability (n := n) (r := r) p κ μ ((eventC p ε κ f)ᶜ ∩ eventE p ε κ f ∩ eventM p ε κ) ≤
        (T : ℝ) ^ (2 * K) * Real.exp (-ell * L / (4 * (r : ℝ) * ((r : ℝ) - 1))) := by
  obtain ⟨d1, hd1, x1, hx1, hx1', n1, hn1, H1⟩ := lemma_4_5_M.{u_lemma_4_5} r hr ε hε
  obtain ⟨d2, hd2, x2, hx2, hx2', n2, hn2, H2⟩ := lemma_4_5_O.{u_lemma_4_5} r hr ε hε
  obtain ⟨d3, hd3, x3, hx3, hx3', n3, hn3, H3⟩ := lemma_4_5_C.{u_lemma_4_5} r hr ε hε
  refine ⟨max d1 (max d2 d3), le_trans hd1 (le_max_left _ _), min x1 (min x2 x3),
    lt_min hx1 (lt_min hx2 hx3), le_trans (min_le_left _ _) hx1', max n1 (max n2 n3),
    le_trans hn1 (le_max_left _ _), ?_⟩
  intro d ξ hd hξ hξ' n hn p hreg κ hκ hτ Ω _ μ _ f hf
  have hd1' : d1 ≤ d := le_trans (le_max_left _ _) hd
  have hd2' : d2 ≤ d := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hd
  have hd3' : d3 ≤ d := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hd
  have hx1'' : ξ ≤ x1 := le_trans hξ' (min_le_left _ _)
  have hx2'' : ξ ≤ x2 := le_trans hξ' (le_trans (min_le_right _ _) (min_le_left _ _))
  have hx3'' : ξ ≤ x3 := le_trans hξ' (le_trans (min_le_right _ _) (min_le_right _ _))
  have hn1' : n1 ≤ n := le_trans (le_max_left _ _) hn
  have hn2' : n2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn3' : n3 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  exact ⟨H1 d ξ hd1' hξ hx1'' n hn1' p hreg κ hκ hτ Ω μ f hf,
    H2 d ξ hd2' hξ hx2'' n hn2' p hreg κ hκ hτ Ω μ f hf,
    H3 d ξ hd3' hξ hx3'' n hn3' p hreg κ hκ hτ Ω μ f hf⟩
