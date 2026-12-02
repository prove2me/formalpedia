-- Prove2me | solution 1 for MLLangevin.General.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:33:48.363039+00:00
-- url     : https://prove2.me/submissions/45baa2a7-3603-47c8-a4e3-e95181e8fde0

import Mathlib
import Definitions.hex_2c.hex_de.Def_MLLangevin_General_Setting
import Theorems.hex_7c.hex_36.Thm_MLLangevin_General_variance_levelG_le

open MLLangevin.General MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

theorem solution {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (W : ℝ≥0 → Ω → Rd d) (hW : EthierKurtz.IsStandardBrownian P W)
    (b : Rd d → Rd d) (σ : Rd d → (Rd d →L[ℝ] Rd d))
    (hb : ∃ K, LipschitzWith K b) (hσ : ∃ K, LipschitzWith K σ)
    (f : Rd d → ℝ) (hf : ∃ K, LipschitzWith K f) (πγ : ℝ → Measure (Rd d))
    (α 𝔞 η₀ : ℝ) (x₀ : Rd d) (c₁ : Rd d → ℝ) (c₂ c₄ : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1) (h𝔞 : 1 ≤ 𝔞 ∧ 𝔞 ≤ 2)
    (hH1 : H1 P b σ W f πγ α η₀ c₁) (hH2 : H2 P b σ W x₀ η₀ 𝔞 c₂)
    (hH4 : H4 P b σ W x₀ η₀ c₁ c₄)
    (τ T : ℝ) (hτ : 0 ≤ τ) (hτT : τ < T) (γ₀ : ℝ) (hγ₀ : 0 ≤ γ₀ ∧ γ₀ ≤ η₀)
    (γ : ℝ) (hγ : 0 < γ ∧ γ ≤ γ₀) (hαγ : α * γ ≤ 1) (hγ2 : γ ≤ 1 / 2) :
    evariance (fun ω => (T - τ)⁻¹ * ∫ s in τ..T, Gproc b σ f γ x₀ W s ω) P
      ≤ ENNReal.ofReal (16 * Real.exp 1 * α⁻¹ * max (c₂ ^ 2) (c₂ * c₄) * lipConst f ^ 2
          / (T - τ) * γ ^ 𝔞 * Real.log (1 / γ)) :=
  variance_levelG_le P W hW b σ hb hσ f hf πγ α 𝔞 η₀ x₀ c₁ c₂ c₄ hα h𝔞 hH1 hH2 hH4 τ T hτ hτT
    γ ⟨hγ.1, hγ.2.trans hγ₀.2⟩ hαγ hγ2
