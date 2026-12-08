-- Prove2me | Definitions.hex_b6.hex_d9.Def_Prove2MeIntervalRieszCapacityRatios
-- name    : Prove2MeIntervalRieszCapacityRatios
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:34:09.358575+00:00
-- url     : https://prove2.me/theorems/b6d9794f-41fe-5e20-a784-3c0803779f4d
-- title:
--   Sharp interval Riesz capacity ratios with equality cases — definitions
-- statement:
--   The energy uses two independent draws from a probability measure concentrated on the compact set. Diagonal negative powers and logarithms use the extended conventions. The inner capacity is the supremum over compact subsets.
-- source:
--   Fan, Riesz capacity ratios with negative exponents, Conjecture 4.1, and Clark–Laugesen Conjecture 12, https://arxiv.org/html/2609.11186v1#S4.SS1

import Mathlib

namespace Prove2MeIntervalRieszCapacityRatios

def SupportedLaw (K : Set ℝ) (μ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧ μ Kᶜ = 0

noncomputable def powerMoment (r : ℝ) (μ : MeasureTheory.Measure ℝ) : ENNReal :=
  ∫⁻ p : ℝ × ℝ, if p.1 = p.2 ∧ r < 0 then ⊤
    else ENNReal.ofReal (|p.1 - p.2|^r) ∂(μ.prod μ)

noncomputable def logarithmicMean (μ : MeasureTheory.Measure ℝ) : ℝ :=
  let positive := ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (Real.log |p.1 - p.2|) ∂(μ.prod μ)
  let negative := ∫⁻ p : ℝ × ℝ, if p.1 = p.2 then ⊤
    else ENNReal.ofReal (-Real.log |p.1 - p.2|) ∂(μ.prod μ)
  if negative = ⊤ then 0 else Real.exp (positive.toReal - negative.toReal)

noncomputable def powerMean (r : ℝ) (μ : MeasureTheory.Measure ℝ) : ℝ :=
  if r = 0 then logarithmicMean μ
  else if powerMoment r μ = ⊤ then 0 else (powerMoment r μ).toReal^(r⁻¹)

noncomputable def capacity (r : ℝ) (K : Set ℝ) : ℝ :=
  sSup {v : ℝ | ∃ μ, SupportedLaw K μ ∧ v = powerMean r μ}

noncomputable def innerCapacity (r : ℝ) (K : Set ℝ) : ℝ :=
  sSup {v : ℝ | ∃ J : Set ℝ, IsCompact J ∧ J ⊆ K ∧ v = capacity r J}

noncomputable def unitRatio (r s : ℝ) : ℝ :=
  capacity r (Set.Icc 0 1) / capacity s (Set.Icc 0 1)

end Prove2MeIntervalRieszCapacityRatios


