-- Prove2me | Definitions.hex_8a.hex_0b.Def_SourceProof_2e867359b6378d85438bc716
-- name    : SourceProof_2e867359b6378d85438bc716
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:24.450951+00:00
-- url     : https://prove2.me/theorems/8a0befcc-7549-4d14-932d-d30143d415e8
-- title:
--   Source proof: uniform Integrable iff
-- statement:
--   This module preserves the source proof of uniform Integrable iff in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L33-L54

import Batteries.Tactic.OpenPrivate
import Definitions.hex_8f.hex_74.Def_BrownianMotion_StochasticIntegral_UniformIntegrable_F000

open private uniformIntegrable_iff_real_tail from Definitions.hex_8f.hex_74.Def_BrownianMotion_StochasticIntegral_UniformIntegrable_F000
/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Uniform integrability

-/

public section

open Filter MeasureTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

section UniformIntegrable

variable {ι κ Ω E F : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

theorem _root_.Prove2MeSourceProof.h_2e867359b6378d85438bc716 [IsFiniteMeasure μ] [NormedAddCommGroup E] {X : κ → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hp' : p ≠ ∞) :
    UniformIntegrable X p μ ↔
      (∀ i, AEStronglyMeasurable (X i) μ) ∧
        ∀ ε > 0, ∃ C : ℝ≥0, ∀ i, eLpNorm ({x | C < ‖X i x‖₊}.indicator (X i)) p μ ≤ ε := by
  rw [uniformIntegrable_iff_real_tail hp hp']
  constructor
  · rintro ⟨hm, h⟩
    refine ⟨hm, fun ε hε ↦ ?_⟩
    by_cases ht : ε = ∞
    · exact ⟨0, by simp [ht]⟩
    obtain ⟨C, hC⟩ := h ε.toReal (ENNReal.toReal_pos hε.ne' ht)
    exact ⟨C, fun i ↦ (hC i).trans_eq (ENNReal.ofReal_toReal ht)⟩
  · rintro ⟨hm, h⟩
    exact ⟨hm, fun ε hε ↦ h (ENNReal.ofReal ε) (ENNReal.ofReal_pos.mpr hε)⟩
variable {ι : Type*} [LinearOrder ι] [OrderBot ι] [Countable ι] [TopologicalSpace ι]
  [OrderTopology ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {𝓕 : Filtration ι mΩ} [SigmaFiniteFiltration μ 𝓕]

omit [Countable ι]

variable [FirstCountableTopology ι]

end UniformIntegrable

section Martingale

/-! ### Uniformly integrable martingales -/

variable {ι Ω E : Type*} [LinearOrder ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E} {τ : Ω → WithTop ι} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace ι]

end Martingale

end MeasureTheory


