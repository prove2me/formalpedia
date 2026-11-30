-- Prove2me | Definitions.hex_c4.hex_35.Def_SourceProof_6c05b3e0d19b34f7d6db4895
-- name    : SourceProof_6c05b3e0d19b34f7d6db4895
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:09:47.946637+00:00
-- url     : https://prove2.me/theorems/c435c68d-2c30-4175-abbc-83a7eed89767
-- title:
--   Source proof: uniform Integrable iff tendsto i Sup e Lp Norm indicator norm
-- statement:
--   This module preserves the source proof of uniform Integrable iff tendsto i Sup e Lp Norm indicator norm in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L56-L80

import Definitions.hex_8a.hex_0b.Def_SourceProof_2e867359b6378d85438bc716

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


theorem _root_.Prove2MeSourceProof.h_6c05b3e0d19b34f7d6db4895 [IsFiniteMeasure μ]
    [NormedAddCommGroup E] {X : κ → Ω → E} (hX : ∀ k, AEStronglyMeasurable (X k) μ) :
    UniformIntegrable X 1 μ ↔
      Tendsto (fun c : ℝ≥0 =>
        ⨆ k, eLpNorm ({ω | c < ‖X k ω‖₊}.indicator (X k)) 1 μ) atTop (𝓝 0) := by
  let tail : ℝ≥0 → ℝ≥0∞ := fun c ↦ ⨆ i : κ, eLpNorm ({ω | c < ‖X i ω‖₊}.indicator (X i)) 1 μ
  -- We first show that this tail function is antitone so that convergence at `atTop` can be checked
  -- by `ENNReal.tendsto_atTop_zero_iff_le_of_antitone htail_mono`.
  have htail_anti : Antitone tail := by
    refine fun c d hcd => iSup_mono fun k => eLpNorm_mono_enorm fun ω => ?_
    by_cases hω : d < ‖X k ω‖₊
    · simp [hω, hcd.trans_lt hω]
    · simp [hω]
  rw [_root_.Prove2MeSourceProof.h_2e867359b6378d85438bc716 le_rfl ENNReal.one_ne_top]
  refine ⟨fun ⟨_, htail⟩ => ?_, fun htail => ⟨hX, fun ε hε => ?_⟩⟩
  · refine (ENNReal.tendsto_atTop_zero_iff_le_of_antitone htail_anti).2 fun ε hε => ?_
    obtain ⟨C, hC⟩ := htail ε hε
    exact ⟨C, iSup_le hC⟩
  · rw [ENNReal.tendsto_atTop_zero_iff_le_of_antitone htail_anti] at htail
    obtain ⟨C, hC⟩ := htail ε hε
    exact ⟨C, fun i => (le_iSup
      (f := fun i ↦ eLpNorm ({ω | C < ‖X i ω‖₊}.indicator (X i)) 1 μ) i).trans hC⟩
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


