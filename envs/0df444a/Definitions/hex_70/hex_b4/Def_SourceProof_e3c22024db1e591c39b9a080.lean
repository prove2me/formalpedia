-- Prove2me | Definitions.hex_70.hex_b4.Def_SourceProof_e3c22024db1e591c39b9a080
-- name    : SourceProof_e3c22024db1e591c39b9a080
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:13:27.691158+00:00
-- url     : https://prove2.me/theorems/70b4dab3-32a6-54c2-94e5-5610936f8699
-- title:
--   Source proof: uniform Integrable iff tendsto nn Real i Sup set Integral of nonneg
-- statement:
--   This module preserves the source proof of uniform Integrable iff tendsto nn Real i Sup set Integral of nonneg in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L123-L134

import Definitions.hex_7b.hex_54.Def_SourceProof_08fa8060c05d3a05df810055
import Definitions.hex_c4.hex_35.Def_SourceProof_6c05b3e0d19b34f7d6db4895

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


theorem _root_.Prove2MeSourceProof.h_e3c22024db1e591c39b9a080 [IsFiniteMeasure μ]
    {X : κ → Ω → ℝ} (hX : ∀ k, AEStronglyMeasurable (X k) μ) (hnonneg : ∀ k, 0 ≤ᵐ[μ] X k)
    (hXint : ∀ k, Integrable (X k) μ) :
    UniformIntegrable X 1 μ ↔
      Tendsto (fun c : ℝ≥0 =>
        ⨆ k, ENNReal.ofReal (∫ ω in {ω | c < X k ω}, X k ω ∂μ)) atTop (𝓝 0) := by
  rw [_root_.Prove2MeSourceProof.h_6c05b3e0d19b34f7d6db4895 hX]
  apply tendsto_congr'
  filter_upwards with c using iSup_congr
    fun i => _root_.Prove2MeSourceProof.h_08fa8060c05d3a05df810055 (hXint i) (hnonneg i) c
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


