-- Prove2me | Definitions.hex_f5.hex_e5.Def_SourceProof_820eab4147559caeff5dc8f0
-- name    : SourceProof_820eab4147559caeff5dc8f0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:09:11.393183+00:00
-- url     : https://prove2.me/theorems/f5e5a310-7e31-41a8-8a89-586766a31f5b
-- title:
--   Source proof: comp
-- statement:
--   This module preserves the source proof of comp in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L271-L275

import Definitions.hex_44.hex_73.Def_SourceProof_abd022f500a666ea68752fbc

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

namespace UniformIntegrable
theorem _root_.Prove2MeSourceProof.h_820eab4147559caeff5dc8f0 {κ : Type*} [NormedAddCommGroup E]
    {X : ι → Ω → E} {p : ℝ≥0∞} (hX : UniformIntegrable X p μ) (f : κ → ι) :
    UniformIntegrable (X ∘ f) p μ := by
  obtain ⟨hX1, hX2, ⟨C, hC⟩⟩ := hX
  exact ⟨fun _ ↦ hX1 _, (_root_.Prove2MeSourceProof.h_abd022f500a666ea68752fbc (hX := hX2)) f, ⟨C, fun i ↦ hC (f i)⟩⟩
end UniformIntegrable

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


