-- Prove2me | Definitions.hex_cf.hex_46.Def_SourceProof_4a304e40dbc047c1c40fcd7e
-- name    : SourceProof_4a304e40dbc047c1c40fcd7e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:19:22.13411+00:00
-- url     : https://prove2.me/theorems/cf46ee79-87ba-46e4-89e8-4b4fbc95a72b
-- title:
--   Source proof: sub
-- statement:
--   This module preserves the source proof of sub in the Uniform Integrable development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/UniformIntegrable.lean#L150-L153

import Definitions.hex_83.hex_96.Def_SourceProof_84a4b837605fa812d77ec0b5_BM8fd8dc52
import Definitions.hex_8c.hex_f0.Def_SourceProof_9c70e681c5dbf8ad2aefcd0e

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
theorem _root_.Prove2MeSourceProof.h_4a304e40dbc047c1c40fcd7e [NormedAddCommGroup E] {X Y : ι → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (hX : UniformIntegrable X p μ) (hY : UniformIntegrable Y p μ) :
    UniformIntegrable (X - Y) p μ := by
  simpa [sub_eq_add_neg] using (_root_.Prove2MeSourceProof.h_84a4b837605fa812d77ec0b5 (hX := hX)) hp (_root_.Prove2MeSourceProof.h_9c70e681c5dbf8ad2aefcd0e (hX := hY))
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


