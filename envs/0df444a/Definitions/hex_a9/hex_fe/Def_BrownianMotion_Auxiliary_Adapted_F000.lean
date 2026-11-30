-- Prove2me | Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000
-- name    : BrownianMotion_Auxiliary_Adapted_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:56:31.520126+00:00
-- url     : https://prove2.me/theorems/a9fe8afb-24d0-4fd4-9d8a-45d47ab2d0a8
-- title:
--   BrownianMotion definitions: Adapted
-- statement:
--   This module preserves the definitions and supporting declarations in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L203-L206

import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.Probability.Process.Adapted


@[expose] public section

open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

namespace MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}

section AEStronglyAdapted

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

/-- A stochastic process is a.e. strongly adapted if it is undistinguishable from a
strongly adapted process. -/
def AEStronglyAdapted (X : ι → Ω → E) (𝓕 : Filtration ι mΩ) (P : Measure Ω) : Prop :=
  ∃ Y, StronglyAdapted 𝓕 Y ∧ X ≡ᵐ[P] Y
end AEStronglyAdapted

end MeasureTheory


