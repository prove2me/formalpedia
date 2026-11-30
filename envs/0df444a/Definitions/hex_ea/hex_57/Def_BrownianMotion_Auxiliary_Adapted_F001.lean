-- Prove2me | Definitions.hex_ea.hex_57.Def_BrownianMotion_Auxiliary_Adapted_F001
-- name    : BrownianMotion_Auxiliary_Adapted_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:09:41.079121+00:00
-- url     : https://prove2.me/theorems/ea570fdd-0bcf-4b8a-ad1e-f54e00fdc7a8
-- title:
--   BrownianMotion definitions: Adapted
-- statement:
--   This module preserves the definitions and supporting declarations in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L219-L222

import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000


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

/-- Given a `hX : AEStronglyAdapted` process `X`, `hX.mk X` is a strongly adapted process
that is indistinguishable from `X`. -/
noncomputable def AEStronglyAdapted.mk (X : ι → Ω → E) (hX : AEStronglyAdapted X 𝓕 P) :
    ι → Ω → E := hX.choose
end AEStronglyAdapted

end MeasureTheory


