-- Prove2me | Definitions.hex_81.hex_1c.Def_SourceProof_6f5bd25fe6a966c2fcd1ab5b
-- name    : SourceProof_6f5bd25fe6a966c2fcd1ab5b
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:38:49.530965+00:00
-- url     : https://prove2.me/theorems/811c0a28-e29e-4170-b5bd-4773e7314fbf
-- title:
--   Source proof: strongly Adapted mk
-- statement:
--   This module preserves the source proof of strongly Adapted mk in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L224-L225

import Definitions.hex_ea.hex_57.Def_BrownianMotion_Auxiliary_Adapted_F001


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

namespace AEStronglyAdapted
theorem _root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX : AEStronglyAdapted X 𝓕 P) :
    StronglyAdapted 𝓕 (hX.mk X) := hX.choose_spec.1
end AEStronglyAdapted

end AEStronglyAdapted

end MeasureTheory


