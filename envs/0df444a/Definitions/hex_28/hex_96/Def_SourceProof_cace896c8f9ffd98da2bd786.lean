-- Prove2me | Definitions.hex_28.hex_96.Def_SourceProof_cace896c8f9ffd98da2bd786
-- name    : SourceProof_cace896c8f9ffd98da2bd786
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:53:20.361095+00:00
-- url     : https://prove2.me/theorems/2896624a-7207-4142-bf9b-30ebe0be4b57
-- title:
--   Source proof: indist mk
-- statement:
--   This module preserves the source proof of indist mk in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L227-L228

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
theorem _root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX : AEStronglyAdapted X 𝓕 P) :
    X ≡ᵐ[P] hX.mk X := hX.choose_spec.2
end AEStronglyAdapted

end AEStronglyAdapted

end MeasureTheory


