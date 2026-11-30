-- Prove2me | Definitions.hex_50.hex_8c.Def_SourceProof_eb76ddfde38e92e85f2a21b1
-- name    : SourceProof_eb76ddfde38e92e85f2a21b1
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:38:51.976106+00:00
-- url     : https://prove2.me/theorems/508c04e5-358c-49dc-95d7-e72832c962d3
-- title:
--   Source proof: const
-- statement:
--   This module preserves the source proof of const in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L216-L217

import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000
import Definitions.hex_bb.hex_90.Def_SourceProof_f3d96f5643416d4d7e096d52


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
theorem _root_.Prove2MeSourceProof.h_eb76ddfde38e92e85f2a21b1 {c : E} : AEStronglyAdapted (fun _ _ ↦ c) 𝓕 P :=
  (_root_.Prove2MeSourceProof.h_f3d96f5643416d4d7e096d52 (hX := (stronglyAdapted_const 𝓕 c)))
end AEStronglyAdapted

end AEStronglyAdapted

end MeasureTheory


