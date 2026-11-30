-- Prove2me | Definitions.hex_bb.hex_90.Def_SourceProof_f3d96f5643416d4d7e096d52
-- name    : SourceProof_f3d96f5643416d4d7e096d52
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:09:47.339509+00:00
-- url     : https://prove2.me/theorems/bb9042f7-b9aa-4516-865e-614452edf5f2
-- title:
--   Source proof: aestrongly Adapted
-- statement:
--   This module preserves the source proof of aestrongly Adapted in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L212-L214

import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000
import Definitions.hex_a8.hex_90.Def_SourceProof_e2a98a63ecea76237982f3db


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

namespace StronglyAdapted
theorem _root_.Prove2MeSourceProof.h_f3d96f5643416d4d7e096d52 (hX : StronglyAdapted 𝓕 X) :
    AEStronglyAdapted X 𝓕 P :=
  ⟨X, hX, _root_.Prove2MeSourceProof.h_e2a98a63ecea76237982f3db⟩
end StronglyAdapted

end AEStronglyAdapted

end MeasureTheory


