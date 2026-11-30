-- Prove2me | Definitions.hex_2b.hex_fc.Def_SourceProof_13743e9e268034eea6f30441
-- name    : SourceProof_13743e9e268034eea6f30441
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:16.481187+00:00
-- url     : https://prove2.me/theorems/2bfc520a-7074-5690-8514-8808b63a98fa
-- title:
--   Source proof: comp aestrongly Adapted
-- statement:
--   This module preserves the source proof of comp aestrongly Adapted in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L235-L239

import Definitions.hex_6b.hex_3f.Def_SourceProof_2857b3dac142c3cdc2dc3d0e
import Definitions.hex_fb.hex_ae.Def_SourceProof_5fcc8469f667690704c75a58
import Definitions.hex_81.hex_1c.Def_SourceProof_6f5bd25fe6a966c2fcd1ab5b
import Definitions.hex_28.hex_96.Def_SourceProof_cace896c8f9ffd98da2bd786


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

namespace Continuous
theorem _root_.Prove2MeSourceProof.h_13743e9e268034eea6f30441 {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (fun t ↦ g ∘ (X t)) 𝓕 P :=
  ⟨fun t ↦ g ∘ (hX.mk X t), (_root_.Prove2MeSourceProof.h_5fcc8469f667690704c75a58 (hg := hg)) (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hX)),
    (_root_.Prove2MeSourceProof.h_2857b3dac142c3cdc2dc3d0e (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hX))) g⟩
end Continuous

end AEStronglyAdapted

end MeasureTheory


