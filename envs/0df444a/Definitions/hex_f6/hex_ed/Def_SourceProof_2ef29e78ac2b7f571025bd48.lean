-- Prove2me | Definitions.hex_f6.hex_ed.Def_SourceProof_2ef29e78ac2b7f571025bd48
-- name    : SourceProof_2ef29e78ac2b7f571025bd48
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:33:27.345893+00:00
-- url     : https://prove2.me/theorems/f6ed720f-d0ed-40d2-a47e-49583dc9a4bb
-- title:
--   Source proof: congr
-- statement:
--   This module preserves the source proof of congr in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L208-L210

import Definitions.hex_a9.hex_fe.Def_BrownianMotion_Auxiliary_Adapted_F000
import Definitions.hex_a8.hex_8b.Def_SourceProof_13d74fe230d87debed607218_BM8fd8dc52
import Definitions.hex_5c.hex_db.Def_SourceProof_73c70764ff89ea6093f75bd8_BM8fd8dc52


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
theorem _root_.Prove2MeSourceProof.h_2ef29e78ac2b7f571025bd48 (hX : AEStronglyAdapted X 𝓕 P) (h : X ≡ᵐ[P] Y) :
    AEStronglyAdapted Y 𝓕 P :=
  ⟨hX.choose, hX.choose_spec.1, (_root_.Prove2MeSourceProof.h_73c70764ff89ea6093f75bd8 (_root_.Prove2MeSourceProof.h_13d74fe230d87debed607218 h)) hX.choose_spec.2⟩
end AEStronglyAdapted

end AEStronglyAdapted

end MeasureTheory


