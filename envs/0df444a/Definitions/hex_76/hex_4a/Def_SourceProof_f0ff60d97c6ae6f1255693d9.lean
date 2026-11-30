-- Prove2me | Definitions.hex_76.hex_4a.Def_SourceProof_f0ff60d97c6ae6f1255693d9
-- name    : SourceProof_f0ff60d97c6ae6f1255693d9
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:20.398044+00:00
-- url     : https://prove2.me/theorems/764a092b-f102-451d-b1b1-4c6d8d25b44d
-- title:
--   Source proof: prod Mk
-- statement:
--   This module preserves the source proof of prod Mk in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L246-L250

import Definitions.hex_2c.hex_93.Def_SourceProof_3f925df6adb80ca92f5e6a56
import Definitions.hex_81.hex_1c.Def_SourceProof_6f5bd25fe6a966c2fcd1ab5b
import Definitions.hex_e6.hex_f8.Def_SourceProof_70cfa3fad08802248e2671ab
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

namespace AEStronglyAdapted
theorem _root_.Prove2MeSourceProof.h_f0ff60d97c6ae6f1255693d9 {F : Type*} [TopologicalSpace F] {Y : ι → Ω → F}
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (fun t ω ↦ (X t ω, Y t ω)) 𝓕 P :=
  ⟨fun t ω ↦ (hX.mk X t ω, hY.mk Y t ω), (_root_.Prove2MeSourceProof.h_3f925df6adb80ca92f5e6a56 (hX := (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hX)))) (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hY)),
    (_root_.Prove2MeSourceProof.h_70cfa3fad08802248e2671ab (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hX))) (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hY))⟩
end AEStronglyAdapted

end AEStronglyAdapted

end MeasureTheory


