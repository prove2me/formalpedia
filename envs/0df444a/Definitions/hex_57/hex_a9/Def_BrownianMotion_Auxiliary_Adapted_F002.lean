-- Prove2me | Definitions.hex_57.hex_a9.Def_BrownianMotion_Auxiliary_Adapted_F002
-- name    : BrownianMotion_Auxiliary_Adapted_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:20.43305+00:00
-- url     : https://prove2.me/theorems/57a9b8d2-43af-5f89-a14d-bf46e24f9e62
-- title:
--   BrownianMotion definitions: Adapted
-- statement:
--   This module preserves the definitions and supporting declarations in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L252-L281

import Definitions.hex_ea.hex_57.Def_BrownianMotion_Auxiliary_Adapted_F001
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

@[to_additive]
lemma StronglyAdapted.const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] {c : R}
    (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (c • X) :=
  fun t ↦ (hX t).const_smul c
@[to_additive]
lemma AEStronglyAdapted.const_smul {R : Type*} [SMul R E] [ContinuousConstSMul R E] {c : R}
    (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted (c • X) 𝓕 P :=
  ⟨c • hX.mk X, (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hX)).const_smul, (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hX)).const_smul⟩
@[to_additive]
lemma AEStronglyAdapted.mul [Mul E] [ContinuousMul E]
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (X * Y) 𝓕 P :=
  ⟨(hX.mk X) * (hY.mk Y), (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hX)).mul (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hY)),
    (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hX)).mul (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hY))⟩
@[to_additive]
lemma AEStronglyAdapted.inv [Group E] [ContinuousInv E] (hX : AEStronglyAdapted X 𝓕 P) :
    AEStronglyAdapted X⁻¹ 𝓕 P :=
  ⟨(hX.mk X)⁻¹, (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hX)).inv, (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hX)).inv⟩
@[to_additive sub]
lemma AEStronglyAdapted.div' [Div E] [ContinuousDiv E]
    (hX : AEStronglyAdapted X 𝓕 P) (hY : AEStronglyAdapted Y 𝓕 P) :
    AEStronglyAdapted (X / Y) 𝓕 P :=
  ⟨(hX.mk X) / (hY.mk Y), (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hX)).div' (_root_.Prove2MeSourceProof.h_6f5bd25fe6a966c2fcd1ab5b (hX := hY)),
    (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hX)).div (_root_.Prove2MeSourceProof.h_cace896c8f9ffd98da2bd786 (hX := hY))⟩
end AEStronglyAdapted

end MeasureTheory


