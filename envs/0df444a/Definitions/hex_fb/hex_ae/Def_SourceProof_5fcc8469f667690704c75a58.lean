-- Prove2me | Definitions.hex_fb.hex_ae.Def_SourceProof_5fcc8469f667690704c75a58
-- name    : SourceProof_5fcc8469f667690704c75a58
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:09:41.773658+00:00
-- url     : https://prove2.me/theorems/fbaec6b8-c21d-5734-8a87-06051f08ff3b
-- title:
--   Source proof: comp strongly Adapted
-- statement:
--   This module preserves the source proof of comp strongly Adapted in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L230-L233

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

namespace Continuous
theorem _root_.Prove2MeSourceProof.h_5fcc8469f667690704c75a58 {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (fun t ↦ g ∘ (X t)) :=
  fun t ↦ hg.comp_stronglyMeasurable (hX t)
end Continuous

end AEStronglyAdapted

end MeasureTheory


