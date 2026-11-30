-- Prove2me | Definitions.hex_2c.hex_93.Def_SourceProof_3f925df6adb80ca92f5e6a56
-- name    : SourceProof_3f925df6adb80ca92f5e6a56
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:08:48.255554+00:00
-- url     : https://prove2.me/theorems/2c933ce7-f266-595e-831b-1113c1ae7a26
-- title:
--   Source proof: prod Mk
-- statement:
--   This module preserves the source proof of prod Mk in the Adapted development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/Adapted.lean#L241-L244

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

namespace StronglyAdapted
theorem _root_.Prove2MeSourceProof.h_3f925df6adb80ca92f5e6a56 {F : Type*} [TopologicalSpace F] {Y : ι → Ω → F}
    (hX : StronglyAdapted 𝓕 X) (hY : StronglyAdapted 𝓕 Y) :
    StronglyAdapted 𝓕 (fun t ω ↦ (X t ω, Y t ω)) :=
  fun t ↦ (hX t).prodMk (hY t)
end StronglyAdapted

end AEStronglyAdapted

end MeasureTheory


