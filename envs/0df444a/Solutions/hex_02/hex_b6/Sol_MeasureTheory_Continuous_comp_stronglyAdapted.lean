-- Prove2me | solution 1 for MeasureTheory.Continuous.comp_stronglyAdapted
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:51:30.262111+00:00
-- url     : https://prove2.me/submissions/88b669ea-6bb8-462f-9cc9-1f08917805a9

import Definitions.hex_fb.hex_ae.Def_SourceProof_5fcc8469f667690704c75a58
import Definitions.hex_bc.hex_c3.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F001
import Definitions.hex_41.hex_c2.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_Indistinguishable_F002
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Function.Piecewise
import Mathlib.Probability.Process.Adapted



open Filter Set TopologicalSpace Function MeasureTheory
open scoped NNReal ENNReal Topology

open MeasureTheory

variable {ι Ω β : Type*} {mΩ : MeasurableSpace Ω} [TopologicalSpace β]

variable [TopologicalSpace ι] [LinearOrder ι] [OrderTopology ι] [SecondCountableTopology ι]
  [MeasurableSpace ι] [OpensMeasurableSpace ι] [PseudoMetrizableSpace β] {X : ι → Ω → β}
  {τ : Ω → WithTop ι} {n : ι}



variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} [Preorder ι] {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {P : Measure Ω} [TopologicalSpace E]

theorem solution {F : Type*} [TopologicalSpace F] {g : E → F}
    (hg : Continuous g) (hX : StronglyAdapted 𝓕 X) :
    StronglyAdapted 𝓕 (fun t ↦ g ∘ (X t)) := by
  first
  | exact Prove2MeSourceProof.h_5fcc8469f667690704c75a58
  | apply Prove2MeSourceProof.h_5fcc8469f667690704c75a58 <;> assumption
