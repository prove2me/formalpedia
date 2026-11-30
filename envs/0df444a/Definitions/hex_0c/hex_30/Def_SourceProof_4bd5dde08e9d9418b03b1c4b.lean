-- Prove2me | Definitions.hex_0c.hex_30.Def_SourceProof_4bd5dde08e9d9418b03b1c4b
-- name    : SourceProof_4bd5dde08e9d9418b03b1c4b
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:23.877648+00:00
-- url     : https://prove2.me/theorems/0c30d6fa-4e73-5a88-9c40-6cb3957d1e52
-- title:
--   Source proof: add
-- statement:
--   This module preserves the source proof of add in the Class D development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L149-L152

import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003
import Definitions.hex_83.hex_96.Def_SourceProof_84a4b837605fa812d77ec0b5_BM8fd8dc52

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Locally integrable, class D, class DL

-/

@[expose] public section

open MeasureTheory Filter Function TopologicalSpace
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [BorelSpace ι] [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E} {τ : Ω → WithTop ι} {𝓕 : Filtration ι mΩ}

end MeasureTheory

namespace ProbabilityTheory

variable {ι Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {X : ι → Ω → E}

section Defs

variable [Preorder ι] [Nonempty ι] [MeasurableSpace ι]

namespace ClassD
theorem _root_.Prove2MeSourceProof.h_4bd5dde08e9d9418b03b1c4b {𝓕 : Filtration ι mΩ} {X Y : ι → Ω → E}
    (hX : ClassD X 𝓕 P) (hY : ClassD Y 𝓕 P) :
    ClassD (X + Y) 𝓕 P :=
  ⟨hX.1.add hY.1, (_root_.Prove2MeSourceProof.h_84a4b837605fa812d77ec0b5 (hX := hX.2)) le_rfl hY.2⟩
end ClassD

end Defs

section LinearOrder

variable [LinearOrder ι] {𝓕 : Filtration ι mΩ}

section RightContinuous

variable [OrderBot ι] [MeasurableSpace ι]

variable [TopologicalSpace ι] [SecondCountableTopology ι] [OrderTopology ι]

variable [NormedSpace ℝ E] [CompleteSpace E]

section Order

variable [PseudoMetrizableSpace ι] [BorelSpace ι] [Lattice E]
  [HasSolidNorm E] [IsOrderedAddMonoid E] [IsOrderedModule ℝ E] [IsFiniteMeasure P]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

end Order

end RightContinuous

section ClassDClassDL

variable [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  {τ : Ω → WithTop ι}

end ClassDClassDL

variable {ι β : Type*}

end LinearOrder

section ConditionallyCompleteLinearOrderBot

variable [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [MeasurableSpace ι] [PolishSpace ι] [NoMaxOrder ι] [BorelSpace ι]
  [IsFiniteMeasure P] {𝓕 : Filtration ι mΩ}

end ConditionallyCompleteLinearOrderBot

end ProbabilityTheory


