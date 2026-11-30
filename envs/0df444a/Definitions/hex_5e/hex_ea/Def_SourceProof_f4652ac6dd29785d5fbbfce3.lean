-- Prove2me | Definitions.hex_5e.hex_ea.Def_SourceProof_f4652ac6dd29785d5fbbfce3
-- name    : SourceProof_f4652ac6dd29785d5fbbfce3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:46.177738+00:00
-- url     : https://prove2.me/theorems/5eea017b-6d75-4004-b393-1854e245b1f2
-- title:
--   Source proof: neg
-- statement:
--   This module preserves the source proof of neg in the Class D development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/ClassD.lean#L154-L156

import Definitions.hex_86.hex_b9.Def_BrownianMotion_StochasticIntegral_ClassD_F003
import Definitions.hex_8c.hex_f0.Def_SourceProof_9c70e681c5dbf8ad2aefcd0e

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
theorem _root_.Prove2MeSourceProof.h_f4652ac6dd29785d5fbbfce3 {𝓕 : Filtration ι mΩ} {X : ι → Ω → E} (hX : ClassD X 𝓕 P) :
    ClassD (-X) 𝓕 P :=
  ⟨hX.1.neg, (_root_.Prove2MeSourceProof.h_9c70e681c5dbf8ad2aefcd0e (hX := hX.2))⟩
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


