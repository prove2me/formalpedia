-- Prove2me | Definitions.hex_99.hex_8b.Def_SourceProof_3042a56f5acf41b4bb09af18
-- name    : SourceProof_3042a56f5acf41b4bb09af18
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:01:08.181227+00:00
-- url     : https://prove2.me/theorems/998b2ef3-c155-4b8d-b783-d4968f257f05
-- title:
--   Source proof: bdd Above restrict Ioc
-- statement:
--   This module preserves the source proof of bdd Above restrict Ioc in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L39-L41

import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000

/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/

/-! # The Keneral Associated with a Process

-/

@[expose] public section

open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

section StieltjesKernel

namespace StieltjesFunction
theorem _root_.Prove2MeSourceProof.h_3042a56f5acf41b4bb09af18 (f : StieltjesFunction ι) :
    BddAbove (range (f.restrict (Ioc a b))) :=
  ⟨f b, fun y ⟨c, hc⟩ => hc ▸ by simp [StieltjesFunction.restrict, f.mono c.2.2]⟩
end StieltjesFunction

variable [OrderTopology ι] [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

end StieltjesKernel

namespace MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

end MeasureTheory.VectorMeasure

section StronglyMeasurableLim

variable [OrderTopology ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E]

variable [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι]

end StronglyMeasurableLim

namespace BoundedVariationOn

variable [OrderTopology ι] [DenselyOrdered ι] [MeasurableSpace ι] [BorelSpace ι]
   [CompactIccSpace ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

end BoundedVariationOn


