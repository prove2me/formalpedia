-- Prove2me | Definitions.hex_8a.hex_b9.Def_SourceProof_64d247c63b1c0d336327846d
-- name    : SourceProof_64d247c63b1c0d336327846d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:20:43.640888+00:00
-- url     : https://prove2.me/theorems/8ab9a91c-a19c-4d9d-a3ce-a497fc12b589
-- title:
--   Source proof: i Sup restrict Ioc
-- statement:
--   This module preserves the source proof of i Sup restrict Ioc in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L47-L52

import Definitions.hex_99.hex_8b.Def_SourceProof_3042a56f5acf41b4bb09af18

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
theorem _root_.Prove2MeSourceProof.h_64d247c63b1c0d336327846d (f : StieltjesFunction ι) (hab : a < b) :
    ⨆ i, (f.restrict (Ioc a b)) i = f b := by
  have := nonempty_Ioc_subtype hab
  refine le_antisymm (ciSup_le fun i => by simp [StieltjesFunction.restrict, f.mono i.2.2]) ?_
  have : f b = ((StieltjesFunction.restrict f) (Ioc a b)) (⟨b, ⟨hab, refl b⟩⟩ : Ioc a b) := by simp [StieltjesFunction.restrict]
  grw [this, le_ciSup (_root_.Prove2MeSourceProof.h_3042a56f5acf41b4bb09af18 (f := f))]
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


