-- Prove2me | Definitions.hex_a8.hex_26.Def_SourceProof_8c7a5f493961d4d1fc1b925d
-- name    : SourceProof_8c7a5f493961d4d1fc1b925d
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:34:26.937125+00:00
-- url     : https://prove2.me/theorems/a8264cbd-1671-4650-9b61-192813da07e2
-- title:
--   Source proof: i Inf restrict Ioc
-- statement:
--   This module preserves the source proof of i Inf restrict Ioc in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L56-L66

import Definitions.hex_f1.hex_1c.Def_SourceProof_26776ff9c9e23bece7fe30f9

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

variable [OrderTopology ι] [DenselyOrdered ι]

namespace StieltjesFunction
theorem _root_.Prove2MeSourceProof.h_8c7a5f493961d4d1fc1b925d (f : StieltjesFunction ι) (hab : a < b) :
    ⨅ i, (f.restrict (Ioc a b)) i = f a := by
  have := nonempty_Ioc_subtype hab
  have : Tendsto (f.restrict (Ioc a b)) atBot (𝓝 (f a)) := by
    have : Tendsto (Subtype.val : (Ioc a b) → ι) atBot (𝓝[≥] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall (by grind)⟩
      apply tendsto_atBot_isGLB (Subtype.mono_coe _)
      simp [Subtype.range_coe_subtype, -mem_Ioc, isGLB_Ioc hab]
    exact (f.right_continuous a).tendsto.comp this
  exact (tendsto_nhds_unique this (tendsto_atBot_ciInf (f.restrict (Ioc a b)).mono
    (_root_.Prove2MeSourceProof.h_26776ff9c9e23bece7fe30f9 (f := f)))).symm
end StieltjesFunction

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


