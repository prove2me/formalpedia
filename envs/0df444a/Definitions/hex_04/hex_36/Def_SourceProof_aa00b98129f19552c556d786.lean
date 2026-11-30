-- Prove2me | Definitions.hex_04.hex_36.Def_SourceProof_aa00b98129f19552c556d786
-- name    : SourceProof_aa00b98129f19552c556d786
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:36:21.618189+00:00
-- url     : https://prove2.me/theorems/0436bf31-14ca-48a8-a739-c5998cb28655
-- title:
--   Source proof: measure restrict Ioc
-- statement:
--   This module preserves the source proof of measure restrict Ioc in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L103-L115

import Definitions.hex_de.hex_66.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F001
import Definitions.hex_99.hex_8b.Def_SourceProof_3042a56f5acf41b4bb09af18
import Definitions.hex_8a.hex_b9.Def_SourceProof_64d247c63b1c0d336327846d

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

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

namespace StieltjesFunction
theorem _root_.Prove2MeSourceProof.h_aa00b98129f19552c556d786 (f : StieltjesFunction ι) (hab : a < b) :
    (f.restrict (Ioc a b)).measure univ = ENNReal.ofReal (f b - f a) := by
  have := nonempty_Ioc_subtype hab
  have hbot : Tendsto (f.restrict (Ioc a b)) atBot (𝓝 (f a)) := by
    have : Tendsto (Subtype.val : (Ioc a b) → ι) atBot (𝓝[≥] a) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall (by grind)⟩
      apply tendsto_atBot_isGLB (Subtype.mono_coe _)
      simp [Subtype.range_coe_subtype, -mem_Ioc, isGLB_Ioc hab]
    exact (f.right_continuous a).tendsto.comp this
  have htop : Tendsto (f.restrict (Ioc a b)) atTop (𝓝 (f b)) := by
    rw [← (_root_.Prove2MeSourceProof.h_64d247c63b1c0d336327846d (f := f)) hab]
    convert tendsto_atTop_ciSup (f.restrict (Ioc a b)).mono (_root_.Prove2MeSourceProof.h_3042a56f5acf41b4bb09af18 (f := f))
  simp [-mem_Ioc, ← measure_univ (f.restrict (Ioc a b)) hbot htop]
end StieltjesFunction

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


