-- Prove2me | Definitions.hex_54.hex_c1.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F002
-- name    : BrownianMotion_StochasticIntegral_MonotoneProcess_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:52:58.725493+00:00
-- url     : https://prove2.me/theorems/54c192e6-52a4-539d-b93f-8c8328644538
-- title:
--   BrownianMotion definitions: Monotone Process
-- statement:
--   This module preserves the definitions and supporting declarations in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L117-L123

import Definitions.hex_1f.hex_03.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F000
import Definitions.hex_de.hex_66.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F001
import Definitions.hex_04.hex_36.Def_SourceProof_aa00b98129f19552c556d786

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

instance StieltjesFunction.isFiniteMeasure_restrict_Ioc {f : StieltjesFunction ι} :
    IsFiniteMeasure (f.restrict (Ioc a b)).measure where
  measure_univ_lt_top := by
    by_cases! hab : a < b
    · simp [(_root_.Prove2MeSourceProof.h_aa00b98129f19552c556d786 (f := f)) hab]
    · have : (univ : Set (Ioc a b)) = ∅ := by grind
      simp [this, measure_empty]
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


