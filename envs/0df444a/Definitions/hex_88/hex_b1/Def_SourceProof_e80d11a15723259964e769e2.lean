-- Prove2me | Definitions.hex_88.hex_b1.Def_SourceProof_e80d11a15723259964e769e2
-- name    : SourceProof_e80d11a15723259964e769e2
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:57:45.507172+00:00
-- url     : https://prove2.me/theorems/88b1ff0e-7c43-4a9f-9bce-46518bb20467
-- title:
--   Source proof: measure restrict eq comap
-- statement:
--   This module preserves the source proof of measure restrict eq comap in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L125-L135

import Definitions.hex_54.hex_c1.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F002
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

namespace StieltjesFunction
theorem _root_.Prove2MeSourceProof.h_e80d11a15723259964e769e2 (f : StieltjesFunction ι) (a b : ι) :
    (f.restrict (Ioc a b)).measure = f.measure.comap Subtype.val := by
  apply ext_of_generate_finite _ _ (isPiSystem_Ioc id id)
  · rintro t ⟨i, j, hl, rfl⟩
    simp [measure_Ioc, (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply, StieltjesFunction.restrict]
  · by_cases! hab : a < b
    · simp [-mem_Ioc, (_root_.Prove2MeSourceProof.h_aa00b98129f19552c556d786 (f := f)) hab,
        (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply]
    · have : (univ : Set (Ioc a b)) = ∅ := by grind
      simp [this, measure_empty]
  · exact (Subtype.borelSpace (· ∈ Ioc a b)).measurable_eq ▸ borel_eq_generateFrom_Ioc ↑(Ioc a b)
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


