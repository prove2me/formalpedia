-- Prove2me | Definitions.hex_de.hex_66.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F001
-- name    : BrownianMotion_StochasticIntegral_MonotoneProcess_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:45:47.86696+00:00
-- url     : https://prove2.me/theorems/de6634b2-d357-5902-bb1e-77a056306982
-- title:
--   BrownianMotion definitions: Monotone Process
-- statement:
--   This module preserves the definitions and supporting declarations in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L70-L101

import Definitions.hex_8d.hex_6a.Def_BrownianMotion_Auxiliary_Filtration_F000_BM8fd8dc52
import Definitions.hex_d8.hex_4c.Def_BrownianMotion_StochasticIntegral_Cadlag_F000_BM8fd8dc52
import Definitions.hex_c4.hex_cf.Def_BrownianMotion_StochasticIntegral_Cadlag_F001_BM8fd8dc52
import Definitions.hex_32.hex_7c.Def_BrownianMotion_StochasticIntegral_Cadlag_F002
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.VectorMeasure.BoundedVariation
import Mathlib.MeasureTheory.VectorMeasure.Variation.Defs
import Mathlib.Probability.Kernel.Defs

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

private lemma StieltjesFunction.measurable_measure_of_isFiniteMeasure {f : Ω → StieltjesFunction ι}
    [∀ ω, IsFiniteMeasure (f ω).measure] (hmbot : Measurable (fun ω => ⨅ i, f ω i))
    (hmtop : Measurable (fun ω => ⨆ i, f ω i)) (hf : ∀ i, Measurable (f · i)) :
    Measurable fun ω => (f ω).measure := by
  by_cases! Nonempty ι
  · apply Measurable.measure_of_isPiSystem ?_ (isPiSystem_Ioc id id)
    · rintro t ⟨i, j, hl, rfl⟩
      simp only [id_eq, StieltjesFunction.measure_Ioc]
      fun_prop
    · have hbot (ω : Ω) : Tendsto (f ω) atBot (𝓝 (⨅ i, (f ω) i)) := by
        apply tendsto_atBot_ciInf (f ω).mono
        by_contra h
        have := measure_univ_of_tendsto_atBot_atBot (f ω) <|
          tendsto_atBot_atBot_of_monotone' (f ω).mono h
        aesop
      have htop (ω : Ω) : Tendsto (f ω) atTop (𝓝 (⨆ i, (f ω) i)) := by
        apply tendsto_atTop_ciSup (f ω).mono
        by_contra h
        have := measure_univ_of_tendsto_atTop_atTop (f ω) <|
          tendsto_atTop_atTop_of_monotone' (f ω).mono h
        aesop
      simp_all [fun ω => measure_univ (f ω) (hbot ω) (htop ω)]
      measurability
    · borelize ι
      exact borel_eq_generateFrom_Ioc ι
  · simp [Measure.eq_zero_of_isEmpty]
instance {X : Type*} [TopologicalSpace X] [Preorder X] [CompactIccSpace X] {a b : X} :
    CompactIccSpace (Ioc a b) where
  isCompact_Icc := by
    intro c d
    exact IsEmbedding.subtypeVal.isCompact_iff.2 (by simp [isCompact_Icc])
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


