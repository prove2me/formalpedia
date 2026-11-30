-- Prove2me | solution 1 for stronglyMeasurable_limUnder_atTop
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:07:06.814361+00:00
-- url     : https://prove2.me/submissions/0ed8d7f0-f1ee-45c8-ab7f-00872757d0d4

import Theorems.hex_6f.hex_cc.Thm_IsCadlag_comp_of_monotone_of_continuous
import Theorems.hex_bd.hex_b7.Thm_IsCadlag_finite_largeLeftJumpSet
import Theorems.hex_18.hex_a4.Thm_IsCadlag_leftJumpSet_eq_discontinuitySet
import Theorems.hex_35.hex_7c.Thm_IsCadlag_norm
import Theorems.hex_cd.hex_c6.Thm_IsCadlag_norm_sq
import Theorems.hex_6b.hex_6e.Thm_IsCadlag_not_accPt_largeLeftJumpSet_BM8fd8dc52
import Theorems.hex_f5.hex_81.Thm_IsRightContinuous_comp_of_monotone_of_continuous
import Theorems.hex_41.hex_72.Thm_MeasureTheory_StronglyAdapted_indexComap
import Theorems.hex_53.hex_1d.Thm_MeasureTheory_VectorMeasure_measurable_of_measurable_coe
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


open MeasureTheory Filter Function Set Topology ProbabilityTheory
open scoped ENNReal

variable {ι Ω E : Type*} [TopologicalSpace ι] [LinearOrder ι] {a b : ι}
variable {mΩ : MeasurableSpace Ω} {ℱ : Filtration ι mΩ}
variable {X : ι → Ω → ℝ} {Y : ι → Ω → E}

section StieltjesKernel

variable [OrderTopology ι] [DenselyOrdered ι]

variable [MeasurableSpace ι] [BorelSpace ι] [CompactIccSpace ι] [SecondCountableTopology ι]

end StieltjesKernel

namespace MeasureTheory.VectorMeasure

variable {ι : Type*} [MeasurableSpace ι]
variable [AddCommMonoid E] [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]

end MeasureTheory.VectorMeasure



variable [OrderTopology ι] [SecondCountableTopology ι]
variable [NormedAddCommGroup E] [CompleteSpace E]

theorem solution [Nonempty ι]
    (hY : ∀ i, StronglyMeasurable (Y i)) (hvar : ∀ ω, BoundedVariationOn (Y · ω) univ) :
    StronglyMeasurable fun ω => limUnder atTop (Y · ω) := by
  obtain ⟨u, hu⟩ := atTop.exists_seq_tendsto (α := ι)
  convert (StronglyMeasurable.limUnder (l := atTop) fun n => hY (u n)) using 1
  ext ω
  exact ((hvar ω).tendsto_atTop_limUnder.comp hu).limUnder_eq.symm
