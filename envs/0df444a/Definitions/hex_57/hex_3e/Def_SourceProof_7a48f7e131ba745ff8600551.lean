-- Prove2me | Definitions.hex_57.hex_3e.Def_SourceProof_7a48f7e131ba745ff8600551
-- name    : SourceProof_7a48f7e131ba745ff8600551
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:30.641049+00:00
-- url     : https://prove2.me/theorems/573e87ed-4f08-48dd-9b5b-ea60d65131b6
-- title:
--   Source proof: measurable measure
-- statement:
--   This module preserves the source proof of measurable measure in the Monotone Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/MonotoneProcess.lean#L137-L180

import Batteries.Tactic.OpenPrivate
import Definitions.hex_54.hex_c1.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F002
import Definitions.hex_8a.hex_b9.Def_SourceProof_64d247c63b1c0d336327846d
import Definitions.hex_a8.hex_26.Def_SourceProof_8c7a5f493961d4d1fc1b925d
import Definitions.hex_88.hex_b1.Def_SourceProof_e80d11a15723259964e769e2

open private measurable_measure_of_isFiniteMeasure from Definitions.hex_de.hex_66.Def_BrownianMotion_StochasticIntegral_MonotoneProcess_F001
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
theorem _root_.Prove2MeSourceProof.h_7a48f7e131ba745ff8600551 {f : Ω → StieltjesFunction ι}
    (hf : ∀ i, Measurable (f · i)) :
    Measurable fun ω => (f ω).measure := by
  by_cases! Nonempty ι
  · refine Measure.measurable_measure.2 fun s hs => ?_
    obtain ⟨u, hu⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
    obtain ⟨v, hv⟩ := exists_seq_antitone_tendsto_atTop_atBot ι
    have hc : univ = botSet ∪ ⋃ n, Ioc (v n) (u n) := by
      ext x
      by_cases! hx : IsBot x
      <;> simp_all only [IsBot, mem_univ, botSet, mem_union, mem_ofPred_eq,
        implies_true, mem_iUnion, mem_Ioc, and_true, true_or, tendsto_atTop_atTop,
        tendsto_atTop_atBot, not_forall, not_le, true_iff]
      apply Or.inr
      obtain ⟨i, hi⟩ := hu.2 x
      obtain ⟨z, hz⟩ := hx
      obtain ⟨j, hj⟩ := hv.2 z
      refine ⟨max i j, ?_, ?_⟩
      · exact (hj (max i j) (le_max_right i j)).trans_lt hz
      · exact hi (max i j) (le_max_left i j)
    have hm : Monotone fun n => s ∩ Ioc (v n) (u n) := by
      intro i j hij x hx
      simp_all only [Monotone, Antitone, mem_inter_iff, true_and]
      exact ⟨(hv.1 hij).trans_lt hx.2.1, hx.2.2.trans (hu.1 hij)⟩
    have heq (n : ℕ) (ω : Ω) : (f ω).measure (s ∩ Ioc (v n) (u n)) =
      ((f ω).restrict (Ioc (v n) (u n))).measure (Subtype.val ⁻¹' s) := by
      simp [_root_.Prove2MeSourceProof.h_e80d11a15723259964e769e2, inter_comm,
        (MeasurableEmbedding.subtype_coe measurableSet_Ioc).comap_apply]
    rw [← inter_univ s, hc, inter_union_distrib_left, inter_iUnion]
    have hd : Disjoint (s ∩ botSet) (⋃ n, s ∩ Ioc (v n) (u n)) := by
      refine disjoint_left.2 fun a ⟨_, ha⟩ ⟨_, ⟨⟨i, rfl⟩, ⟨_, hm⟩⟩⟩ => ?_
      grind [hm.1, ha (v i)]
    have hz (ω : Ω) : (f ω).measure (s ∩ botSet) = 0 :=
      measure_mono_null inter_subset_right (measure_botSet (f ω))
    simp only [measure_union' hd (hs.inter measurableSet_botSet), hz, hm.measure_iUnion, heq,
      zero_add]
    refine Measurable.iSup fun n => (Measure.measurable_measure.1 ?_) _ (by measurability)
    refine measurable_measure_of_isFiniteMeasure ?_ ?_ fun i => (by measurability)
    <;> by_cases! hvu : v n < u n
    · simp [fun ω => (_root_.Prove2MeSourceProof.h_8c7a5f493961d4d1fc1b925d (f := (f ω))) hvu, hf (v n)]
    · simp_all
    · simp [fun ω => (_root_.Prove2MeSourceProof.h_64d247c63b1c0d336327846d (f := (f ω))) hvu, hf (u n)]
    · simp_all
  · simp [Measure.eq_zero_of_isEmpty]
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


