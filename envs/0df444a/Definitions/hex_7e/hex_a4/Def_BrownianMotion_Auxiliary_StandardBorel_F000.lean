-- Prove2me | Definitions.hex_7e.hex_a4.Def_BrownianMotion_Auxiliary_StandardBorel_F000
-- name    : BrownianMotion_Auxiliary_StandardBorel_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:19.03633+00:00
-- url     : https://prove2.me/theorems/7ea4e59d-35ed-5f14-bccc-24e14954fd23
-- title:
--   BrownianMotion supporting definitions in StandardBorel
-- statement:
--   BrownianMotion supporting definitions in StandardBorel. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/StandardBorel.lean#L12-L48

import Mathlib.MeasureTheory.Constructions.Polish.Basic


@[expose] public section

open Topology

variable {α β ι : Type*} {γ : ι → Type*} [Countable ι] [MeasurableSpace α] [MeasurableSpace β]
  [∀ n, MeasurableSpace (γ n)]

instance BorelSpace.sum [TopologicalSpace α] [TopologicalSpace β] [BorelSpace α] [BorelSpace β] :
    BorelSpace (α ⊕ β) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · borelize (α ⊕ β)
    intro s hs
    obtain ⟨hl, hr⟩ := measurableSet_sum_iff.mp hs
    rw [← Set.image_preimage_inl_union_image_preimage_inr s]
    refine MeasurableSet.union ?_ ?_
    · exact IsOpenEmbedding.inl.measurableEmbedding.measurableSet_image' hl
    · exact IsOpenEmbedding.inr.measurableEmbedding.measurableSet_image' hr
  · refine MeasurableSpace.generateFrom_le fun t ht ↦ measurableSet_sum_iff.mpr ?_
    exact (isOpen_sum_iff.mp ht).imp IsOpen.measurableSet IsOpen.measurableSet
instance BorelSpace.sigma [∀ n, TopologicalSpace (γ n)] [∀ n, BorelSpace (γ n)] :
    BorelSpace ((n : ι) × γ n) := by
  refine ⟨le_antisymm ?_ ?_⟩
  · borelize ((n : ι) × γ n)
    intro s hs
    rw [← Set.iUnion_image_preimage_sigma_mk_eq_self s]
    refine MeasurableSet.iUnion fun n ↦ MeasurableEmbedding.measurableSet_image' ?_ ?_
    · exact IsOpenEmbedding.sigmaMk.measurableEmbedding
    · exact MeasurableSpace.measurableSet_iInf.mp hs n
  · refine MeasurableSpace.generateFrom_le fun t ht ↦ ?_
    exact MeasurableSpace.measurableSet_iInf.mpr fun n ↦ (isOpen_sigma_iff.mp ht n).measurableSet
/-- A sum of two standard Borel spaces is standard Borel. -/
instance StandardBorelSpace.sum [StandardBorelSpace α] [StandardBorelSpace β] :
    StandardBorelSpace (α ⊕ β) :=
  letI := upgradeStandardBorel α
  letI := upgradeStandardBorel β
  inferInstance
/-- A sum of countably many standard Borel spaces is standard Borel. -/
instance StandardBorelSpace.sigma_countable [∀ n, StandardBorelSpace (γ n)] :
    StandardBorelSpace ((n : ι) × γ n) :=
  letI := fun n => upgradeStandardBorel (γ n)
  inferInstance


