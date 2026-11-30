-- Prove2me | solution 1 for limUnder_prod
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:31:01.483326+00:00
-- url     : https://prove2.me/submissions/b7221654-1484-47d6-8696-576e182046e5

import Theorems.hex_1b.hex_40.Thm_countable_denseCountable
import Theorems.hex_b1.hex_f4.Thm_dense_denseCountable
import Theorems.hex_28.hex_1e.Thm_measurable_limUnder_BM8fd8dc52
import Definitions.hex_4c.hex_6a.Def_BrownianMotion_Auxiliary_DenseCountable_F000_BM8fd8dc52
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
#

-/


open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem solution {α β X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [Nonempty X] [Nonempty Y] [T2Space X] [T2Space Y] {f : Filter α} {f' : Filter β}
    [NeBot f] [NeBot f'] {g : α → X} {g' : β → Y}
    (h₁ : ∃ x, Tendsto g f (𝓝 x)) (h₂ : ∃ x', Tendsto g' f' (𝓝 x')) :
    limUnder (f ×ˢ f') (fun x ↦ (g x.1, g' x.2)) = (limUnder f g, limUnder f' g') := by
  rw [Filter.Tendsto.limUnder_eq]
  rw [nhds_prod_eq]
  apply Filter.Tendsto.prodMk
  · exact (tendsto_nhds_limUnder h₁).comp tendsto_fst
  · exact (tendsto_nhds_limUnder h₂).comp tendsto_snd
