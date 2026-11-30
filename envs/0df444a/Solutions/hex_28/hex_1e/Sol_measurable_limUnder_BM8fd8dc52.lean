-- Prove2me | solution 1 for measurable_limUnder_BM8fd8dc52
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T18:18:12.156722+00:00
-- url     : https://prove2.me/submissions/bbf0efd2-3bed-4591-a275-64681b0107e7

import Theorems.hex_1b.hex_40.Thm_countable_denseCountable
import Theorems.hex_b1.hex_f4.Thm_dense_denseCountable
import Theorems.hex_c0.hex_4c.Thm_measurable_limUnder_of_exists_tendsto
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

theorem solution {ι X E : Type*} [MeasurableSpace X] [TopologicalSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] [Countable ι] {l : Filter ι}
    [l.IsCountablyGenerated] {f : ι → X → E} [hE : Nonempty E] (hf : ∀ i, Measurable (f i)) :
    Measurable (fun x ↦ limUnder l (f · x)) :=
  (StronglyMeasurable.limUnder fun i ↦ (hf i).stronglyMeasurable).measurable
