-- Prove2me | solution 1 for MeasurableSet.progMeasurableSet_preimage
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:02.631063+00:00
-- url     : https://prove2.me/submissions/2bc9cc30-ec05-4eef-80b6-24990205c8ac

import Definitions.hex_db.hex_2b.Def_BrownianMotion_Choquet_Debut_F002


/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

section Debut

end Debut
theorem solution [MeasurableSpace ι] [Preorder ι]
    {β : Type*} [TopologicalSpace β] [TopologicalSpace.PseudoMetrizableSpace β]
    [MeasurableSpace β] [BorelSpace β]
    {𝓕 : Filtration ι mΩ}
    {X : ι → Ω → β} (hX : IsStronglyProgressive 𝓕 X) {s : Set β} (hs : MeasurableSet s) :
    ProgMeasurableSet (X.uncurry ⁻¹' s) 𝓕 :=
  fun t ↦ StronglyMeasurable.indicator (by fun_prop) (hs.preimage (hX t).measurable)
