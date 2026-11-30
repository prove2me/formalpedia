-- Prove2me | solution 1 for Measurable.of_edist_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T13:49:49.230872+00:00
-- url     : https://prove2.me/submissions/6d3ae4f2-69e0-474a-a89f-9e4636fb7583

import Definitions.hex_a4.hex_d7.Def_SourceProof_f84bcff81c971d2453944477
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

theorem solution {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {X Y : Ω → E} (hX : Measurable X)
    (h_eq_zero : ∀ ω, edist (Y ω) (X ω) = 0) :
    Measurable Y := by
  first
  | exact Prove2MeSourceProof.h_f84bcff81c971d2453944477
  | apply Prove2MeSourceProof.h_f84bcff81c971d2453944477 <;> assumption
