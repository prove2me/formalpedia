-- Prove2me | solution 1 for MeasureTheory.debut_le_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:39.733153+00:00
-- url     : https://prove2.me/submissions/0511271f-a6e1-424a-848b-73014ba181f0

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001


/-
Copyright (c) 2025 Lorenzo Luccioli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lorenzo Luccioli, Rémy Degenne
-/

open Filter
open scoped ENNReal NNReal Topology

open MeasureTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}

variable [ConditionallyCompleteLinearOrder ι] {E : Set (ι × Ω)} {n t : ι} {ω : Ω}
theorem solution (ht : n ≤ t) (h_mem : (t, ω) ∈ E) :
    debut E n ω ≤ t := hittingAfter_le_of_mem ht h_mem
