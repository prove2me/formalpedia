-- Prove2me | solution 1 for MeasureTheory.IsStoppingTime.measurableSet_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:23:12.464259+00:00
-- url     : https://prove2.me/submissions/8a765bec-b106-44d8-80ba-f88d25e622fa

import Definitions.hex_81.hex_5e.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F000
import Definitions.hex_5b.hex_7a.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F001
import Definitions.hex_b3.hex_73.Def_BrownianMotion_StochasticIntegral_StochasticInterval_F002


/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}

variable {mΩ} {P : Measure Ω}
theorem solution (hτ : IsStoppingTime 𝓕 τ) [TopologicalSpace ι]
    [OrderTopology ι] [TopologicalSpace.SeparableSpace ι] :
    MeasurableSet[hτ.measurableSpace] {ω | τ ω < ⊤} := by
  obtain ⟨u, hu⟩ := (atTop : Filter ι).exists_seq_tendsto
  have : {ω | τ ω < ⊤} = ⋃ n, {ω | τ ω ≤ u n} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    refine ⟨fun h ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · contrapose! h
      rw [top_le_iff, WithTop.eq_top_iff_forall_gt]
      intro t
      obtain ⟨n, hn⟩ := (hu.eventually (eventually_ge_atTop t)).exists
      grw [WithTop.coe_le_coe.2 hn, h]
    · exact hi.trans_lt (by simp)
  rw [this]
  exact .iUnion fun n ↦ hτ.measurableSet_le' (u n)
