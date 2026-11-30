-- Prove2me | Definitions.hex_35.hex_8d.Def_SourceProof_98073f2be88767ff1b08b2b0
-- name    : SourceProof_98073f2be88767ff1b08b2b0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:32:20.120389+00:00
-- url     : https://prove2.me/theorems/358d2769-8dc2-505f-b1ef-356a045bb9ff
-- title:
--   Source proof: bi Inf
-- statement:
--   This module preserves the source proof of bi Inf in the Is Stopping Time development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/IsStoppingTime.lean#L45-L68

import Definitions.hex_39.hex_47.Def_SourceProof_e70760bb16da1487d7b5170e
import Mathlib.Probability.Process.Stopping


@[expose] public section

namespace MeasureTheory

namespace IsStoppingTime
open Filter Topology in

theorem _root_.Prove2MeSourceProof.h_98073f2be88767ff1b08b2b0 {ι Ω κ : Type*} {m : MeasurableSpace Ω}
    [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
    [FirstCountableTopology ι] {f : Filtration ι m} {τ : κ → Ω → WithTop ι} {s : Set κ}
    (hs : s.Countable) [f.IsRightContinuous] (hτ : ∀ n ∈ s, IsStoppingTime f (τ n)) :
    IsStoppingTime f (fun ω ↦ ⨅ n ∈ s, τ n ω) := by
  have h_lt (i : ι) : MeasurableSet[f i] {ω | ⨅ n ∈ s, τ n ω < i} := by
    refine MeasurableSet.of_compl ?_
    rw [(_ : {ω | ⨅ n ∈ s, τ n ω < i}ᶜ = ⋂ n ∈ s, {ω | i ≤ τ n ω})]
    · exact MeasurableSet.biInter hs <| fun n hn ↦ (hτ n hn).measurableSet_ge i
    · ext ω
      simp
  refine isStoppingTime_of_measurableSet_lt_of_isRightContinuous' h_lt fun i hi ↦ ?_
  have h_eq : {ω | ⨅ n ∈ s, τ n ω = i}
      = {ω | ⨅ n ∈ s, τ n ω < i}ᶜ ∩ ⋃ n ∈ s, {ω | τ n ω ≤ i} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, not_lt, Set.mem_iUnion,
      exists_prop, ← _root_.Prove2MeSourceProof.h_e70760bb16da1487d7b5170e hi]
    exact ⟨fun h ↦ ⟨h.ge, h.le⟩, fun h ↦ le_antisymm h.2 h.1⟩
  rw [h_eq]
  exact (h_lt i).compl.inter (MeasurableSet.biUnion hs fun n hn ↦ hτ n hn i)
end IsStoppingTime

end MeasureTheory


