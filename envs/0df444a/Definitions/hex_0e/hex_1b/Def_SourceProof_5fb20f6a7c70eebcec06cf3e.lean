-- Prove2me | Definitions.hex_0e.hex_1b.Def_SourceProof_5fb20f6a7c70eebcec06cf3e
-- name    : SourceProof_5fb20f6a7c70eebcec06cf3e
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T00:14:34.658161+00:00
-- url     : https://prove2.me/theorems/0e1b9af2-8aed-4c71-a980-0b221fad1531
-- title:
--   Closure of an intersection with a dense set
-- statement:
--   Closure of an intersection with a dense set. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Gaussian/StochasticProcesses.lean#L30-L37

import Mathlib.MeasureTheory.Measure.MeasureSpaceDef


@[expose] public section

open MeasureTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X Y : T → Ω → E}

open scoped Topology in
theorem _root_.Prove2MeSourceProof.h_5fb20f6a7c70eebcec06cf3e {α : Type*} [TopologicalSpace α] {T' U : Set α}
    (hT'_dense : Dense T') (hU : IsOpen U) :
    U ⊆ closure (T' ∩ U) := by
  refine fun x hxU ↦ mem_closure_iff_nhds.mpr fun t ht ↦ ?_
  have htU : t ∩ U ∈ 𝓝 x := by simp [ht, hU.mem_nhds hxU]
  suffices (T' ∩ (t ∩ U)).Nonempty by grind
  exact hT'_dense.inter_nhds_nonempty htU


