-- Prove2me | solution 1 for bddSupp_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:40:56.887653+00:00
-- url     : https://prove2.me/submissions/f4807f35-c92e-40c7-9ea9-0db12660044f

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped InnerProductSpace
theorem _root_.solution {g : ℂ → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    ∃ M ρ, BddSupp g M ρ := by
  obtain ⟨M, hM⟩ := hg.bounded_above_of_compact_support hc
  obtain ⟨ρ, hρ⟩ := hc.isCompact.isBounded.subset_closedBall 0
  refine ⟨M, ρ, hg.aestronglyMeasurable, fun x => by simpa using hM x, fun x hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hm => ?_
  have := mem_closedBall_zero_iff.1 (hρ hm)
  linarith
