-- Prove2me | solution 1 for exists_bound_ball_of_continuous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:07:41.803621+00:00
-- url     : https://prove2.me/submissions/a2100051-b0fe-417d-b760-d4d1ec9c74ce

module
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Theorems.hex_1b.hex_78.Thm_IsHelmholtzOn_continuousOn

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open MeasureTheory Set Real Metric Filter Topology
open scoped ComplexConjugate
theorem _root_.solution {g : ℂ → ℝ} (hg : Continuous g) :
    ∃ C, ∀ z ∈ ball (0 : ℂ) 1, |g z| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, fun z hz => by simpa using hC z (ball_subset_closedBall hz)⟩
