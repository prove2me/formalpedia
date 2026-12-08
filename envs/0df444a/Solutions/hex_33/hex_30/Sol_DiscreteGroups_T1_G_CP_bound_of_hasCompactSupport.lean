-- Prove2me | solution 1 for DiscreteGroups.T1.G.CP.bound_of_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-08T17:47:27.849376+00:00
-- url     : https://prove2.me/submissions/5b7be291-769e-411c-992f-8f5d4cf76737

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Support

set_option autoImplicit false

theorem solution {u : ℝ → ℂ} (hus : HasCompactSupport u) :
    ∃ R0 : ℝ, ∀ s, u s ≠ 0 → |s| ≤ R0 := by
  obtain ⟨R0, hR0⟩ := hus.isCompact.isBounded.exists_norm_le
  refine ⟨R0, ?_⟩
  intro s hs
  simpa only [Real.norm_eq_abs] using hR0 s (subset_closure hs)
