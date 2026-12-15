-- Prove2me | solution 1 for LangtonsAnt.OnHighway.of_reaches
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:02.263555+00:00
-- url     : https://prove2.me/submissions/6960e4bf-44c4-4899-943a-6876c0b2a97f

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry

open LangtonsAnt in
theorem solution {w : Drift} {σ : State} (h : ReachesHighway w σ) : OnHighway σ := by
  obtain ⟨K, hK⟩ := h
  rw [P_eq] at hK
  refine ⟨w.vec, K, ?_, ?_, hK⟩
  · cases w <;> simp [Drift.vec, Drift.e1]
  · cases w <;> simp [Drift.vec, Drift.e2]
