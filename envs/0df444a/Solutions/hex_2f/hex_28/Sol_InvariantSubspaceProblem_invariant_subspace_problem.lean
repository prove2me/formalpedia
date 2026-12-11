-- Prove2me | solution 1 for InvariantSubspaceProblem.invariant_subspace_problem
-- status  : ACCEPTED   (disprove)
-- author  : @dbenbenn
-- created : 2026-12-11T13:37:12.150148+00:00
-- url     : https://prove2.me/submissions/a8fb9120-e13a-4293-9f89-95d9e3e06f52

import Mathlib
import Definitions.hex_30.hex_57.Def_InvariantSubspaceProblem_Defs
import Definitions.hex_ef.hex_47.Def_IspL2_Statement
import Theorems.hex_bc.hex_55.Thm_IspL2_not_ISP

open InvariantSubspaceProblem in
theorem solution : ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ T : H →L[ℂ] H, HasNontrivialClosedInvariantSubspace T) := by
  intro h
  apply IspL2.not_ISP
  intro H _ _ _ _ hinf T
  obtain ⟨S, hc, h0, h1, hinv⟩ := h H hinf T
  exact ⟨S, hc, h0, h1, hinv⟩
