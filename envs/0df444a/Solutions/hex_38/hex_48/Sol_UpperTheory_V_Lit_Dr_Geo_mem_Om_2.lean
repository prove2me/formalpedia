-- Prove2me | solution 2 for UpperTheory.V.Lit.Dr.Geo.mem_Om
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:20.783757+00:00
-- url     : https://prove2.me/submissions/92b6d6e0-79da-4d5f-8355-6b38fc7f3817

import Mathlib
import Definitions.hex_e5.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_DifferentialTranslates_DifferentiableAtOm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.Lit UpperTheory.V.Lit.Dr
open UpperTheory.V.Lit.Dr.Geo
variable {Γ V S : Type} [Group Γ] [NormedAddCommGroup V] [NormedSpace ℝ V] {d : ℕ} (G : Geo Γ V S d)
theorem solution {q : ℕ} {w : S → V → V [⋀^Fin q]→L[ℝ] (Fin d → ℂ)} :
    w ∈ G.Om q ↔ ∀ s, ContDiffOn ℝ ∞ (w s) G.Y ∧ ∀ p ∉ G.Y, w s p = 0 := by 
  exact Iff.rfl
