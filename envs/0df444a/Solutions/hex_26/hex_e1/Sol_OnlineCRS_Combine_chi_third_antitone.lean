-- Prove2me | solution 1 for OnlineCRS.Combine.chi_third_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:52:40.627066+00:00
-- url     : https://prove2.me/submissions/7667c570-c52e-43eb-9514-89051598d0d5


import Mathlib
import Definitions.hex_52.hex_8e.Def_OnlineCRS_Combine_Combination
set_option autoImplicit false
open OnlineCRS.Combine

/-- The third-argument monotonicity of χₑ used in Lemma 2.11, p. 16. -/
theorem solution {α : Type} [DecidableEq α]
    (e : α) (A : Finset α) (F F' F'' : Finset (Finset α))
    (h : F'' ⊆ F') : chi e A F F' → chi e A F F'' := by
  intro hχ I hIA hIF
  exact hχ I hIA (h hIF)

