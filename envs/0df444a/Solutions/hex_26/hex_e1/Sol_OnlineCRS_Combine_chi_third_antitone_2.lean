-- Prove2me | solution 2 for OnlineCRS.Combine.chi_third_antitone
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T16:53:47.478305+00:00
-- url     : https://prove2.me/submissions/464b64ac-5485-4700-a650-05f253e1c0b4

import Mathlib
import Definitions.hex_52.hex_8e.Def_OnlineCRS_Combine_Combination
set_option autoImplicit false
open OnlineCRS.Combine

/-- The third-argument monotonicity of χₑ used in Lemma 2.11, p. 16. -/
theorem solution {α : Type} [DecidableEq α]
    (e : α) (A : Finset α) (F F' F'' : Finset (Finset α))
    (h : F'' ⊆ F') : chi e A F F' → chi e A F F'' := by
  intro hχ I hI hIF
  exact hχ I hI (h hIF)
