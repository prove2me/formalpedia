-- Prove2me | solution 1 for SubtractionSolitonCore.mex3_redundant_option
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:52:44.508129+00:00
-- url     : https://prove2.me/submissions/b3546771-9c82-481d-8ade-79d6525ccb75

import Definitions.hex_af.hex_8a.Def_SubtractionSolitonCore_9KNB78
import Theorems.hex_0c.hex_ad.Thm_SubtractionSolitonCore_mex3_shadow_invariant

open SubtractionSolitonCore

theorem solution (a b w : Nat) (h : w = a ∨ w = b) :
    mex3 a b w = mex2 a b := by
  have hne : w ≠ mex2 a b := by
    unfold mex2
    split
    · rcases h with rfl | rfl <;> omega
    · split <;> (rcases h with rfl | rfl <;> omega)
  exact mex3_shadow_invariant a b w hne
