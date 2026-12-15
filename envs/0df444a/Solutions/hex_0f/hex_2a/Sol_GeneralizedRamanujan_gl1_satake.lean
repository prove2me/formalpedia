-- Prove2me | solution 1 for GeneralizedRamanujan.gl1_satake
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-15T21:01:22.217649+00:00
-- url     : https://prove2.me/submissions/22463e2b-1f3c-44c3-bcee-228b8d600a2a

import Mathlib
import Definitions.hex_47.hex_12.Def_GeneralizedRamanujan_Defs
open GeneralizedRamanujan
noncomputable section
theorem solution (q : ℕ) (c : ℕ → ℂ) (h0 : c 0 = 1) (h1 : c 1 = 1) :
    ∀ X : ℂ, satakePolynomialEval 1 q c X = X - 1 := by
  intro X
  simp [satakePolynomialEval, Finset.sum_range_succ, h0, h1]
  ring
end


