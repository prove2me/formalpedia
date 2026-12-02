-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.SurvivalMonoWithTopV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T13:42:39.326169+00:00
-- url     : https://prove2.me/submissions/28ded24c-bb0b-497f-b08a-cadfdd8919c8

import Mathlib
open scoped NNReal
set_option autoImplicit false

theorem solution (s t : NNReal) (life : WithTop NNReal)
    (hst : s ≤ t) (hsurv : (t : WithTop NNReal) < life) :
    (s : WithTop NNReal) < life := by
  have hle : (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by
    exact_mod_cast hst
  exact lt_of_le_of_lt hle hsurv
