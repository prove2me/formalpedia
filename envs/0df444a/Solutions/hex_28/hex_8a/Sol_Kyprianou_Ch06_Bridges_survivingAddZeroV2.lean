-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivingAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:21:43.410756+00:00
-- url     : https://prove2.me/submissions/95e9ca19-b703-4f93-8089-456c9039edd3

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution {Omega : Type} (life : Omega → WithTop NNReal) (s : NNReal) : {w : Omega | (((s + 0 : NNReal) : WithTop NNReal)) < life w} = {w : Omega | (s : WithTop NNReal) < life w} := by
  simp [add_zero]
