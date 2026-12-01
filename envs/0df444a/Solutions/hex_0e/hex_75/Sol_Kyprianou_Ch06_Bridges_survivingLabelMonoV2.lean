-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivingLabelMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T05:25:06.706324+00:00
-- url     : https://prove2.me/submissions/4d0454ad-fb60-4f04-9207-c93944a1d398

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) : {w : Omega | (t : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by
  intro w hw
  simp only [Set.mem_setOf_eq] at hw ⊢
  exact lt_of_le_of_lt (by exact_mod_cast h) hw
