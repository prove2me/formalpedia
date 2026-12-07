-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivingAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:06:35.526409+00:00
-- url     : https://prove2.me/submissions/d640c367-eabf-42cb-b387-8fd593b7a789

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution {Omega : Type} (life : Omega → WithTop NNReal) (s : NNReal) : {w : Omega | (((s + 0 : NNReal) : WithTop NNReal)) < life w} = {w : Omega | (s : WithTop NNReal) < life w} := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
