-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ProdTailShiftImagePosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:03:48.951791+00:00
-- url     : https://prove2.me/submissions/b4bdab6b-1d6a-4e65-8d93-38fb45e0afaf

import Mathlib.Data.NNReal.Defs
open Set
open scoped NNReal
set_option autoImplicit false
theorem solution
    (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} ⊆ {b : NNReal × E | 0 < b.1} := by
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | (simp_all; try positivity; try linarith; try omega)
  | grind
