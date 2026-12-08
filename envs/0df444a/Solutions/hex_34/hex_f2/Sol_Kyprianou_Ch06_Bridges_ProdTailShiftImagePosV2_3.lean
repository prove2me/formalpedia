-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ProdTailShiftImagePosV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:07:12.171864+00:00
-- url     : https://prove2.me/submissions/bff26fce-8351-43f6-bb42-2eea28a5bd2b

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
