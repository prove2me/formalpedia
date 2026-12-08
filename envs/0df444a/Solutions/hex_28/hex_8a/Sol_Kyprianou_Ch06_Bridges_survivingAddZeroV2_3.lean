-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.survivingAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:10:28.620734+00:00
-- url     : https://prove2.me/submissions/fb9214be-b576-4e78-ae60-67c28d8730ef

import Mathlib.Data.NNReal.Defs
set_option autoImplicit false
open scoped NNReal
theorem solution {Omega : Type} (life : Omega → WithTop NNReal) (s : NNReal) : {w : Omega | (((s + 0 : NNReal) : WithTop NNReal)) < life w} = {w : Omega | (s : WithTop NNReal) < life w} := by
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; try omega; try linarith; try positivity; try gcongr)
  | grind
  | aesop
