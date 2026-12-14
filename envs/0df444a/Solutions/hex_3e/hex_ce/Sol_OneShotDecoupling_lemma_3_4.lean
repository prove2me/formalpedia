-- Prove2me | solution 1 for OneShotDecoupling.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:19.749948+00:00
-- url     : https://prove2.me/submissions/3bf55e8b-8d65-482f-9176-cf3bb0b2b913

import Mathlib
import Definitions.hex_35.hex_e8.Def_OneShotDecoupling_Basic

open Matrix OneShotDecoupling
open scoped Kronecker

theorem solution {A : Type} [Fintype A] [DecidableEq A] (M N : Matrix A A ℂ) :
    ((M ⊗ₖ N) * swapOp A).trace = (M * N).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type, swapOp, ite_and, mul_ite]
