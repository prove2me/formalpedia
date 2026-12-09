-- Prove2me | solution 1 for DupuisDecoupling.Coding.lemma_2_11
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T15:23:29.887586+00:00
-- url     : https://prove2.me/submissions/82ebb07f-9c34-45b3-8242-7d24be0665fd

import Mathlib
import Definitions.hex_92.hex_b6.Def_DupuisDecoupling_Coding_OpVec

open Matrix

theorem solution {a b : Type} [Fintype a] [Fintype b] (M N : Matrix b a ℂ) :
    (Nᴴ * M).trace = star (DupuisDecoupling.Coding.vec N) ⬝ᵥ DupuisDecoupling.Coding.vec M := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct,
    DupuisDecoupling.Coding.vec, Pi.star_apply, Fintype.sum_prod_type]
