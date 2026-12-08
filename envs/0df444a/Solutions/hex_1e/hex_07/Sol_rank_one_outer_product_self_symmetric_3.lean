-- Prove2me | solution 3 for rank_one_outer_product_self_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:08:27.730683+00:00
-- url     : https://prove2.me/submissions/6aaf839f-ae52-4aa4-9820-3f90c9319670

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
open scoped BigOperators Matrix
theorem solution {d : Nat} (y : Fin d → Real) : (Matrix.vecMulVec y y)ᵀ = Matrix.vecMulVec y y := by
  first
  | rfl
  | omega
  | ring
  | norm_num
  | simp
  | simp_all
  | (simp_all; try omega; try ring)
  | (ext; simp)
  | grind
  | aesop
