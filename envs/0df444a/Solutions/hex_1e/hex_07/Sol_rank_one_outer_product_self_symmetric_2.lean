-- Prove2me | solution 2 for rank_one_outer_product_self_symmetric
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:17.606569+00:00
-- url     : https://prove2.me/submissions/1b34acaf-9456-4303-ad71-c7f9f0563ac4

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
open scoped BigOperators Matrix
theorem solution {d : Nat} (y : Fin d → Real) : (Matrix.vecMulVec y y)ᵀ = Matrix.vecMulVec y y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
