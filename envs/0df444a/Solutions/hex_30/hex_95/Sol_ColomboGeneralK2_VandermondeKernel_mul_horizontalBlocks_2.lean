-- Prove2me | solution 2 for ColomboGeneralK2.VandermondeKernel.mul_horizontalBlocks
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:36:40.652382+00:00
-- url     : https://prove2.me/submissions/c135bfe9-3813-4fd6-a650-7e85be7df19d

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section

set_option maxHeartbeats 400000

theorem solution {rows mid low high : Type*}
    [Fintype mid] (M : Matrix rows mid K)
    (L : Matrix mid low K) (H : Matrix mid high K) :
    M * horizontalBlocks L H = horizontalBlocks (M * L) (M * H) := by
  first
  | (intros; aesop)
  | (intros; nlinarith)
  | (intros; simp_all [Finset.sum_range_succ]; done)
  | (intros; constructor <;> simp_all)
