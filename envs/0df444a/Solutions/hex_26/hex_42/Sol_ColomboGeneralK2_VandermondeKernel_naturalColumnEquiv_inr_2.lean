-- Prove2me | solution 2 for ColomboGeneralK2.VandermondeKernel.naturalColumnEquiv_inr
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:07:57.444265+00:00
-- url     : https://prove2.me/submissions/1d238c76-9b76-4cbc-9e07-9c3302edd417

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
theorem solution (m : Nat) (j : Fin 4) :
    naturalColumnEquiv m (Sum.inr j) = highColumn m j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
