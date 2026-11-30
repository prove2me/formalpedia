-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.vandermondeBlock_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:45:29.645133+00:00
-- url     : https://prove2.me/submissions/480b9d13-fecf-4951-b340-1592a4f088f9

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_9d.hex_dc.Thm_ColomboGeneralK2_VandermondeKernel_powerMatrix_lowBlock

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat) (x : Fin (2 * m) → K) :
    vandermondeBlock m x = Matrix.vandermonde x :=
  powerMatrix_lowBlock m x
end ColomboGeneralK2.VandermondeKernel
