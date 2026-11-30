-- Prove2me | solution 2 for ColomboGeneralK2.VandermondeKernel.selectedPairMatrix_normalizedYpair
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:33:21.397289+00:00
-- url     : https://prove2.me/submissions/a019c66e-e827-47fb-80d8-da1a47da5e3b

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

theorem solution (m : Nat) (x : Fin (2 * m) → K)
    (pairs : List.Vector (Fin (m + 2)) 2) :
    ColomboGeneralK2.selectedPairMatrix (normalizedYpair m x) pairs =
      (normalizedKernelMatrix m x).submatrix id (selectedPairedColumn m pairs) := by
  first
  | (intros; simp_all; done)
  | (intros; omega)
  | (intros; positivity)
  | (intros; linarith)
  | (intros; field_simp; ring)
  | (intros; norm_num; done)
  | (intros; simp; ring)
  | rfl
  | decide
  | (intros; ring)
