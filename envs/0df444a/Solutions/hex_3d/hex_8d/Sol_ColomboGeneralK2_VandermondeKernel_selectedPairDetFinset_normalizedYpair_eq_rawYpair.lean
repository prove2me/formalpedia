-- Prove2me | solution 1 for ColomboGeneralK2.VandermondeKernel.selectedPairDetFinset_normalizedYpair_eq_rawYpair
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:59.002707+00:00
-- url     : https://prove2.me/submissions/2a08c6ee-da2e-4a16-bfba-29c0388edea9

import Definitions.hex_60.hex_45.Def_ColomboGeneralK2_ComplementaryMinor
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Basic
import Definitions.hex_ba.hex_83.Def_ColomboGeneralK2_VandermondeKernel
import Theorems.hex_da.hex_e0.Thm_ColomboGeneralK2_VandermondeKernel_selectedPairDet_normalizedYpair_eq_rawYpair

set_option autoImplicit true
open scoped BigOperators
open Finset Matrix Polynomial
open ColomboGeneralK2 ColomboGeneralK2.VandermondeKernel
variable {K : Type*} [Field K]
noncomputable section
namespace ColomboGeneralK2.VandermondeKernel
theorem _root_.solution (m : Nat)
    (x : Fin (2 * m) → K) (S : Finset (Fin (m + 2))) :
    ColomboGeneralK2.selectedPairDetFinset (m := 2) (normalizedYpair m x) S =
      ColomboGeneralK2.selectedPairDetFinset (m := 2) (rawYpair m x) S := by
  rw [ColomboGeneralK2.selectedPairDetFinset,
    ColomboGeneralK2.selectedPairDetFinset]
  split_ifs
  · exact selectedPairDet_normalizedYpair_eq_rawYpair m x _
  · rfl
end ColomboGeneralK2.VandermondeKernel
