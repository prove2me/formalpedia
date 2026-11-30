-- Prove2me | solution 1 for NRR.AffineSubdivisionDeterminant.det_stepVertexMatrix_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:32:42.662272+00:00
-- url     : https://prove2.me/submissions/c9078fac-fee3-449c-9c06-0e9a8c065fe7

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Permutation
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Theorems.hex_2b.hex_93.Thm_NRR_AffineSubdivisionDeterminant_stepVertexMatrix_eq
import Theorems.hex_20.hex_f9.Thm_NRR_AffineSubdivisionDeterminant_det_prefixAverageMatrix

set_option autoImplicit true
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open SphereOddDegree.BarycentricSubdivisionDiameter
open NRR
open NRR.AffineSubdivisionDeterminant
set_option linter.deprecated false
namespace NRR.AffineSubdivisionDeterminant
theorem _root_.solution
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1))) :
    Matrix.det (stepVertexMatrix n pi) ≠ 0 := by
  rw [stepVertexMatrix_eq]
  rw [Matrix.det_mul, Matrix.det_permutation, det_prefixAverageMatrix]
  have hsign : (↑↑(Equiv.Perm.sign pi.symm) : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Units.ne_zero _)
  have hprod : ∏ k : Fin (n + 1), (k.1 + 1 : Real)⁻¹ ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro x _
    exact inv_ne_zero (by positivity)
  exact mul_ne_zero hsign hprod
end NRR.AffineSubdivisionDeterminant
