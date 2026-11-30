-- Prove2me | solution 1 for SphereOddDegree.BarycentricSubdivisionDiameter.exists_iteratedSubdivision_affine_diameter_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:54:21.125262+00:00
-- url     : https://prove2.me/submissions/e7fb2a7b-90e1-440f-b24e-bb5be76d46fa

import Mathlib
import Definitions.hex_58.hex_33.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricSubdivisionDiameter
import Theorems.hex_f9.hex_18.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_contractionFactor_nonneg
import Theorems.hex_e2.hex_46.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_contractionFactor_lt_one
import Theorems.hex_30.hex_58.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_iterVertices_diam_le
import Theorems.hex_95.hex_f5.Thm_SphereOddDegree_BarycentricSubdivisionDiameter_diam_range_stdVerts_le_one

set_option autoImplicit true
open scoped BigOperators
open Finset Metric
open SphereOddDegree
open SphereOddDegree.BarycentricSubdivisionDiameter
namespace SphereOddDegree.BarycentricSubdivisionDiameter
theorem _root_.solution (n : ℕ) (eps : ℝ)
    (heps : 0 < eps) :
    ∃ N : ℕ, ∀ (πs : Fin N → Equiv.Perm (Fin (n + 1))),
      Metric.diam (Set.range (iterVertices n N πs (stdVerts n))) < eps := by
  have := exists_pow_lt_of_lt_one heps ( contractionFactor_lt_one n );
  exact ⟨ this.choose, fun πs => lt_of_le_of_lt ( iterVertices_diam_le n _ _ _ ) ( lt_of_le_of_lt ( mul_le_of_le_one_right ( pow_nonneg ( contractionFactor_nonneg n ) _ ) ( diam_range_stdVerts_le_one n ) ) this.choose_spec ) ⟩
end SphereOddDegree.BarycentricSubdivisionDiameter
