-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.RefinedAffineMap.regular_on_refinement_of_regular
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:23:14.465253+00:00
-- url     : https://prove2.me/submissions/9b2a5a12-8756-4e8c-a790-90d9d8ed91cb

import Definitions.hex_c2.hex_83.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedAffineMap
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_3a.hex_61.Def_NRR_PrimePolyhedron_FoxNeuwirth_ReferenceSubdivisionRegular
import Theorems.hex_55.hex_b6.Thm_NRR_FoxNeuwirthOrderComplex_RefinedAffineMap_determinant_ofCoordinateAffineVertexMap
import Theorems.hex_a6.hex_e5.Thm_NRR_AffineSubdivisionDeterminant_det_iterVertexMatrix_ne_zero


set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
theorem _root_.solution
    (hp : Nat.Prime p) (N : Nat)
    (F : CoordinateAffineVertexMap p)
    (hF : (F.deviation hp).IsRegular) :
    ∀ q : TopCell hp N,
      determinant hp N (ofCoordinateAffineVertexMap F) q ≠ 0 := by
  intro q
  rw [determinant_ofCoordinateAffineVertexMap]
  exact mul_ne_zero
    (hF (ReferenceAffineOrbitCount.topRepr hp q.1))
    (AffineSubdivisionDeterminant.det_iterVertexMatrix_ne_zero (p - 1) N
      (fun k => Simplex.refinementIndexPerm (q.2 k)))
end NRR.FoxNeuwirthOrderComplex.RefinedAffineMap
