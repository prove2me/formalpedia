-- Prove2me | solution 3 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification.endpointSpatialMap_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:06:06.41425+00:00
-- url     : https://prove2.me/submissions/1ac2eb76-15d4-4299-a52c-de32e73b88e1

import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Definitions.hex_b1.hex_78.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismHorizontalEndpointIdentification
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismHorizontalEndpointIdentification
open AffinePositiveRayBoundary
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open EquivariantPrismNonhorizontalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
theorem solution
    (hp : Nat.Prime (p + 1)) (N L : Nat) (q : TopCell hp N)
    (eta : RefinementWord (p + 1) L) :
    endpointSpatialMap hp N L q eta = fun x =>
      RefinedAffineMap.chart hp N q (affineCompMap p L eta x) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold endpointSpatialMap; try unfold eta; try unfold RefinedAffineMap.chart; first | rfl | ring | abel | norm_num | simp_all | grind)
