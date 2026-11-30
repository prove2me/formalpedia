-- Prove2me | Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
-- name    : NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T12:14:53.552139+00:00
-- url     : https://prove2.me/theorems/c17402eb-c992-57d8-b015-bd129eb3db83
-- title:
--   Equivariant Prism Genericity Nonzero
-- statement:
--   Definitions and structural lemmas for Equivariant Prism Genericity Nonzero, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/EquivariantPrismGenericityNonzero.lean

import Definitions.hex_76.hex_30.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityPolynomials
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
namespace NRR
open scoped BigOperators
open MvPolynomial
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
namespace FoxNeuwirthOrderComplex
namespace EquivariantPrismGenericityNonzero
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open SubdivisionPrismCharts
open AffinePositiveRayBoundary
open ReferenceAffineOrbitCount
variable {p : Nat}
def spatialIndex (hp : Nat.Prime p) (i : Fin p) : Fin (p - 1 + 1) :=
  Fin.cast (Nat.sub_add_cancel hp.pos).symm i
noncomputable def localParameter
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L)
    (i : Fin (p + 1)) (j : Fin p) : Parameter hp N L :=
  Quotient.mk _ (sampleVertex hp N L (q, i), j)
noncomputable def localRealizingAssignment
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L)
    (target : Fin (p + 1) → Fin p → Real) : Assignment hp N L :=
  fun u => ∑ z : Fin (p + 1) × Fin p,
    if u = localParameter hp N L q z.1 z.2 then target z.1 z.2 else 0
noncomputable def facetWitnessTarget
    (hp : Nat.Prime p) (k : Fin (p + 1)) :
    Fin (p + 1) → Fin p → Real :=
  fun v j =>
    if hv : ∃ c : Fin p, v = k.succAbove c then
      let c := Classical.choose hv
      Fin.lastCases 0
        (fun r => if j = coordinateLabel hp r then 1 else 0)
        (AffinePositiveRayBoundary.VertexMap.augmentedRowEquiv hp c)
    else 0
noncomputable def codimTwoWitnessTarget
    (hp : Nat.Prime p) (f : CodimTwoFace p) :
    Fin (p + 1) → Fin p → Real :=
  fun v j =>
    if hv : ∃ i : Fin (p - 1), v = codimTwoVertex hp f i then
      if j = coordinateLabel hp (Classical.choose hv) then 1 else 0
    else 0
end EquivariantPrismGenericityNonzero
namespace EquivariantPrismGenericityPolynomials
end EquivariantPrismGenericityPolynomials
end FoxNeuwirthOrderComplex
end NRR


