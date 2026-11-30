-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation.local_regular_and_avoidsCodimTwo_of_generic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:58:10.449493+00:00
-- url     : https://prove2.me/submissions/f9a13234-f888-48d3-bae2-af6d0cac6166

import Definitions.hex_c1.hex_74.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericityNonzero
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Theorems.hex_d7.hex_d2.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_facetRegular_of_generic
import Theorems.hex_85.hex_6d.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_codimTwoMinorRegular_of_generic
import Theorems.hex_14.hex_55.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismGenericPerturbation_avoidsCodimTwo_of_minorRegular

set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
open NRR
open scoped BigOperators
open MvPolynomial Polynomial
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
open AffinePositiveRayBoundary
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericityNonzero
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    (a : Assignment hp N L)
    (hgeneric : ∀ i : GenericityIndex hp N L,
      MvPolynomial.eval a (genericityPolynomial hp N L i) ≠ 0)
    (q : PrismCell hp N L) :
    AffinePositiveRayBoundary.VertexMap.FacetRegular hp (localVertexMap hp N L a q) ∧
      AffinePositiveRayBoundary.VertexMap.AvoidsCodimTwoDeviationZero hp (localVertexMap hp N L a q) := by
  refine ⟨facetRegular_of_generic hp N L a hgeneric q, ?_⟩
  exact avoidsCodimTwo_of_minorRegular hp N L a q
    (codimTwoMinorRegular_of_generic hp N L a hgeneric q)
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismGenericPerturbation
