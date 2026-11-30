-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.sum_word_snoc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:57:50.960163+00:00
-- url     : https://prove2.me/submissions/54492396-25a1-4a52-9268-bfceb7758531

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation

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
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
open AffinePositiveRayBoundary
open AffinePositiveRayBoundary.VertexMap
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open EquivariantPrismGlobalCancellation
open SubdivisionPrismCharts
open RefinedAffineMap
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
theorem _root_.solution
    {R A : Type} [AddCommMonoid R] [Fintype A]
    (N : Nat) (f : (Fin (N + 1) → A) → R) :
    (∑ eta : Fin (N + 1) → A, f eta) =
      ∑ rho : Fin N → A, ∑ a : A, f (Fin.snoc rho a) := by
  classical
  rw [← Equiv.sum_comp (wordSnocEquiv N A)]
  rw [Fintype.sum_prod_type]
  rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
