-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbit_boundary_pairing_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:04:50.753644+00:00
-- url     : https://prove2.me/submissions/17624ac5-364b-4c09-b6f8-f66b77d0ef2b

import Definitions.hex_4d.hex_1f.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGlobalCancellation
import Definitions.hex_55.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_RefinedChartCarrierEquivariant
import Definitions.hex_46.hex_1a.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricBoundaryCancellation
import Definitions.hex_8a.hex_3e.Def_NRR_OddSphereDegree_AlgebraicTopology_BarycentricFiniteCancellation
import Definitions.hex_11.hex_e1.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismNonhorizontalCancellation
import Theorems.hex_a2.hex_64.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismNonhorizontalCancellation_orbit_coboundary_eq_face_sum
import Theorems.hex_27.hex_34.Thm_NRR_FiniteIncidenceCycle_zeroCount_coboundary_eq_zero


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
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.topOrbitMemberFintype
attribute [local instance] NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation.orbitFaceWitnessFintype
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
theorem _root_.solution
    (hp : Nat.Prime p)
    (W : Simplex p (p - 2) -> ZMod p)
    (hW : ∀ (g : PrimeSymmetry hp) (f : Simplex p (p - 2)),
      W (g • f) = W f) :
    (∑ c : PrimeOrbitCycle.TopOrbit hp,
      (PrimeOrbitCycle.orbitCycle hp).coefficient c *
        ∑ k : Fin p,
          SimplicialChain.faceSign (R := ZMod p) (d := p - 2) (orbitFacetIndex hp k) *
            W ((PrimeOrbitCycle.topRepresentative hp c).restrict
              (FaceMap.delete (orbitFacetIndex hp k)))) = 0 := by
  classical
  have hzero := (PrimeOrbitCycle.orbitCycle hp).zeroCount_coboundary_eq_zero
    (fun qf => W (PrimeOrbitCycle.facetRepresentative hp qf))
  unfold FiniteIncidenceCycle.zeroCount FiniteIncidenceCycle.coboundary at hzero
  calc
    (∑ c : PrimeOrbitCycle.TopOrbit hp,
      (PrimeOrbitCycle.orbitCycle hp).coefficient c *
        ∑ k : Fin p,
          SimplicialChain.faceSign (R := ZMod p) (d := p - 2) (orbitFacetIndex hp k) *
            W ((PrimeOrbitCycle.topRepresentative hp c).restrict
              (FaceMap.delete (orbitFacetIndex hp k)))) =
      ∑ c : PrimeOrbitCycle.TopOrbit hp,
        (PrimeOrbitCycle.orbitCycle hp).coefficient c *
          ∑ qf : PrimeOrbitCycle.FacetOrbit hp,
            (PrimeOrbitCycle.orbitCycle hp).incidence qf c *
              W (PrimeOrbitCycle.facetRepresentative hp qf) := by
        apply Finset.sum_congr rfl
        intro c hc
        rw [orbit_coboundary_eq_face_sum hp c W hW]
        rfl
    _ = 0 := hzero
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismNonhorizontalCancellation
