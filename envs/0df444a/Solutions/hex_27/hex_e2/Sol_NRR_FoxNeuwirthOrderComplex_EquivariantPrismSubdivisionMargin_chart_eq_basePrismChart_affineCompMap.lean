-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin.chart_eq_basePrismChart_affineCompMap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:17:12.277148+00:00
-- url     : https://prove2.me/submissions/29e76e70-9d71-41e5-85a9-63bb75ee2bfc

import Definitions.hex_15.hex_1d.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismGenericPerturbation
import Mathlib.Topology.UniformSpace.HeineCantor
import Definitions.hex_52.hex_ea.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismSubdivisionMargin

set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
open EquivariantCoordinateHomotopy
open EquivariantPrismVertexParameters
open EquivariantPrismGenericityPolynomials
open EquivariantPrismGenericPerturbation
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat) (q : PrismCell hp N L) (w : Delta p) :
    chart hp N L q w =
      basePrismChart hp N q.1 (affineCompMap p L q.2 w) := rfl
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismSubdivisionMargin
