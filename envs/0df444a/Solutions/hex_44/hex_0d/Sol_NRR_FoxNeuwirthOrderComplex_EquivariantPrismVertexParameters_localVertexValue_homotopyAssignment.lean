-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.localVertexValue_homotopyAssignment
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:21:45.418821+00:00
-- url     : https://prove2.me/submissions/58571b3d-ce6d-43d3-8174-4d70de6f3a87

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters
import Theorems.hex_53.hex_42.Thm_NRR_FoxNeuwirthOrderComplex_EquivariantPrismVertexParameters_vectorValue_homotopyAssignment

set_option autoImplicit true
open NRR
open Geometry
open FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex
open NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
open EquivariantCoordinateHomotopy
open SubdivisionPrismCharts
variable {p : Nat}
namespace NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
theorem _root_.solution
    (hp : Nat.Prime p) (N L : Nat)
    {F₀ F₁ : ZeroFreeMap hp} (H : ZeroFreeHomotopy hp F₀ F₁)
    (q : PrismCell hp N L) (i : Fin (p + 1)) :
    localVertexValue hp N L (homotopyAssignment hp N L H) q i =
      H.map (SubdivisionPrismCharts.vertex hp N L q i) := by
  rw [localVertexValue, vectorValue_homotopyAssignment]
  change H.map (CylinderPoint.toProd
      (CylinderPoint.ofProd (SubdivisionPrismCharts.vertex hp N L q i))) = _
  rw [CylinderPoint.toProd_ofProd]
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
