-- Prove2me | solution 1 for NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters.scalarValue_smul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:32:35.789022+00:00
-- url     : https://prove2.me/submissions/cd05e68f-0951-4693-b3d8-9cffea6c34b9

import Definitions.hex_31.hex_aa.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionPrismCharts
import Definitions.hex_4f.hex_9b.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantCoordinateHomotopy
import Mathlib.GroupTheory.GroupAction.Quotient
import Definitions.hex_77.hex_47.Def_NRR_PrimePolyhedron_FoxNeuwirth_EquivariantPrismVertexParameters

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
    (a : Assignment hp N L) (g : PrimeSymmetry hp)
    (x : GlobalVertex hp N L) (j : Fin p) :
    scalarValue hp N L a (g • x) (g • j) = scalarValue hp N L a x j := by
  unfold scalarValue
  apply congrArg a
  apply Quotient.sound
  exact ⟨g, rfl⟩
end NRR.FoxNeuwirthOrderComplex.EquivariantPrismVertexParameters
