-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellArea_pos_of_equalArea
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:09:56.920131+00:00
-- url     : https://prove2.me/submissions/1247b07b-9ed3-41f4-9455-efe6c72df04e

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea

set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (hn : 0 < n)
    (hK : 0 < K.area)
    (hw : EMP.IsEqualAreaWeight K s w)
    (i : Fin n) :
    0 < PowerDiagram.bodyCellArea K s w i := by
  have hcell : PowerDiagram.bodyCellArea K s w i = K.area / (n : ℝ) := hw i
  rw [hcell]
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  positivity
end NRR.PowerDiagram
