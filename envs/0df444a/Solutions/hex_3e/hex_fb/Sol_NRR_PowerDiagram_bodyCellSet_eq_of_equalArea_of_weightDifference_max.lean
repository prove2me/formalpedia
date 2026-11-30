-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellSet_eq_of_equalArea_of_weightDifference_max
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:37:10.917198+00:00
-- url     : https://prove2.me/submissions/cc40f064-c9d0-4ce7-94db-3e898b49d338

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_55.hex_cf.Def_NRR_EMP_EqualAreaWeightCellRigidity
import Theorems.hex_54.hex_31.Thm_NRR_PowerDiagram_bodyCellSet_subset_of_weightDifference_max
import Theorems.hex_bb.hex_7c.Thm_NRR_PowerDiagram_bodyCellSet_interior_nonempty_of_equalArea
import Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos
import Theorems.hex_68.hex_c2.Thm_NRR_measure_lt_of_compact_convex_ssubset


set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR
variable {n : ℕ}
open NRR.PowerDiagram
namespace NRR.PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane)
    (hn : 0 < n)
    {w w' : Fin n → ℝ}
    (hw : EMP.IsEqualAreaWeight K s w)
    (hw' : EMP.IsEqualAreaWeight K s w')
    (i : Fin n)
    (hmax : ∀ j, w' j - w j ≤ w' i - w i) :
    PowerDiagram.bodyCellSet K s w i = PowerDiagram.bodyCellSet K s w' i := by
  have hsub := PowerDiagram.bodyCellSet_subset_of_weightDifference_max K s w w' i hmax
  by_contra hne
  have hstrict :
      PowerDiagram.bodyCellSet K s w i ⊂ PowerDiagram.bodyCellSet K s w' i :=
    hsub.ssubset_of_ne hne
  have hK : 0 < K.area :=
    (NRR.SolidConvexBody.ofConvexBody K).area_pos
  have hInt :
      (interior (PowerDiagram.bodyCellSet K s w' i)).Nonempty :=
    PowerDiagram.bodyCellSet_interior_nonempty_of_equalArea K s w' hn hK hw' i
  have hlt := NRR.measure_lt_of_compact_convex_ssubset
    (PowerDiagram.bodyCellSet_isCompact K s w i)
    (PowerDiagram.bodyCellSet_isCompact K s w' i)
    (PowerDiagram.bodyCellSet_convex K s w i)
    (PowerDiagram.bodyCellSet_convex K s w' i)
    hstrict hInt
  have harea :
      (volume (PowerDiagram.bodyCellSet K s w i)).toReal =
        (volume (PowerDiagram.bodyCellSet K s w' i)).toReal := by
    change PowerDiagram.bodyCellArea K s w i = PowerDiagram.bodyCellArea K s w' i
    calc
      PowerDiagram.bodyCellArea K s w i = K.area / (n : ℝ) := hw i
      _ = PowerDiagram.bodyCellArea K s w' i := (hw' i).symm
  exact (ne_of_lt hlt) harea
end NRR.PowerDiagram
