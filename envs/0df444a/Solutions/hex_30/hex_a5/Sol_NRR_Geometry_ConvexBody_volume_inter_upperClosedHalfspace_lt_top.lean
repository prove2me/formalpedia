-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.volume_inter_upperClosedHalfspace_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:15:15.258901+00:00
-- url     : https://prove2.me/submissions/3a162103-2dfd-4428-a2c8-6b11ae07d962

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_78.hex_8b.Def_NRR_HalfSpaceCutArea
import Theorems.hex_95.hex_ab.Thm_NRR_Geometry_ConvexBody_area_lt_top


set_option autoImplicit true
open MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.Geometry NRR.Geometry.ConvexBody
namespace NRR.Geometry.ConvexBody
theorem _root_.solution
    (K : ConvexBody Plane) (u : Plane) (c : ℝ) :
    volume ((K : Set Plane) ∩ Geometry.upperClosedHalfspace u c) < ⊤ :=
  lt_of_le_of_lt (measure_mono Set.inter_subset_left) K.area_lt_top
end NRR.Geometry.ConvexBody
