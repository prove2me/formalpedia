-- Prove2me | solution 1 for NRR.Geometry.ConvexBody.cutAreaLower_le_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:38.219228+00:00
-- url     : https://prove2.me/submissions/2cc49ad6-f19c-46f2-bb61-6c359c988475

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
    cutAreaLower K u c ≤ K.area := by
  apply ENNReal.toReal_mono K.area_lt_top.ne
  exact measure_mono Set.inter_subset_left
end NRR.Geometry.ConvexBody
