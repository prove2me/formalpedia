-- Prove2me | solution 1 for NRR.ConvexSubbody.eq_of_subset_of_area_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:28:14.207134+00:00
-- url     : https://prove2.me/submissions/ae95173a-7514-4d30-a24d-8a85b939f1b1

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_59.hex_00.Def_NRR_BodySpace_AreaRigidity
import Theorems.hex_68.hex_c2.Thm_NRR_measure_lt_of_compact_convex_ssubset
import Theorems.hex_85.hex_d9.Thm_NRR_ConvexSubbody_convex
import Theorems.hex_d1.hex_71.Thm_NRR_ConvexSubbody_ext
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_01.hex_70.Thm_NRR_Geometry_ConvexBody_ext
import Theorems.hex_4e.hex_6c.Thm_NRR_Geometry_ConvexBody_interior_nonempty_of_convex_compact_positive_area
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_08.hex_ae.Thm_NRR_Halfspace_convex
attribute [local ext] NRR.ConvexSubbody.ext
attribute [local ext] NRR.Geometry.ConvexBody.ext



set_option autoImplicit true
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedVariables false
open MeasureTheory Metric
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {C D : ConvexSubbody K}
    (hCD : (C.body : Set Plane) ⊆ (D.body : Set Plane))
    (harea : C.area = D.area)
    (hDpos : 0 < D.area) :
    C = D := by
  by_contra h_neq
  have h_strict : (C.body : Set Plane) ⊂ (D.body : Set Plane) :=
    hCD.ssubset_of_ne fun h => h_neq (ConvexSubbody.ext h)
  have hDint : (interior (D.body : Set Plane)).Nonempty :=
    Geometry.ConvexBody.interior_nonempty_of_convex_compact_positive_area
      D.convex D.isCompact hDpos
  have hlt := measure_lt_of_compact_convex_ssubset
    C.isCompact D.isCompact C.convex D.convex h_strict hDint
  exact absurd harea (ne_of_lt hlt)
end NRR.ConvexSubbody
