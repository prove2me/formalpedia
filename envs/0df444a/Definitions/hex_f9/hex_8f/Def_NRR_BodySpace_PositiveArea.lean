-- Prove2me | Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
-- name    : NRR_BodySpace_PositiveArea
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T22:42:53.58913+00:00
-- url     : https://prove2.me/theorems/f98fbebf-fc4d-59a6-9f91-63b91f969b00
-- title:
--   Positive Area
-- statement:
--   Definitions and structural lemmas for Positive Area, from Arseniy Akopyan (akopjan/NRR-AAK; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Planar convex fair partitions with equal area and equal perimeter development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/BodySpace/PositiveArea.lean

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Theorems.hex_ee.hex_33.Thm_NRR_ConvexSubbody_continuous_area
import Theorems.hex_85.hex_d9.Thm_NRR_ConvexSubbody_convex
import Theorems.hex_e3.hex_a7.Thm_NRR_ConvexSubbody_isCompact
import Theorems.hex_ad.hex_e6.Thm_NRR_Geometry_ConvexBody_convex
import Theorems.hex_4e.hex_6c.Thm_NRR_Geometry_ConvexBody_interior_nonempty_of_convex_compact_positive_area
import Theorems.hex_66.hex_49.Thm_NRR_Geometry_ConvexBody_isCompact
import Theorems.hex_08.hex_ae.Thm_NRR_Halfspace_convex
import Theorems.hex_f7.hex_59.Thm_NRR_SolidConvexBody_area_pos

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
namespace NRR
namespace BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
noncomputable instance instMetricSpace : MetricSpace (BodySpace K A) :=
  inferInstanceAs (MetricSpace {C : ConvexSubbody K // A ≤ C.area})
instance instT2Space : T2Space (BodySpace K A) :=
  inferInstanceAs (T2Space {C : ConvexSubbody K // A ≤ C.area})
def body (C : BodySpace K A) : ConvexSubbody K := C.1
theorem area_lower (C : BodySpace K A) :
    A ≤ C.body.area :=
  C.2
theorem isClosed_lowerArea :
    IsClosed {C : ConvexSubbody K | A ≤ C.area} :=
  isClosed_le continuous_const (ConvexSubbody.continuous_area K)
theorem isCompact_univ :
    IsCompact (Set.univ : Set (BodySpace K A)) :=
  isCompact_iff_isCompact_univ.mp (isClosed_lowerArea.isCompact)
noncomputable instance instCompactSpace :
    CompactSpace (BodySpace K A) :=
  ⟨isCompact_univ⟩
theorem area_pos
    (hA : 0 < A) (C : BodySpace K A) :
    0 < C.body.area :=
  lt_of_lt_of_le hA C.area_lower
noncomputable def toGeometryConvexBody
    (C : BodySpace K A) (hA : 0 < A) :
    Geometry.ConvexBody Plane where
  carrier := (C.body : Set Plane)
  convex' := C.body.convex
  isCompact' := C.body.isCompact
  interior_nonempty' :=
    Geometry.ConvexBody.interior_nonempty_of_convex_compact_positive_area
      C.body.convex C.body.isCompact (area_pos hA C)
end BodySpace
end NRR


