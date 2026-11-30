-- Prove2me | solution 1 for SoberonConvexBody.ShellBounds.measurable_direction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:46:33.918084+00:00
-- url     : https://prove2.me/submissions/508e3e9b-2e85-4dda-8bc3-dc93243a1c6f

import Definitions.hex_55.hex_39.Def_SoberonConvexBody_GeometryCore
import Definitions.hex_f1.hex_2e.Def_SoberonConvexBody_SphereBounds
import Definitions.hex_a9.hex_ca.Def_SoberonConvexBody_ShellBounds

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open Set Real MeasureTheory
open scoped BigOperators
open SoberonConvexBody.ShellBounds
open SphereGeometry
namespace SoberonConvexBody.ShellBounds
theorem _root_.solution : Measurable direction := by
  unfold direction
  measurability
end SoberonConvexBody.ShellBounds
