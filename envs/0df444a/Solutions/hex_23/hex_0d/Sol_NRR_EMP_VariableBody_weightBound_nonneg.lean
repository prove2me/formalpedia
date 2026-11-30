-- Prove2me | solution 1 for NRR.EMP.VariableBody.weightBound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:37:04.350213+00:00
-- url     : https://prove2.me/submissions/3b689a53-6894-4e71-a81a-1b252e9716e8

import Mathlib
import Definitions.hex_23.hex_4e.Def_NRR_EMP_VariableBody_Basic
import Definitions.hex_92.hex_ef.Def_NRR_EMP_VariableBody_CompactSiteFamily
import Definitions.hex_a3.hex_59.Def_NRR_EMP_PowerCellPositiveArea
import Definitions.hex_15.hex_8a.Def_NRR_EMP_VariableBody_WeightBounds

set_option autoImplicit true
open NRR NRR.Geometry NRR.PowerDiagram
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (K : Geometry.ConvexBody Plane)
    (sites : SiteFamily X n) :
    0 ≤ weightBound K sites := by
  unfold weightBound
  positivity
end NRR.EMP.VariableBody
