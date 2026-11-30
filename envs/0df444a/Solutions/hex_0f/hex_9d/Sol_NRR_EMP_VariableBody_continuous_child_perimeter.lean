-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_child_perimeter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:53:23.459907+00:00
-- url     : https://prove2.me/submissions/dff8e8d6-4210-4ec0-a000-193ee1a36784

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Theorems.hex_cc.hex_5e.Thm_NRR_EMP_VariableBody_continuous_child
import Theorems.hex_f6.hex_6d.Thm_NRR_BodySpace_continuous_perimeter


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
namespace NRR.EMP.VariableBody
theorem _root_.solution (i : Fin n) :
    Continuous fun z : BodySpace K A × X =>
      (BodySpace.toGeometryConvexBody
        (child sites hA hn z i)
        (child_lower_bound_pos hA hn)).perimeter :=
  (BodySpace.continuous_perimeter (child_lower_bound_pos hA hn)).comp
    (continuous_child sites hA hn i)
end NRR.EMP.VariableBody
