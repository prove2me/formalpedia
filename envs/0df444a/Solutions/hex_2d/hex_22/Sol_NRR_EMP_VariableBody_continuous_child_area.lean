-- Prove2me | solution 1 for NRR.EMP.VariableBody.continuous_child_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:56:35.168842+00:00
-- url     : https://prove2.me/submissions/0fe62b7b-7aec-4c3b-999e-af1e7bfc4649

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children
import Theorems.hex_cc.hex_5e.Thm_NRR_EMP_VariableBody_continuous_child
import Theorems.hex_ec.hex_03.Thm_NRR_BodySpace_continuous_body
import Theorems.hex_ee.hex_33.Thm_NRR_ConvexSubbody_continuous_area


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
      (child sites hA hn z i).body.area :=
  (ConvexSubbody.continuous_area K).comp
    ((BodySpace.continuous_body).comp (continuous_child sites hA hn i))
end NRR.EMP.VariableBody
