-- Prove2me | solution 1 for NRR.EMP.VariableBody.child_lower_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:47:22.553435+00:00
-- url     : https://prove2.me/submissions/d4d6b041-1090-4d14-815e-ad58f3e26b90

import Definitions.hex_5c.hex_0a.Def_NRR_EMP_VariableBody_CanonicalCellContinuity
import Definitions.hex_cc.hex_3e.Def_NRR_EMP_VariableBody_Children

set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open Filter Topology
open NRR NRR.EMP NRR.EMP.VariableBody
variable {X : Type*} [MetricSpace X] [CompactSpace X] {n : ℕ}
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
variable (sites : SiteFamily X n) (hA : 0 < A) (hn : 0 < n)
omit [CompactSpace X]
namespace NRR.EMP.VariableBody
theorem _root_.solution
    (z : BodySpace K A × X) (i : Fin n) :
    A / (n : ℝ) ≤ (child sites hA hn z i).body.area :=
  (child sites hA hn z i).area_lower
end NRR.EMP.VariableBody
